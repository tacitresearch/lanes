#!/usr/bin/env python3
"""Checks the OpenSSL declarations of `native/ossl_abi.h` and every C file of `native/` against
the system's OpenSSL headers and against the symbols exported by Lean's bundled OpenSSL libraries.

The OpenSSL that these files link is the one Lean's toolchain ships (currently OpenSSL 4.1.0),
which has no headers, so `native/ossl_abi.h` declares what they call. This script:
1. Turns every OpenSSL constant across every `enum { ... };` block into a `_Static_assert`
   (leaving Lanes-internal `LANES_*` enum constants intact) and compiles `native/ossl_abi.h` and
   each OpenSSL-using C file with the system's OpenSSL headers included first.
2. Extracts every declared OpenSSL function symbol from `native/ossl_abi.h` and each C file and
   checks that Lean's bundled `libssl` / `libcrypto` in `$(lean --print-prefix)/lib` actually
   defines it.

Run from the repository root.
"""
import os
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

HEADERS = ("#include <openssl/ssl.h>\n#include <openssl/x509v3.h>\n#include <openssl/err.h>\n"
           "#include <openssl/evp.h>\n#include <openssl/x509.h>\n#include <openssl/pem.h>\n"
           "#include <openssl/sha.h>\n#include <openssl/hmac.h>\n#include <openssl/crypto.h>\n"
           "#include <openssl/kdf.h>\n#include <openssl/param_build.h>\n")

ABI_HEADER = "native/ossl_abi.h"
FILES = ["native/tls.c", "native/verify.c", "native/lanes.c", "native/aead.c"]

ENUM_BLOCK = re.compile(r"\benum\s*\{([^}]*)\}\s*;")
ENUM_PAIR = re.compile(r"(\w+)\s*=\s*(0x[0-9a-fA-F]+|\d+)")
BLOCK_COMMENT = re.compile(r"/\*.*?\*/", re.S)
LINE_COMMENT = re.compile(r"//[^\n]*")
PREPROC_LINE = re.compile(r"(?m)^\s*#.*$")


def strip_comments(source: str) -> str:
    return LINE_COMMENT.sub("", BLOCK_COMMENT.sub("", source))


def rewrite_enums(source: str) -> tuple[str, list[tuple[str, str]]]:
    """Replace OpenSSL constants in every `enum { ... };` block with `_Static_assert`s.

    Lanes-internal constants (names starting with `LANES_`) stay in an `enum { ... };` so the
    rest of the C file continues to compile cleanly.
    """
    checked: list[tuple[str, str]] = []

    def replace_block(match: re.Match) -> str:
        body = match.group(1)
        pairs = ENUM_PAIR.findall(body)
        if not pairs:
            return match.group(0)
        internal = [(k, v) for k, v in pairs if k.startswith("LANES_")]
        external = [(k, v) for k, v in pairs if not k.startswith("LANES_")]
        checked.extend(external)
        parts: list[str] = []
        if internal:
            items = ", ".join(f"{k} = {v}" for k, v in internal)
            parts.append(f"enum {{ {items} }};")
        for k, v in external:
            parts.append(f'_Static_assert({k} == {v}, "{k}");')
        return "\n".join(parts)

    return ENUM_BLOCK.sub(replace_block, source), checked


def declared_symbols(source: str) -> list[str]:
    """Extract top-level non-static, non-LEAN_EXPORT C function declarations."""
    cleaned = PREPROC_LINE.sub("", strip_comments(source))
    statements: list[str] = []
    buf: list[str] = []
    depth = 0
    for ch in cleaned:
        if ch == "{":
            if depth == 0:
                buf.clear()
            depth += 1
        elif ch == "}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == ";":
                stmt = " ".join("".join(buf).split())
                if stmt:
                    statements.append(stmt)
                buf.clear()
            else:
                buf.append(ch)
    symbols: list[str] = []
    skip_prefixes = ("typedef ", "static ", "LEAN_EXPORT ", "enum ", "struct ", "_Static_assert")
    for stmt in statements:
        if stmt.startswith(skip_prefixes) or "(" not in stmt:
            continue
        before_paren = stmt.split("(", 1)[0].strip()
        m = re.search(r"([A-Za-z_]\w*)$", before_paren)
        if m:
            sym = m.group(1)
            if not sym.startswith("lanes_") and sym not in symbols:
                symbols.append(sym)
    return symbols


def parse_nm_symbols(output: str) -> set[str]:
    """Parse defined global symbol names from `nm -g --defined-only` output."""
    syms: set[str] = set()
    for line in output.splitlines():
        parts = line.split()
        if len(parts) >= 3 and len(parts[1]) == 1 and parts[1].isupper() and parts[1] != "U":
            name = parts[2]
            syms.add(name)
            if name.startswith("_"):
                syms.add(name[1:])
        elif len(parts) == 2 and len(parts[0]) == 1 and parts[0].isupper() and parts[0] != "U":
            name = parts[1]
            syms.add(name)
            if name.startswith("_"):
                syms.add(name[1:])
    return syms


def library_symbols(lib_dir: pathlib.Path) -> set[str]:
    """Collect defined global symbols from OpenSSL libraries in `lib_dir`."""
    libs = [p for name in ("libssl.a", "libcrypto.a", "libssl.so", "libcrypto.so",
                           "libssl.dylib", "libcrypto.dylib")
            if (p := lib_dir / name).exists()]
    if not libs:
        return set()
    nm = shutil.which("nm")
    if nm:
        res = subprocess.run([nm, "-g", "--defined-only", *(str(p) for p in libs)],
                             capture_output=True, text=True, check=True)
        return parse_nm_symbols(res.stdout)
    objdump = shutil.which("objdump")
    if objdump:
        res = subprocess.run([objdump, "-t", *(str(p) for p in libs)],
                             capture_output=True, text=True, check=True)
        syms: set[str] = set()
        for line in res.stdout.splitlines():
            parts = line.split()
            if len(parts) >= 5 and parts[1] in ("g", "w") and parts[3] != "*UND*":
                syms.add(parts[-1])
        return syms
    return set()


def check_symbols(name: str, source: str, available: set[str]) -> list[str]:
    declared = declared_symbols(source)
    return [sym for sym in declared if sym not in available]


def main() -> None:
    lean = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True)
    prefix = pathlib.Path(lean.stdout.strip())
    flags = subprocess.run(["pkg-config", "--cflags", "openssl"], capture_output=True, text=True)
    available = library_symbols(prefix / "lib")
    if not available:
        sys.exit(f"could not read OpenSSL symbols from {prefix / 'lib'}")

    abi_source = pathlib.Path(ABI_HEADER).read_text()
    abi_rewritten, abi_pairs = rewrite_enums(abi_source)
    abi_declared = declared_symbols(abi_source)
    abi_missing = check_symbols(ABI_HEADER, abi_source, available)
    if abi_missing:
        sys.exit(f"{ABI_HEADER} declares OpenSSL symbols missing from {prefix / 'lib'}: {', '.join(abi_missing)}")

    with tempfile.TemporaryDirectory() as scratch:
        pathlib.Path(scratch, "ossl_abi.h").write_text(abi_rewritten)
        abi_check = os.path.join(scratch, "check_abi.c")
        pathlib.Path(abi_check).write_text(HEADERS + '#include "ossl_abi.h"\n')
        result = subprocess.run(["cc", "-fsyntax-only", "-Wall", "-Wextra", "-Werror",
                                 "-Wstrict-prototypes", "-I", scratch,
                                 *flags.stdout.split(), abi_check])
        if result.returncode != 0:
            sys.exit(f"{ABI_HEADER} declares OpenSSL otherwise than its headers do")
        print(f"{ABI_HEADER}: {len(abi_declared)} symbols and {len(abi_pairs)} constants agree with OpenSSL headers and Lean's bundled OpenSSL")

        for name in FILES:
            source = pathlib.Path(name).read_text()
            rewritten, pairs = rewrite_enums(source)
            path = os.path.join(scratch, "check.c")
            pathlib.Path(path).write_text(HEADERS + rewritten)
            result = subprocess.run(["cc", "-fsyntax-only", "-Wall", "-Wextra", "-Werror",
                                     "-Wstrict-prototypes", "-Wshadow",
                                     "-I", scratch,
                                     "-isystem", str(prefix / "include"),
                                     *flags.stdout.split(), path])
            if result.returncode != 0:
                sys.exit(f"{name} declares OpenSSL otherwise than its headers do")
            declared = declared_symbols(source)
            missing = check_symbols(name, source, available)
            if missing:
                sys.exit(f"{name} declares OpenSSL symbols missing from {prefix / 'lib'}: {', '.join(missing)}")
            print(f"{name}: {len(declared)} extra symbols and {len(pairs)} constants agree with OpenSSL headers and Lean's bundled OpenSSL")


if __name__ == "__main__":
    main()
