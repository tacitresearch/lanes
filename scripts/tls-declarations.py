#!/usr/bin/env python3
"""Checks the OpenSSL declarations of `native/ossl_abi.h` and every C file of `native/` against
the system's OpenSSL headers.

The OpenSSL that these files link is the one Lean's toolchain ships, which has no headers, so
`native/ossl_abi.h` declares what they call. This compiles the header and each C file with the
system's headers included first and `ossl_abi.h`'s constants turned into assertions: a function
declared otherwise than OpenSSL declares it, or a constant of another value, does not compile.
It needs a C compiler and OpenSSL's headers (`libssl-dev`, or Homebrew's `openssl@3` found
through pkg-config); CI runs it on Linux. Run from the repository root.
"""
import os
import re
import subprocess
import sys
import tempfile

HEADERS = ("#include <openssl/ssl.h>\n#include <openssl/x509v3.h>\n#include <openssl/err.h>\n"
           "#include <openssl/evp.h>\n#include <openssl/x509.h>\n#include <openssl/pem.h>\n"
           "#include <openssl/sha.h>\n#include <openssl/hmac.h>\n#include <openssl/crypto.h>\n"
           "#include <openssl/kdf.h>\n#include <openssl/param_build.h>\n")
lean = subprocess.run(["lean", "--print-prefix"], capture_output=True, text=True, check=True)
flags = subprocess.run(["pkg-config", "--cflags", "openssl"], capture_output=True, text=True)

abi_source = open("native/ossl_abi.h").read()
pairs = []
if "enum {" in abi_source:
    start = abi_source.index("enum {")
    end = abi_source.index("};", start) + 2
    pairs = re.findall(r"(\w+) = (0x[0-9a-fA-F]+|\d+)", abi_source[start:end])
    asserts = "\n".join(f'_Static_assert({k} == {v}, "{k}");' for k, v in pairs)
    abi_source = abi_source[:start] + asserts + abi_source[end:]

with tempfile.TemporaryDirectory() as scratch:
    open(os.path.join(scratch, "ossl_abi.h"), "w").write(abi_source)
    abi_check = os.path.join(scratch, "check_abi.c")
    open(abi_check, "w").write(HEADERS + '#include "ossl_abi.h"\n')
    result = subprocess.run(["cc", "-fsyntax-only", "-Wall", "-Wextra", "-Werror",
                             "-Wstrict-prototypes", "-I", scratch, *flags.stdout.split(), abi_check])
    if result.returncode != 0:
        sys.exit("native/ossl_abi.h declares OpenSSL otherwise than its headers do")
    print(f"native/ossl_abi.h: its declarations and {len(pairs)} constants agree with OpenSSL's headers")

    for name in ["native/tls.c", "native/verify.c", "native/lanes.c", "native/aead.c"]:
        source = open(name).read()
        path = os.path.join(scratch, "check.c")
        open(path, "w").write(HEADERS + source)
        result = subprocess.run(["cc", "-fsyntax-only", "-Wall", "-Wextra", "-Werror",
                                 "-Wstrict-prototypes", "-Wshadow",
                                 "-I", scratch,
                                 "-isystem", os.path.join(lean.stdout.strip(), "include"),
                                 *flags.stdout.split(), path])
        if result.returncode != 0:
            sys.exit(f"{name} declares OpenSSL otherwise than its headers do")
        print(f"{name}: its declarations agree with OpenSSL's headers")
