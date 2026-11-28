#!/usr/bin/env python3
"""Writes `Lanes/Lib/Unicode/CaseFolding.lean` from Unicode's `CaseFolding.txt` at the version
pinned below: the full case folding, the mappings of status C and F.

    python3 scripts/unicode-case-folding.py                 # fetch the pinned file and write
    python3 scripts/unicode-case-folding.py --check         # fail if the file differs
    python3 scripts/unicode-case-folding.py --from FILE     # read a copy instead of fetching

The file is fetched from unicode.org, or else from Unicode's own mirror in
`unicode-org/unicodetools` at a pinned commit; its SHA-256 must be the one below either way.

To move to a newer version, set VERSION, the digest and the mirror's commit, run it, and move
`oracles/unicode/main.py` to the same version, which is the version of Python's `unicodedata`
(Python 3.13 has 15.1.0): `lake exe lanesOracle casefold` compares the two.

Run from the repository root.
"""
import hashlib
import sys
import urllib.request

VERSION = "15.1.0"
SHA256 = "4e55acfdc32825a22e87670e9056a3bf94ad7c5400065778e9e10f8314372bcf"
MIRROR_COMMIT = "013a5971c6dd7b2129a4048a58a0db38d289f2dd"
URLS = [
    f"https://www.unicode.org/Public/{VERSION}/ucd/CaseFolding.txt",
    f"https://raw.githubusercontent.com/unicode-org/unicodetools/{MIRROR_COMMIT}/unicodetools/data/ucd/{VERSION}/CaseFolding.txt",
]
OUT = "Lanes/Lib/Unicode/CaseFolding.lean"


def fetch():
    args = sys.argv[1:]
    if "--from" in args:
        data = open(args[args.index("--from") + 1], "rb").read()
    else:
        data, errors = None, []
        for url in URLS:
            try:
                data = urllib.request.urlopen(url, timeout=60).read()
                break
            except OSError as e:
                errors.append(f"{url}: {e}")
        if data is None:
            sys.exit("CaseFolding.txt not fetched:\n" + "\n".join(errors))
    digest = hashlib.sha256(data).hexdigest()
    if digest != SHA256:
        sys.exit(f"CaseFolding.txt {VERSION} has SHA-256 {digest}, not {SHA256}")
    return data.decode("utf-8")


def mappings(text):
    """Each code point of status C or F and its folding, in hex, in the file's order."""
    out = []
    for line in text.splitlines():
        line = line.split("#")[0].strip()
        if not line:
            continue
        code, status, mapping = [f.strip() for f in line.split(";")[:3]]
        if status in ("C", "F"):
            out.append(code + " " + mapping)
    return out


def lean(lines):
    body = "\n".join(lines)
    return f"""/-
The mappings are Unicode's `CaseFolding.txt`, Copyright © Unicode, Inc., under the Unicode
License v3 (https://www.unicode.org/license.txt), which this notice and the URL keep with them.
-/
module

/-!
Unicode {VERSION}'s full case folding (`CaseFolding.txt`, the mappings of status C and F),
written by `scripts/unicode-case-folding.py`: do not edit. A line per code point: the code point
and the code points it folds to, in hex.
-/

@[expose] public section

namespace Lanes.Unicode

/-- The version of Unicode the mappings are from. -/
def caseFoldingVersion : String := "{VERSION}"

/-- The mappings; not inlined, so that a binary holds them once. -/
@[noinline] def caseFoldingText : String := "{body}"

end Lanes.Unicode
"""


def main():
    lines = mappings(fetch())
    text = lean(lines)
    if "--check" in sys.argv[1:]:
        try:
            current = open(OUT, encoding="utf-8").read()
        except FileNotFoundError:
            current = None
        if current != text:
            sys.exit(f"{OUT} is not what CaseFolding.txt {VERSION} gives")
    else:
        with open(OUT, "w", encoding="utf-8") as f:
            f.write(text)
    print(f"{len(lines)} mappings of Unicode {VERSION}"
          + ("" if "--check" in sys.argv[1:] else f": {OUT}"))


if __name__ == "__main__":
    main()
