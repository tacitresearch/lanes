#!/usr/bin/env python3
"""Writes the tables of `Lanes/Lib/Unicode/` that come from the Unicode Character Database at
the version pinned below:

- `Lanes/Lib/Unicode/GeneralCategoryRuns.lean`: every code point's General_Category
  (`UnicodeData.txt`, field 2), as runs from U+0000 to U+10FFFF.

    python3 scripts/unicode-tables.py                # fetch the pinned files and write
    python3 scripts/unicode-tables.py --check        # fail if a written file differs
    python3 scripts/unicode-tables.py --from DIR     # read copies in DIR instead of fetching

Each file is fetched from unicode.org, or else from Unicode's own mirror in
`unicode-org/unicodetools` at a pinned commit; its SHA-256 must be the one below either way.

To move to a newer version, set VERSION, the digests and the mirror's commit, run it, and move
`scripts/unicode-case-folding.py` and `oracles/unicode/main.py` to the same version, which is
the version of Python's `unicodedata` (Python 3.13 has 15.1.0): `lake exe lanesOracle category`
compares the two.

Run from the repository root.
"""
import hashlib
import os
import sys
import urllib.request

VERSION = "15.1.0"
MIRROR_COMMIT = "013a5971c6dd7b2129a4048a58a0db38d289f2dd"
SHA256 = {
    "UnicodeData.txt": "2fc713e6a31a87c4850a37fe2caffa4218180fadb5de86b43a143ddb4581fb86",
}
CODE_POINTS = 0x110000

NOTICE = """/-
The data is Unicode's `{source}`, Copyright © Unicode, Inc., under the Unicode License v3
(https://www.unicode.org/license.txt), which this notice and the URL keep with it.
-/"""


def fetch(name):
    args = sys.argv[1:]
    if "--from" in args:
        data = open(os.path.join(args[args.index("--from") + 1], name), "rb").read()
    else:
        urls = [
            f"https://www.unicode.org/Public/{VERSION}/ucd/{name}",
            f"https://raw.githubusercontent.com/unicode-org/unicodetools/{MIRROR_COMMIT}/unicodetools/data/ucd/{VERSION}/{name}",
        ]
        data, errors = None, []
        for url in urls:
            try:
                data = urllib.request.urlopen(url, timeout=60).read()
                break
            except OSError as e:
                errors.append(f"{url}: {e}")
        if data is None:
            sys.exit(f"{name} not fetched:\n" + "\n".join(errors))
    digest = hashlib.sha256(data).hexdigest()
    if digest != SHA256[name]:
        sys.exit(f"{name} {VERSION} has SHA-256 {digest}, not {SHA256[name]}")
    return data.decode("utf-8")


def unicode_data(text):
    """Each assigned code point's fields; a `First>`/`Last>` pair gives every code point between."""
    fields, first = {}, None
    for line in text.splitlines():
        f = line.split(";")
        code = int(f[0], 16)
        if f[1].endswith(", First>"):
            first = code
        elif f[1].endswith(", Last>"):
            for c in range(first, code + 1):
                fields[c] = f
            first = None
        else:
            fields[code] = f
    return fields


def runs(values):
    """A list as `length value` lines, one per run of equal values."""
    out, start = [], 0
    for i in range(1, len(values) + 1):
        if i == len(values) or values[i] != values[start]:
            out.append(f"{i - start} {values[start]}")
            start = i
    return out


def general_category(data):
    lines = runs([data[c][2] if c in data else "Cn" for c in range(CODE_POINTS)])
    body = "\n".join(lines)
    return f"""{NOTICE.format(source="UnicodeData.txt")}
module

/-!
Unicode {VERSION}'s General_Category of every code point (`UnicodeData.txt`, field 2; `Cn` for
one it does not list), written by `scripts/unicode-tables.py`: do not edit. A line per run of
code points with one category, from U+0000 up: how many, and the category.
-/

@[expose] public section

namespace Lanes.Unicode

/-- The version of Unicode the categories are from. -/
def generalCategoryVersion : String := "{VERSION}"

/-- The runs; not inlined, so that a binary holds them once. -/
@[noinline] def generalCategoryText : String := "{body}"

end Lanes.Unicode
""", f"{len(lines)} runs of General_Category"


def main():
    data = unicode_data(fetch("UnicodeData.txt"))
    check = "--check" in sys.argv[1:]
    for path, (text, summary) in [
        ("Lanes/Lib/Unicode/GeneralCategoryRuns.lean", general_category(data)),
    ]:
        if check:
            try:
                current = open(path, encoding="utf-8").read()
            except FileNotFoundError:
                current = None
            if current != text:
                sys.exit(f"{path} is not what Unicode {VERSION} gives")
        else:
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
        print(f"{summary} of Unicode {VERSION}" + ("" if check else f": {path}"))


if __name__ == "__main__":
    main()
