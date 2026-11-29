#!/usr/bin/env python3
"""Writes the tables of `Lanes/Lib/Unicode/` that come from the Unicode Character Database at
the version pinned below:

- `Lanes/Lib/Unicode/GeneralCategoryRuns.lean`: every code point's General_Category
  (`UnicodeData.txt`, field 2), as runs from U+0000 to U+10FFFF.
- `Lanes/Lib/Unicode/NormalizationData.lean`: every code point's Canonical_Combining_Class
  (field 3) as runs, the canonical decomposition mappings (field 5, those with no `<tag>`), and
  the code points with two-code-point mappings that `DerivedNormalizationProps.txt` excludes
  from composition (Full_Composition_Exclusion).
- `Lanes/Lib/Mail/SeparatorForms.lean`: the code points past ASCII whose compatibility
  decomposition (field 5, with and without a `<tag>`, to the end) holds a separator of a mail
  address.
- `oracles/unicode/NormalizationTest.txt`: Unicode's conformance test for normalization, all of
  its lines, without their comments.
- `oracles/unicode/SHA256SUMS`: the SHA-256 of each file above, which `lake test` checks
  (`Tests/Oracle/Normalize.lean`), so that an edit of one by hand fails without the network.

    python3 scripts/unicode-tables.py                # fetch the pinned files and write
    python3 scripts/unicode-tables.py --check        # fail if a written file differs
    python3 scripts/unicode-tables.py --from DIR     # read copies in DIR instead of fetching

Each file is fetched from unicode.org, or else from Unicode's own mirror in
`unicode-org/unicodetools` at a pinned commit; its SHA-256 must be the one below either way.

To move to a newer version, set VERSION, the digests and the mirror's commit, run it, and move
`scripts/unicode-case-folding.py` and `oracles/unicode/main.py` to the same version, which is
the version of Python's `unicodedata` (Python 3.13 has 15.1.0): `lake exe lanesOracle category
normalize` compares the two.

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
    "DerivedNormalizationProps.txt": "8875dccee2bc1a7c1fe568a3b502a9e78c9e0495afd96b6568b4294d0ed1f7e1",
    "NormalizationTest.txt": "871238e37e3be0696ec2bd0891119a041b052da1a84485eda05a5438724b223e",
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


def property_lines(text, name):
    """The code points a `code ; name` or `first..last ; name` line of a property file lists."""
    out = set()
    for line in text.splitlines():
        fields = [f.strip() for f in line.split("#")[0].split(";")]
        if len(fields) >= 2 and fields[1] == name:
            ends = fields[0].split("..")
            out.update(range(int(ends[0], 16), int(ends[-1], 16) + 1))
    return out


# What `Lanes/Lib/Unicode/Normalize.lean` answers without reading a table. With the checks below,
# these make every line one that `Normalization.read` keeps.
FIRST_DECOMPOSITION = 0xC0
FIRST_MARK = 0x300
DECOMPOSITION_DEPTH = 4


def normalization(data, derived):
    classes = [int(data[c][3]) if c in data else 0 for c in range(CODE_POINTS)]
    mappings = {c: [int(x, 16) for x in f[5].split()]
                for c, f in sorted(data.items()) if f[5] and not f[5].startswith("<")}
    excluded = property_lines(derived, "Full_Composition_Exclusion")
    pairs = {c: to for c, to in mappings.items() if len(to) == 2 and c not in excluded}

    def depth(c):
        return 1 + max(depth(x) for x in mappings[c]) if c in mappings else 0

    if min(mappings) < FIRST_DECOMPOSITION:
        sys.exit(f"U+{min(mappings):04X} has a decomposition, below U+{FIRST_DECOMPOSITION:04X}")
    if any(classes[:FIRST_MARK]) or any(to[1] < FIRST_MARK for to in pairs.values()):
        sys.exit(f"a code point below U+{FIRST_MARK:04X} has a combining class or composes")
    if max(depth(c) for c in mappings) >= DECOMPOSITION_DEPTH:
        sys.exit(f"a decomposition is {DECOMPOSITION_DEPTH} mappings deep or more")
    if any(len(to) > 2 for to in mappings.values()):
        sys.exit("a canonical mapping has more than two code points")
    hangul = lambda c: 0x1100 <= c < 0x11C3 or 0xAC00 <= c < 0xD7A4
    if any(hangul(x) for c, to in mappings.items() for x in [c] + to):
        sys.exit("a canonical mapping is of or to a Hangul lead, vowel, trail or syllable")

    hexes = lambda codes: " ".join(f"{c:04X}" for c in codes)
    class_lines = runs(classes)
    mapping_lines = [hexes([c] + to) for c, to in mappings.items()]
    excluded_lines = [hexes([c]) for c in mappings if len(mappings[c]) == 2 and c in excluded]
    return f"""{NOTICE.format(source="UnicodeData.txt` and `DerivedNormalizationProps.txt")}
module

/-!
Unicode {VERSION}'s data for the canonical normalization forms, written by
`scripts/unicode-tables.py`: do not edit.
-/

@[expose] public section

namespace Lanes.Unicode

/-- The version of Unicode the data is from. -/
def normalizationVersion : String := "{VERSION}"

/-- Canonical_Combining_Class (`UnicodeData.txt`, field 3; 0 for a code point it does not list).
A line per run of code points with one class, from U+0000 up: how many, and the class. -/
@[noinline] def combiningClassText : String := "{chr(10).join(class_lines)}"

/-- The canonical decomposition mappings (`UnicodeData.txt`, field 5, those with no `<tag>`). A
line per code point: the code point and the one or two it maps to, in hex. -/
@[noinline] def decompositionText : String := "{chr(10).join(mapping_lines)}"

/-- The code points above that map to two code points and that composition does not give back
(`DerivedNormalizationProps.txt`, Full_Composition_Exclusion), in hex, a line each. -/
@[noinline] def compositionExclusionText : String := "{chr(10).join(excluded_lines)}"

end Lanes.Unicode
""", (f"{len(class_lines)} runs of Canonical_Combining_Class, {len(mapping_lines)} canonical "
      f"mappings and {len(excluded_lines)} composition exclusions")


# What `Mail.wordChar` refuses of ASCII, and the dot; U+3002 is a dot to UTS 46.
SEPARATORS = {chr(c) for c in range(128) if not 0x21 <= c <= 0x7E} | set('()<>[]:;@\\,".\u3002')


def separator_forms(data):
    def decomposed(c):
        mapping = [x for x in data[c][5].split() if not x.startswith("<")] if c in data else []
        return [y for x in mapping for y in decomposed(int(x, 16))] if mapping else [c]

    forms = [c for c in range(128, CODE_POINTS)
             if c == 0x3002 or any(chr(x) in SEPARATORS for x in decomposed(c))]
    ranges = []
    for c in forms:
        if ranges and ranges[-1][1] == c - 1:
            ranges[-1][1] = c
        else:
            ranges.append([c, c])
    lines, line = [], " "
    for first, last in ranges:
        pair = f" (0x{first:04X}, 0x{last:04X}),"
        if len(line + pair) > 100:
            lines.append(line)
            line = " "
        line += pair
    lines.append(line.rstrip(","))
    body = "\n".join(lines)
    return f"""{NOTICE.format(source="UnicodeData.txt")}
module

/-!
Unicode {VERSION}'s code points past ASCII whose compatibility decomposition (NFKD) holds a
separator of a mail address: a character of ASCII that no atom holds, a dot, or U+3002, which
UTS 46 makes a dot. Written by `scripts/unicode-tables.py`: do not edit.
-/

@[expose] public section

namespace Lanes.Mail

/-- Each pair is the first and the last code point of a run. -/
def separatorFormRanges : List (Nat × Nat) :=
  [{body.strip()}]

end Lanes.Mail
""", f"{len(forms)} forms of a separator of a mail address in {len(ranges)} runs"


def normalization_test(text):
    lines = [line.split("#")[0].strip() for line in text.splitlines()]
    lines = [line for line in lines if line]
    return "\n".join(lines) + "\n", f"{len(lines)} lines of NormalizationTest.txt"


def main():
    data = unicode_data(fetch("UnicodeData.txt"))
    check = "--check" in sys.argv[1:]
    files = [
        ("Lanes/Lib/Unicode/GeneralCategoryRuns.lean", general_category(data)),
        ("Lanes/Lib/Unicode/NormalizationData.lean",
            normalization(data, fetch("DerivedNormalizationProps.txt"))),
        ("Lanes/Lib/Mail/SeparatorForms.lean", separator_forms(data)),
        ("oracles/unicode/NormalizationTest.txt", normalization_test(fetch("NormalizationTest.txt"))),
    ]
    sums = "".join(f"{hashlib.sha256(text.encode('utf-8')).hexdigest()}  {path}\n"
                   for path, (text, _) in files)
    files.append(("oracles/unicode/SHA256SUMS", (sums, f"{len(files)} digests")))
    for path, (text, summary) in files:
        if check:
            try:
                current = open(path, encoding="utf-8", newline="").read()
            except FileNotFoundError:
                current = None
            if current != text:
                sys.exit(f"{path} is not what Unicode {VERSION} gives")
        else:
            with open(path, "w", encoding="utf-8", newline="") as f:
                f.write(text)
        print(f"{summary} of Unicode {VERSION}" + ("" if check else f": {path}"))


if __name__ == "__main__":
    main()
