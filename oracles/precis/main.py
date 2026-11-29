"""PRECIS (RFC 8264, RFC 8265) as `precis_i18n` has it, and Bidi_Class as Python's standard
library has it, for `Tests/Oracle/Precis.lean`.

Reads the cases `lanesOracle` writes, one JSON object per line ({"id", "op", "in": hex}), and
answers one per line ({"id", "ok", "out"}). The input is read as UTF-8, and refused when it is
not. Ops over code points take `start count` in decimal and answer each run and its length, as
`PVALID:94 DISALLOWED:33`; a range that passes U+10FFFF is refused:

- derived: `precis_i18n.derived.derived_property`.
- bidi: `unicodedata.bidirectional`, `-` for a code point it gives none.
- marks: the marks of `Lanes/Lib/Unicode/PrecisData.lean`, each from `precis_i18n`'s own table
  or `unicodedata`: `i` default ignorable, `c` changed by NFKC, `j` old Hangul jamo, `v`
  combining class 9, the joining type `L`, `D`, `R` or `T`, and `g`, `h`, `k` for the scripts
  Greek, Hebrew, and Hiragana, Katakana or Han; `-` for none.
- lower: `str.lower` of the code point alone, in hex, `=` when it is the code point.
- width: `unicodedata.decomposition` in hex where it is tagged `<wide>` or `<narrow>`, else `=`.

Ops over a text:

- rtl, bidirule: `precis_i18n.bidi`'s `has_rtl` and `bidi_rule`; `bidirule` refuses the empty
  text.
- context: whether `precis_i18n.context.context_rule_error` passes every code point of the
  text whose derived property is CONTEXTJ or CONTEXTO.
- UsernameCaseMapped, UsernameCasePreserved, OpaqueString: the profile's `enforce`.

`precis_i18n` 1.1.0 is the release whose tables are of Unicode `VERSION`, the version
`scripts/unicode-tables.py` pins, and it reads the rest from the `unicodedata` of the Python that
made the environment, so the program refuses any other (Python 3.13 has it).
"""

import json
import sys
import unicodedata

from precis_i18n import get_profile
from precis_i18n.bidi import bidi_rule, has_rtl
from precis_i18n.context import context_rule_error
from precis_i18n.derived import CONTEXTJ, CONTEXTO, derived_property
from precis_i18n.unicode import UnicodeData

VERSION = "15.1.0"
if unicodedata.unidata_version != VERSION:
    raise SystemExit(f"Python {sys.version.split()[0]} has Unicode {unicodedata.unidata_version}, "
                     f"not {VERSION}: make the environment with Python 3.13, as "
                     "LANES_PYTHON=python3.13 lake exe lanesOracle")

UCD = UnicodeData()
PROFILES = {name: get_profile(name)
            for name in ("UsernameCaseMapped", "UsernameCasePreserved", "OpaqueString")}


class Refused(Exception):
    pass


def marks(c):
    joining = UCD._join_type(c)
    return ("i" * UCD.default_ignorable(c) + "c" * UCD.has_compat(c) + "j" * UCD.old_hangul_jamo(c)
            + "v" * UCD.combining_virama(c) + (joining if joining in ("L", "D", "R", "T") else "")
            + "g" * UCD.greek_script(c) + "h" * UCD.hebrew_script(c)
            + "k" * UCD.hiragana_katakana_han_script(c)) or "-"


def hexes(text):
    return ".".join(f"{ord(c):x}" for c in text)


def width(c):
    tag, *to = unicodedata.decomposition(chr(c)).split() or [""]
    return hexes(chr(int(x, 16)) for x in to) if tag in ("<wide>", "<narrow>") else "="


OF_CODE_POINT = {
    "derived": lambda c: derived_property(c, UCD)[0],
    "bidi": lambda c: unicodedata.bidirectional(chr(c)) or "-",
    "marks": marks,
    "lower": lambda c: "=" if chr(c).lower() == chr(c) else hexes(chr(c).lower()),
    "width": width,
}


def runs(text, value):
    fields = text.split(" ")
    if len(fields) != 2 or not all(f.isascii() and f.isdigit() for f in fields):
        raise Refused
    start, count = int(fields[0]), int(fields[1])
    if start + count > 0x110000:
        raise Refused
    out = []
    for c in range(start, start + count):
        v = value(c)
        if out and out[-1][0] == v:
            out[-1][1] += 1
        else:
            out.append([v, 1])
    return " ".join(f"{v}:{n}" for v, n in out)


def context(text):
    return all(not context_rule_error(text, i, UCD) for i, c in enumerate(text)
               if derived_property(ord(c), UCD)[0] in (CONTEXTJ, CONTEXTO))


def answer(op, text):
    if op in OF_CODE_POINT:
        return runs(text, OF_CODE_POINT[op])
    if op in PROFILES:
        return PROFILES[op].enforce(text)
    if op == "context":
        return context(text)
    if op == "rtl":
        return has_rtl(text, UCD)
    if op == "bidirule":
        if not text:
            raise Refused
        return bidi_rule(text, UCD)
    raise SystemExit(f"unknown op {op}")


def main():
    out = sys.stdout
    with open(sys.argv[1], encoding="utf-8") as cases:
        for line in cases:
            if not line.strip():
                continue
            c = json.loads(line)
            try:
                text = bytes.fromhex(c["in"]).decode("utf-8")
                result = {"id": c["id"], "ok": True, "out": answer(c["op"], text)}
            except (UnicodeError, Refused):
                result = {"id": c["id"], "ok": False}
            out.write(json.dumps(result, ensure_ascii=False) + "\n")


main()
