"""Unicode as Python's standard library has it, for `Tests/Oracle/CaseFold.lean`,
`Tests/Oracle/GeneralCategory.lean`, `Tests/Oracle/Normalize.lean` and
`Tests/Oracle/NameAddr.lean`.

Reads the cases `lanesOracle` writes, one JSON object per line ({"id", "op", "in": hex}), and
answers one per line ({"id", "ok", "out"}). The input is read as UTF-8, and refused when it is
not. Ops:

- casefold: the text as `str.casefold` folds it.
- category: the input is `start count` in decimal; `unicodedata.category` of each of `count`
  code points from `start`, as `Lu26 Ps1`: each run and its length. A range that passes
  U+10FFFF is refused.
- nfc, nfd: the text as `unicodedata.normalize` gives it in that form.
- separators: the input is `start count`; the code points past ASCII among `count` from `start`
  whose NFKD holds a character of ASCII that is no `atext`, a dot or U+3002, in decimal
  between spaces.

All are from the `unicodedata` of the Python that made the environment, so the program refuses
any but Unicode `VERSION`, the version `scripts/unicode-case-folding.py` and
`scripts/unicode-tables.py` pin (Python 3.13 has it).
"""

import json
import sys
import unicodedata

VERSION = "15.1.0"
if unicodedata.unidata_version != VERSION:
    raise SystemExit(f"Python {sys.version.split()[0]} has Unicode {unicodedata.unidata_version}, "
                     f"not {VERSION}: make the environment with Python 3.13, as "
                     "LANES_PYTHON=python3.13 lake exe lanesOracle")


class Refused(Exception):
    pass


def category_runs(text):
    fields = text.split(" ")
    if len(fields) != 2 or not all(f.isascii() and f.isdigit() for f in fields):
        raise Refused
    start, count = int(fields[0]), int(fields[1])
    if start + count > 0x110000:
        raise Refused
    runs = []
    for c in range(start, start + count):
        category = unicodedata.category(chr(c))
        if runs and runs[-1][0] == category:
            runs[-1][1] += 1
        else:
            runs.append([category, 1])
    return " ".join(f"{category}{n}" for category, n in runs)


SEPARATORS = {chr(c) for c in range(128) if not 0x21 <= c <= 0x7E} | set('()<>[]:;@\\,".\u3002')


def separator_forms(text):
    fields = text.split(" ")
    if len(fields) != 2 or not all(f.isascii() and f.isdigit() for f in fields):
        raise Refused
    start, count = int(fields[0]), int(fields[1])
    if start + count > 0x110000:
        raise Refused
    return " ".join(str(c) for c in range(max(start, 128), start + count)
                    if SEPARATORS & set(unicodedata.normalize("NFKD", chr(c))))


def answer(op, data):
    if op == "casefold":
        return data.decode("utf-8").casefold()
    if op == "category":
        return category_runs(data.decode("utf-8"))
    if op == "separators":
        return separator_forms(data.decode("utf-8"))
    if op in ("nfc", "nfd"):
        return unicodedata.normalize(op.upper(), data.decode("utf-8"))
    raise SystemExit(f"unknown op {op}")


def main():
    out = sys.stdout
    with open(sys.argv[1], encoding="utf-8") as cases:
        for line in cases:
            if not line.strip():
                continue
            c = json.loads(line)
            try:
                result = {"id": c["id"], "ok": True, "out": answer(c["op"], bytes.fromhex(c["in"]))}
            except (UnicodeDecodeError, Refused):
                result = {"id": c["id"], "ok": False}
            out.write(json.dumps(result, ensure_ascii=False) + "\n")


main()
