"""Text as Python's `str.casefold` folds it, for `Tests/Oracle/CaseFold.lean`.

Reads the cases `lanesOracle` writes, one JSON object per line ({"id", "op", "in": hex}), and
answers one per line ({"id", "ok", "out"}). Op: casefold, of the input read as UTF-8; input that
is not UTF-8 is refused.

`str.casefold` is Unicode's full case folding, from the `unicodedata` of the Python that made the
environment, so the program refuses any but Unicode `VERSION`, the version
`scripts/unicode-case-folding.py` pins (Python 3.13 has it).
"""

import json
import sys
import unicodedata

VERSION = "15.1.0"
if unicodedata.unidata_version != VERSION:
    raise SystemExit(f"Python {sys.version.split()[0]} has Unicode {unicodedata.unidata_version}, "
                     f"not {VERSION}: make the environment with Python 3.13, as "
                     "LANES_PYTHON=python3.13 lake exe lanesOracle")


def answer(op, data):
    if op == "casefold":
        return data.decode("utf-8").casefold()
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
            except UnicodeDecodeError:
                result = {"id": c["id"], "ok": False}
            out.write(json.dumps(result, ensure_ascii=False) + "\n")


main()
