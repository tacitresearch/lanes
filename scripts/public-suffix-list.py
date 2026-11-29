#!/usr/bin/env python3
"""Writes `Lanes/Lib/Net/PublicSuffix/List.lean` and `oracles/publicsuffix/test_psl.txt` from
the Public Suffix List at the commit pinned below.

    python3 scripts/public-suffix-list.py            # fetch the pinned commit and write both
    python3 scripts/public-suffix-list.py --check    # fail if either differs from what it writes

To move to a newer list, set COMMIT and the two digests to the new commit's, run it, and run
`lake test`, which checks the lookup against the list's own tests.

Each rule is kept as the list writes it, and a rule with a label that is not ASCII also in its
A-label form (`xn--`, RFC 3492), so a host is found in either form.

Run from the repository root.
"""
import hashlib
import sys
import urllib.request

COMMIT = "5138c39538e3a32be452e7b3cb0fe68d2ce3e40a"
LIST_SHA256 = "92bb44fa2f00c134a669a60afaaace0ba2a60910e961192674baee810a3dd464"
TESTS_SHA256 = "8f50ad958916d6a8f79fba2363501475571acce752757f9126fe9d2f17dd920d"
BASE = f"https://raw.githubusercontent.com/publicsuffix/list/{COMMIT}/"
OUT = "Lanes/Lib/Net/PublicSuffix/List.lean"
TESTS_OUT = "oracles/publicsuffix/test_psl.txt"


def fetch(path, sha256):
    data = urllib.request.urlopen(BASE + path, timeout=60).read()
    digest = hashlib.sha256(data).hexdigest()
    if digest != sha256:
        sys.exit(f"{path} at {COMMIT} has SHA-256 {digest}, not {sha256}")
    return data.decode("utf-8")


def a_label(rule):
    return ".".join(l if l.isascii() else "xn--" + l.encode("punycode").decode("ascii")
                    for l in rule.split("."))


def sections(text):
    """The rules of the ICANN section and of the private section, each with its A-label form."""
    out = {"ICANN": [], "PRIVATE": []}
    section = None
    for line in text.splitlines():
        line = line.strip()
        if line.startswith("// ===BEGIN "):
            section = line.removeprefix("// ===BEGIN ").split()[0]
        elif line.startswith("// ===END "):
            section = None
        elif line and not line.startswith("//") and section:
            rule = line.split()[0]
            out[section].append(rule)
            if not rule.isascii():
                out[section].append(a_label(rule))
    return out["ICANN"], out["PRIVATE"]


def literal(rules):
    for r in rules:
        if '"' in r or "\\" in r or not r:
            sys.exit(f"a rule a Lean string cannot hold as written: {r!r}")
    return '"' + "\n".join(rules) + '"'


def lean(icann, private):
    return f"""/-
This Source Code Form is subject to the terms of the Mozilla Public License, v. 2.0. If a copy of
the MPL was not distributed with this file, You can obtain one at https://mozilla.org/MPL/2.0/.
The rules are the Public Suffix List's, not Lanes's, and keep the list's license.
-/
module

/-!
The Public Suffix List (https://publicsuffix.org) at commit `{COMMIT[:12]}`, written by
`scripts/public-suffix-list.py`: do not edit. A rule per line, as the list writes it, and after a
rule with labels that are not ASCII the same rule in A-labels.
-/

@[expose] public section

namespace Lanes.PublicSuffix

/-- The commit of `publicsuffix/list` the rules are from. -/
def commit : String := "{COMMIT}"

/-- The rules of the list's ICANN section; not inlined, so that a binary holds them once. -/
@[noinline] def icannRules : String := {literal(icann)}

/-- The rules of the list's private section, which the owners of domains asked for. -/
@[noinline] def privateRules : String := {literal(private)}

end Lanes.PublicSuffix
"""


def main():
    check = "--check" in sys.argv[1:]
    icann, private = sections(fetch("public_suffix_list.dat", LIST_SHA256))
    tests = fetch("tests/test_psl.txt", TESTS_SHA256)
    wanted = {OUT: lean(icann, private), TESTS_OUT: tests}
    stale = []
    for path, text in wanted.items():
        if check:
            try:
                current = open(path, encoding="utf-8").read()
            except FileNotFoundError:
                current = None
            if current != text:
                stale.append(path)
        else:
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
    if stale:
        sys.exit("not what the pinned list gives: " + ", ".join(stale))
    print(f"{len(icann)} ICANN and {len(private)} private rules from {COMMIT[:12]}"
          + ("" if check else f": {OUT}, {TESTS_OUT}"))


if __name__ == "__main__":
    main()
