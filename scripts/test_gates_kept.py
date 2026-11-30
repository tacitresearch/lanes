"""Tests of `scripts/gates_kept.py`, offline: `python3 -m unittest discover -s scripts -p 'test_*.py'`."""
import unittest

from gates_kept import dropped, gates, replaced

GATE = "#guard_msgs in #print axioms "
BASE = {"A.x", "A.x'", "B.y"}


class Gates(unittest.TestCase):
    def test_names(self):
        doc = "/-- info: 'A.x' depends on axioms: [propext] -/\n"
        self.assertEqual(gates(f"{doc}{GATE}A.x\n\n{doc}{GATE}A.x'\n"), {"A.x", "A.x'"})

    def test_inert(self):
        for text in (f"/-\n{GATE}A.x\n-/\n", f"-- {GATE}A.x\n", f"#exit\n{GATE}A.x\n",
                     f"/- /- -/\n{GATE}A.x\n-/\n", f'def s := "\n{GATE}A.x\n"\n',
                     f"/-\n{GATE}A.x\n", "#print axioms A.x\n"):
            self.assertEqual(gates(text), set(), text)

    def test_after_a_comment(self):
        for before in ("/- a /- b -/ c -/\n", "-- /-\n", 'def s := "/-"\n', "/- \" -/\n",
                       "def q := '\"'\n", "def q := '\\\"'\n"):
            self.assertEqual(gates(f"{before}{GATE}A.x\n{before}"), {"A.x"}, before)


class Dropped(unittest.TestCase):
    def test_nothing_dropped(self):
        self.assertEqual(dropped(BASE, BASE | {"C.z"}, None), [])

    def test_dropped(self):
        self.assertEqual(dropped(BASE, {"A.x"}, None), ["A.x'", "B.y"])

    def test_named_as_replaced(self):
        for heading in ("## Gates replaced", "## Gates replaced:", "# gates replaced"):
            body = f"Fixes #1\n\n{heading}\n\n- `B.y` by `B.z`\n\n## Runs\n\n`A.x`\n"
            self.assertEqual(replaced(body), {"B.y", "B.z"})
            self.assertEqual(dropped(BASE, set(), body), ["A.x", "A.x'"])

    def test_a_mention_elsewhere_is_not_enough(self):
        self.assertEqual(dropped(BASE, BASE - {"B.y"}, "drops `B.y`"), ["B.y"])


if __name__ == "__main__":
    unittest.main()
