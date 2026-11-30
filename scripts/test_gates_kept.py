"""Tests of `scripts/gates_kept.py`, offline: `python3 -m unittest discover -s scripts -p 'test_*.py'`."""
import unittest

from gates_kept import dropped, gates, replaced

BASE = "#guard_msgs in #print axioms A.x\n#guard_msgs in #print axioms A.x'\n#print axioms B.y\n"


class Gates(unittest.TestCase):
    def test_names(self):
        self.assertEqual(gates(BASE), {"A.x", "A.x'", "B.y"})
        self.assertEqual(gates("-- #guard_msgs in #print axioms A.x\n"), set())

    def test_nothing_dropped(self):
        self.assertEqual(dropped(BASE, BASE + "#print axioms C.z\n", None), [])
        self.assertEqual(dropped(BASE, "".join(reversed(BASE.splitlines(True))), ""), [])

    def test_dropped_or_commented_out(self):
        self.assertEqual(dropped(BASE, "#print axioms A.x\n", None), ["A.x'", "B.y"])
        self.assertEqual(dropped(BASE, BASE.replace("#print axioms B", "-- #print axioms B"), ""),
                         ["B.y"])

    def test_named_as_replaced(self):
        body = "Fixes #1\n\n## Gates replaced\n\n- `B.y` by `B.z`\n\n## Runs\n\n`A.x`\n"
        self.assertEqual(replaced(body), {"B.y", "B.z"})
        self.assertEqual(dropped(BASE, "", body), ["A.x", "A.x'"])

    def test_a_mention_elsewhere_is_not_enough(self):
        self.assertEqual(dropped(BASE, "#print axioms A.x\n#print axioms A.x'\n", "drops `B.y`"),
                         ["B.y"])


if __name__ == "__main__":
    unittest.main()
