"""Tests of `scripts/app_mutants.py`, offline, with no Lean build:
`python3 -m unittest discover -s scripts -p 'test_*.py'`."""
import pathlib
import unittest

import app_mutants

HERE = pathlib.Path(__file__).resolve().parent

PROOFS = """\
namespace Chat

/-- A line said is stored. -/
theorem say_visible (line : Line) :
    True := by
  trivial

@[simp] private theorem helper : True := trivial

lanes_gate [
  Chat.say_visible,
  Chat.other,
]
""".splitlines()


class Declarations(unittest.TestCase):
    def test_a_line_of_a_proof_names_its_theorem(self):
        self.assertEqual(app_mutants.declaration(PROOFS, 6), "theorem say_visible")
        self.assertEqual(app_mutants.declaration(PROOFS, 8), "theorem helper")

    def test_a_gate_names_what_it_prints(self):
        self.assertEqual(app_mutants.declaration(PROOFS, 11), "gate Chat.say_visible")
        self.assertEqual(app_mutants.declaration(PROOFS, 12), "gate Chat.other")
        self.assertEqual(app_mutants.declaration(["lanes_gate [Chat.say_visible]"], 1), "gate Chat.say_visible")

    def test_a_line_before_every_declaration(self):
        self.assertEqual(app_mutants.declaration(PROOFS, 1), "no declaration")
        self.assertEqual(app_mutants.declaration([], 3), "no declaration")


class Builds(unittest.TestCase):
    """A failed build is a kill by a proof only at a Lean error in `Proofs/` or in a theorem of the
    application's own code."""

    def verdict(self, out, code=1):
        return app_mutants.build_verdict(code, out, 60, lambda path: PROOFS)

    def test_a_build_that_passes(self):
        self.assertEqual(self.verdict("Build completed successfully.", 0)[0], "passed")

    def test_a_proof_that_stops_building_is_proved_and_named(self):
        out = "error: Proofs/Domain.lean:6:2: unsolved goals\nerror: build failed"
        self.assertEqual(self.verdict(out), ("proved", "Proofs/Domain.lean:6, theorem say_visible"))
        out = "error: ././Proofs/Axioms.lean:11:0: ❌️ Docstring on `#guard_msgs` does not match"
        self.assertEqual(self.verdict(out), ("proved", "Proofs/Axioms.lean:11, gate Chat.say_visible"))

    def test_every_declaration_is_named_once_whatever_the_order_of_the_output(self):
        out = ("error: Proofs/Service.lean:8:0: a\nerror: Proofs/Domain.lean:6:2: b\n"
               "error: Proofs/Domain.lean:5:2: c\nerror: Proofs/Axioms.lean:11:0: d")
        self.assertEqual(self.verdict(out)[1], "Proofs/Axioms.lean:11, gate Chat.say_visible, "
                         "and 2 more (theorem say_visible, theorem helper)")

    def test_production_code_that_does_not_build_is_invalid(self):
        out = "error: Chat/Domain.lean:80:4: type mismatch\nerror: build failed"
        self.assertEqual(self.verdict(out), ("invalid", "Chat/Domain.lean:80 does not build: type mismatch"))
        out = "error: Proofs/Domain.lean:6:2: a\nerror: Chat/Web.lean:3:0: b"
        self.assertEqual(self.verdict(out)[0], "invalid")

    def test_a_theorem_beside_its_code_that_stops_building_is_proved(self):
        out = "error: Chat/Web.lean:6:2: unsolved goals\nerror: build failed"
        self.assertEqual(self.verdict(out), ("proved", "Chat/Web.lean:6, theorem say_visible"))
        out = "error: Chat/Web.lean:6:2: a\nerror: Tests/Main.lean:4:0: b"
        self.assertEqual(self.verdict(out), ("proved", "Chat/Web.lean:6, theorem say_visible"))
        out = "error: Chat/Web.lean:6:2: a\nerror: Chat/Web.lean:1:0: b"
        self.assertEqual(self.verdict(out)[0], "invalid")

    def test_a_test_that_does_not_build_is_tested(self):
        out = "error: Tests/Service.lean:40:0: the check found a counterexample"
        self.assertEqual(self.verdict(out), ("tested", "Tests/Service.lean:40 does not build"))

    def test_the_machine_is_an_error_and_no_kill(self):
        theorem = "error: Proofs/Domain.lean:6:2: unsolved goals"
        self.assertEqual(self.verdict(theorem, None)[0], "error")
        self.assertEqual(self.verdict(theorem, 137)[0], "error")
        self.assertEqual(self.verdict(theorem, -9)[0], "error")
        self.assertEqual(self.verdict(theorem + ": No space left on device")[0], "error")
        self.assertEqual(self.verdict(theorem + "\nerror: Lean exited with code 137")[0], "error")
        self.assertEqual(self.verdict("error: ld.lld: undefined symbol: lean_foo")[0], "error")

    def test_the_tests_verdicts(self):
        self.assertEqual(app_mutants.test_verdict("failed", "FAIL a"), ("tested", "FAIL a"))
        self.assertEqual(app_mutants.test_verdict("passed", "w"), ("survived", "w"))
        for how in ("hung", "crashed", "error"):
            self.assertEqual(app_mutants.test_verdict(how, "w"), (how, "w"))


ENTRIES = [("chat say: a", "examples/chat/Chat/Domain.lean", "a", "b"),
           ("chat say: b", "examples/chat/Chat/Domain.lean", "c", "d"),
           ("counter increment: a", "examples/counter/Counter/Domain.lean", "a", "b")]


class Gate(unittest.TestCase):
    """The gate passes on mutants a proof kills and on those a test kills that are listed."""

    def gate(self, hows, tested=()):
        verdicts = {m[0]: (how, "w") for m, how in zip(ENTRIES, hows) if how}
        lines, counts, failed = app_mutants.gate(ENTRIES, verdicts, {n: "why" for n in tested})
        return "\n".join(lines), counts, failed

    def test_every_mutant_proved_passes(self):
        out, counts, failed = self.gate(["proved"] * 3)
        self.assertFalse(failed)
        self.assertEqual(counts, {"examples/chat": {"proved": 2}, "examples/counter": {"proved": 1}})

    def test_a_survivor_fails(self):
        out, _, failed = self.gate(["proved", "survived", "proved"])
        self.assertTrue(failed)
        self.assertIn("SURVIVED chat say: b", out)

    def test_a_mutant_only_a_test_kills_fails_unless_listed(self):
        out, counts, failed = self.gate(["proved", "tested", "proved"])
        self.assertTrue(failed)
        self.assertIn("UNLISTED chat say: b", out)
        self.assertEqual(counts["examples/chat"], {"proved": 1, "unlisted": 1})
        out, counts, failed = self.gate(["proved", "tested", "proved"], ["chat say: b"])
        self.assertFalse(failed)
        self.assertIn("tested   chat say: b: w; listed: why", out)
        self.assertEqual(counts["examples/chat"], {"proved": 1, "tested": 1})

    def test_a_listed_mutant_a_proof_kills_fails(self):
        out, _, failed = self.gate(["proved"] * 3, ["chat say: b"])
        self.assertTrue(failed)
        self.assertIn("LISTED   chat say: b", out)

    def test_a_listed_mutant_that_survives_fails(self):
        self.assertTrue(self.gate(["proved", "survived", "proved"], ["chat say: b"])[2])

    def test_a_listed_name_that_is_no_mutant_fails(self):
        out, _, failed = self.gate(["proved"] * 3, ["chat say: gone"])
        self.assertTrue(failed)
        self.assertIn("UNKNOWN  chat say: gone", out)

    def test_every_other_verdict_fails(self):
        for how in ("invalid", "stale", "hung", "crashed", "error", None):
            out, _, failed = self.gate(["proved", how, "proved"])
            self.assertTrue(failed, how)
            self.assertIn(app_mutants.WORDS[how or "missing"], out)

    def test_the_table_counts_each_application_and_the_total(self):
        _, counts, _ = self.gate(["proved", "tested", "survived"], ["chat say: b"])
        rows = [line.split() for line in app_mutants.table(counts)[1:]]
        self.assertEqual(rows, [["chat", "2", "1", "1", "0", "0"],
                                ["counter", "1", "0", "0", "1", "0"],
                                ["total", "3", "1", "1", "1", "0"]])
        _, counts, _ = self.gate(["proved", "tested", None])
        self.assertEqual(app_mutants.table(counts)[-1].split(), ["total", "3", "1", "0", "0", "2"])


class Listed(unittest.TestCase):
    """Every mutant names an application, is named once, and changes text its file holds once."""

    def test_every_mutant_matches_uniquely(self):
        root, seen, problems = HERE.parent, set(), []
        for name, rel, old, new in app_mutants.MUTANTS:
            app = app_mutants.app_of(rel)
            if name in seen:
                problems.append(f"duplicate name: {name}")
            seen.add(name)
            if not name.startswith(app.removeprefix("examples/") + " "):
                problems.append(f"not named after {app}: {name}")
            if rel.split("/")[2] in ("Proofs", "Tests"):
                problems.append(f"mutates a proof or a test: {name}")
            if old == new:
                problems.append(f"no-op mutant: {name}")
            if not (root / app / "Proofs" / "Axioms.lean").is_file():
                problems.append(f"no axiom gate in {app}: {name}")
            path = root / rel
            count = path.read_text().count(old) if path.is_file() else 0
            if count != 1:
                problems.append(f"expected 1 match in {rel}, found {count}: {name} "
                                f"(update its entry in scripts/app_mutants.py)")
        self.assertEqual(problems, [])

    def test_every_listed_name_is_a_mutant_with_a_reason(self):
        names = {m[0] for m in app_mutants.MUTANTS}
        for name, reason in app_mutants.TESTED.items():
            self.assertIn(name, names)
            self.assertTrue(reason.strip(), name)

    def test_every_application_with_an_axiom_gate_has_mutants(self):
        gated = {str(p.parent.parent.relative_to(HERE.parent))
                 for p in (HERE.parent / "examples").glob("*/Proofs/Axioms.lean")}
        self.assertEqual({app_mutants.app_of(m[1]) for m in app_mutants.MUTANTS}, gated)


if __name__ == "__main__":
    unittest.main()
