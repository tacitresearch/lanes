"""Tests of `scripts/app_extensions.py`, offline, with no Lean build:
`python3 -m unittest discover -s scripts -p 'test_*.py'`."""
import pathlib
import tempfile
import unittest

import app_extensions

HERE = pathlib.Path(__file__).resolve().parent


class Builds(unittest.TestCase):
    """An extension keeps the proofs only when they build; a broken proof is named."""

    def verdict(self, out, code=1):
        def read(path):
            if path.startswith("Proofs/"):
                return ["theorem cmd_preserves : True := by"]
            return ["def cmd : Nat := 0", "", "", "", "theorem kept_preserves : True := by"]
        return app_extensions.build_verdict(code, out, read)

    def test_a_build_that_passes_is_kept(self):
        self.assertEqual(self.verdict("Build completed successfully.", 0), ("kept", "every proof builds"))

    def test_a_proof_that_stops_building_is_broken_and_named(self):
        out = "error: Proofs/Domain.lean:1:2: Alternative `lanesExtension` has not been provided"
        self.assertEqual(self.verdict(out), ("broken", "Proofs/Domain.lean:1, theorem cmd_preserves"))

    def test_a_theorem_beside_its_code_that_stops_building_is_broken(self):
        self.assertEqual(self.verdict("error: Chat/Web.lean:5:2: unsolved goals"),
                         ("broken", "Chat/Web.lean:5, theorem kept_preserves"))

    def test_code_or_tests_that_do_not_build_are_invalid(self):
        self.assertEqual(self.verdict("error: Chat/Web.lean:3:0: b"),
                         ("invalid", "Chat/Web.lean:3 does not build: the extension does not "
                          "compile, fix its text here"))
        how, word = self.verdict("error: Tests/Main.lean:3:0: missing cases")
        self.assertEqual(how, "invalid")
        self.assertNotIn("mutant", word)

    def test_the_machine_is_an_error(self):
        self.assertEqual(self.verdict("error: Proofs/Domain.lean:1:2: x", None)[0], "error")
        self.assertEqual(self.verdict("error: ld.lld: undefined symbol: lean_foo")[0], "error")


class Applied(unittest.TestCase):
    """All of an application's extensions apply at once, and the files are written back."""

    def test_extensions_apply_together_and_are_undone(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp, "Web.lean")
            path.write_text("a\nb\n")
            entries = [("x one", str(path), "a\n", "a\nA\n"), ("x two", str(path), "b\n", "b\nB\n")]
            self.assertEqual(app_extensions.stale(entries), [])
            with app_extensions.extended(entries):
                self.assertEqual(path.read_text(), "a\nA\nb\nB\n")
            self.assertEqual(path.read_text(), "a\nb\n")
            try:
                with app_extensions.extended(entries):
                    raise RuntimeError
            except RuntimeError:
                pass
            self.assertEqual(path.read_text(), "a\nb\n")

    def test_an_old_text_not_there_once_is_stale(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = pathlib.Path(tmp, "Web.lean")
            path.write_text("a\na\n")
            self.assertEqual(app_extensions.stale([("x a", str(path), "a\n", "b\n"),
                                                   ("x c", str(path), "c", "d")]), ["x a", "x c"])


class Listed(unittest.TestCase):
    """Every application with proofs is extended, each extension adds to text its file holds
    once, and none touches a proof."""

    def test_every_extension_matches_uniquely_and_adds(self):
        root, seen, problems = HERE.parent, set(), []
        for name, rel, old, new in app_extensions.EXTENSIONS:
            app = app_extensions.app_of(rel)
            if name in seen:
                problems.append(f"duplicate name: {name}")
            seen.add(name)
            if not name.startswith(app.removeprefix("examples/") + " "):
                problems.append(f"not named after {app}: {name}")
            # A proof's classification of the commands (`SignedHooks`, `MadeAs`) names each
            # command with no default, so the harmless command declares its own: that is the one
            # edit of `Proofs/` an extension may make, and it is named so.
            if rel.split("/")[2] == "Tests" or (rel.split("/")[2] == "Proofs"
                                                 and "classification" not in name):
                problems.append(f"extends a proof or a test: {name}")
            path = root / rel
            count = path.read_text().count(old) if path.is_file() else 0
            if count != 1:
                problems.append(f"expected 1 match in {rel}, found {count}: {name} "
                                f"(update its entry in scripts/app_extensions.py)")
        for app in {app_extensions.app_of(e[1]) for e in app_extensions.EXTENSIONS}:
            if not any("lanes-extension" in new for _, rel, _, new in app_extensions.EXTENSIONS
                       if app_extensions.app_of(rel) == app):
                problems.append(f"no endpoint added to {app}")
        self.assertEqual(problems, [])

    def test_every_application_with_proofs_is_extended(self):
        proved = {str(p.parent.parent.relative_to(HERE.parent))
                  for p in (HERE.parent / "examples").glob("*/Proofs/Axioms.lean")}
        self.assertEqual({app_extensions.app_of(e[1]) for e in app_extensions.EXTENSIONS}, proved)


if __name__ == "__main__":
    unittest.main()
