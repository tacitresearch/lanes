"""Tests of `scripts/mutants.py --generated`, offline, with fake builds and shards:
`python3 -m unittest discover -s scripts -p 'test_*.py'`."""
import contextlib
import io
import json
import os
import pathlib
import signal
import subprocess
import sys
import tempfile
import textwrap
import time
import unittest
from unittest import mock

import mutants

HERE = pathlib.Path(__file__).resolve().parent


@contextlib.contextmanager
def directory(files):
    """A temporary directory holding `files`, as the working directory."""
    old = os.getcwd()
    with tempfile.TemporaryDirectory() as root:
        for name, text in files.items():
            path = pathlib.Path(root, name)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(textwrap.dedent(text))
        os.chdir(root)
        try:
            yield pathlib.Path(root)
        finally:
            os.chdir(old)


def build(script, limit_s=60):
    """A check whose build is `script` and whose tests pass."""
    return dict(cwd=".", build=script, run="true", limit_s=60, build_limit_s=limit_s)


FILES = {
    "A.lean": """\
        def step (s : Nat) : Nat := s + 1

        theorem step_pos (s : Nat) : 0 < step s := by omega
        """,
    "LanesTests/Axioms/A.lean": """\
        -- A
        lanes_gate [step_pos]
        """,
}


THEOREM = "error: A.lean:3:47: omega could not prove the goal"


class Verdicts(unittest.TestCase):
    """A failed build is a kill only at a Lean error at a line; the machine's failures are
    errors of the run."""

    def verdict(self, script, limit_s=60):
        with directory(FILES):
            return mutants.verdict_generated("A.lean", (1, 2), build(script, limit_s))

    # Each with a Lean error at a theorem's line, which would otherwise be a kill.
    def test_a_build_that_times_out_is_an_error(self):
        self.assertEqual(self.verdict(f"echo '{THEOREM}'; sleep 30", limit_s=1)[0], "error")

    def test_a_build_killed_by_a_signal_is_an_error(self):
        self.assertEqual(self.verdict(f"echo '{THEOREM}'; exit 137")[0], "error")
        self.assertEqual(self.verdict(f"echo '{THEOREM}'; kill -9 $$")[0], "error")

    def test_a_linker_error_is_an_error(self):
        out = "error: ld.lld: undefined symbol: lean_foo\nerror: build failed"
        self.assertEqual(self.verdict(f"echo '{out}'; exit 1")[0], "error")

    def test_a_full_disk_is_an_error(self):
        out = THEOREM + ": No space left on device"
        self.assertEqual(self.verdict(f"echo '{out}'; exit 1")[0], "error")

    def test_lean_killed_under_lake_is_an_error(self):
        out = THEOREM + "\nerror: Lean exited with code 137\nerror: build failed"
        self.assertEqual(self.verdict(f"echo '{out}'; exit 1")[0], "error")

    def test_a_theorem_that_stops_building_is_proved(self):
        out = "error: A.lean:3:47: omega could not prove the goal\nerror: build failed"
        self.assertEqual(self.verdict(f"echo '{out}'; exit 1")[0], "proved")
        out = "error: ././LanesTests/Axioms/A.lean:2:0: unexpected axioms"
        self.assertEqual(self.verdict(f"echo '{out}'; exit 1")[0], "proved")

    def test_its_own_declaration_is_invalid(self):
        out = "error: A.lean:1:28: type mismatch\nerror: build failed"
        self.assertEqual(self.verdict(f"echo '{out}'; exit 1")[0], "invalid")

    def test_a_passing_build_runs_the_tests(self):
        self.assertEqual(self.verdict("true")[0], "passed")


def shard_report(label, how="nobuild", done=True, of=1):
    return dict(shard=label, baseline=[], of=of, done=done,
                verdicts=[dict(name=f"A.lean:{label}", how=how, word="w", claims=["c"])])


class Resume(unittest.TestCase):
    def setUp(self):
        self.shard = [(f"A.lean:{i}", "A.lean", 0, f"change {i}", (1, 1), ["c"]) for i in range(6)]
        results = ["proved", "hung", "passed", "crashed", "error"]
        self.prior = dict(shard="1/1", baseline=[], of=6, done=False, verdicts=[
            dict(name=name, how=how, word="old", claims=claims)
            for (name, *_, claims), how in zip(self.shard, results)])

    def test_retries_problems_and_finishes_the_shard_in_order(self):
        with directory({"A.lean": "original", "old": json.dumps(self.prior)}), \
                mock.patch.object(mutants, "generated", return_value=self.shard), \
                mock.patch.object(mutants, "verdict", return_value=("passed", "ok")) as baseline, \
                mock.patch.object(mutants, "sh"), contextlib.redirect_stdout(io.StringIO()):
            def check(*_):
                return "proved", pathlib.Path("A.lean").read_text()
            with mock.patch.object(mutants, "verdict_generated", side_effect=check):
                mutants.run_generated([], {"--shard": "1/1", "--resume": "old", "--json": "new"})
            baseline.assert_called_once()
            report = json.loads(pathlib.Path("new").read_text())
            self.assertTrue(report["done"])
            self.assertEqual([v["word"] for v in report["verdicts"]],
                             ["old", "change 1", "change 2", "change 3", "change 4", "change 5"])
            self.assertEqual(report["verdicts"][2]["how"], "proved")
            self.assertEqual(pathlib.Path("A.lean").read_text(), "original")

    def test_only_new_standalone_targets(self):
        added = "A\tLanesTests/New.lean\nA\tLanesTests/More/Proof.lean\n"
        self.assertEqual(mutants.added_proofs(added), ["LanesTests.New", "LanesTests.More.Proof"])
        for other in ["M\tLanesTests/Axioms/Tests.lean", "D\tLanesTests/Main.lean",
                      "A\tLanesTests/not a module.lean", "A\tLanesTests/other"]:
            self.assertEqual(mutants.added_proofs(added + other), [])

    def test_standalone_proofs_only_reuse_passes_when_the_new_build_passes(self):
        for code in [0, 1, None]:
            with self.subTest(code=code), directory({"A.lean": "original", "old": json.dumps(self.prior)}), \
                    mock.patch.dict(os.environ, LANES_ADDED_PROOFS="LanesTests.New"), \
                    mock.patch.object(mutants, "generated", return_value=self.shard), \
                    mock.patch.object(mutants, "verdict", return_value=("passed", "ok")), \
                    mock.patch.object(mutants, "sh", return_value=(code, "")) as build, \
                    mock.patch.object(mutants, "verdict_generated", return_value=("proved", "new")), \
                    contextlib.redirect_stdout(io.StringIO()):
                mutants.run_generated([], {"--shard": "1/1", "--resume": "old", "--json": "new"})
                build.assert_any_call("lake build LanesTests.New")
                results = [v["how"] for v in json.loads(pathlib.Path("new").read_text())["verdicts"]]
                self.assertEqual(results, ["proved", "proved", "passed" if code == 0 else "proved",
                                           "proved", "proved", "proved"])

    def test_rejects_stale_or_inconsistent_reports(self):
        for changes in [dict(shard="1/2"), dict(of=5), dict(baseline=["failed"]), dict(done=True),
                        dict(verdicts=self.prior["verdicts"][1:]),
                        dict(verdicts=[dict(self.prior["verdicts"][0], claims=["other"])])]:
            with self.subTest(changes=changes), self.assertRaises(SystemExit):
                mutants.reusable(dict(self.prior, **changes), "1/1", self.shard)


class Collect(unittest.TestCase):
    """`--collect-generated` fails on a missing or unfinished shard and on an error."""

    def collect(self, reports, shards=2):
        with directory({f"g{i}.json": json.dumps(r) for i, r in enumerate(reports)}) as root:
            files = sorted(str(p) for p in root.glob("*.json"))
            with contextlib.redirect_stdout(io.StringIO()) as out:
                with self.assertRaises(SystemExit) as stop:
                    mutants.collect_generated(files + ["--shards", str(shards)])
            return stop.exception.code, out.getvalue()

    def test_every_shard(self):
        self.assertEqual(self.collect([shard_report("1/2"), shard_report("2/2")])[0], 0)

    def test_a_survivor_fails_nothing(self):
        code, out = self.collect([shard_report("1/2", "passed"), shard_report("2/2")])
        self.assertEqual(code, 0)
        self.assertIn("SURVIVED", out)

    def test_a_hang_fails_with_the_mutant_named(self):
        code, out = self.collect([shard_report("1/2", "hung"), shard_report("2/2")])
        self.assertEqual(code, 1)
        self.assertIn("HUNG     A.lean:1/2", out)

    def test_a_missing_shard_fails(self):
        code, out = self.collect([shard_report("1/2")])
        self.assertEqual(code, 1)
        self.assertIn("MISSING  shard 2/2", out)

    def test_no_shard_at_all_fails(self):
        self.assertEqual(self.collect([])[0], 1)

    def test_an_unfinished_shard_fails(self):
        code, out = self.collect([shard_report("1/2"), shard_report("2/2", done=False, of=5)])
        self.assertEqual(code, 1)
        self.assertIn("UNFINISHED shard 2/2", out)

    def test_an_error_fails_and_is_no_kill(self):
        code, out = self.collect([shard_report("1/2", "error"), shard_report("2/2")])
        self.assertEqual(code, 1)
        self.assertIn("0 killed by a proof, 1 by another definition", out)
        self.assertIn("1 errors of the run", out)

    def test_a_shard_of_another_run_fails(self):
        self.assertEqual(self.collect([shard_report("1/2"), shard_report("2/3")])[0], 1)


class Mutants(unittest.TestCase):
    def test_a_statement_is_not_mutated(self):
        lines = textwrap.dedent("""\
            def Bounded (xs : List Nat) (n : Nat) : Prop :=
              xs.length ≤ n
            def Bounded.Of (xs : List Nat)
                (n : Nat) : List Nat → Prop
              | ys => ys.length ≤ n
            def bounded (xs : List Nat) (n : Nat) : Bool :=
              xs.length ≤ n
            """).splitlines()
        self.assertEqual([i for _, i, _, _ in mutants.mutants_in("A.lean", lines)], [6])

    def test_a_sound_directory_names_what_it_imports(self):
        files = {
            "Lanes/Db/Sound.lean": "module\npublic import Lanes.Db.Model\npublic import Lanes.Proof.List\n",
            "Lanes/Db/Model.lean": "",
            "Lanes/Proof/List.lean": "",
            "Lanes/Lib/Mail/Sound.lean": "module\npublic import Lanes.Lib.Mail.AddressSound\n",
            "Lanes/Lib/Mail/Address.lean": "",
            "Lanes/Lib/Mail/AddressSound.lean": "",
        }
        with directory(files):
            self.assertEqual(mutants.sources("Lanes.Db.Sound"), ["Lanes/Db/Model.lean"])
            self.assertEqual(mutants.sources("Lanes.Lib.Mail.Sound"), ["Lanes/Lib/Mail/Address.lean"])
            self.assertEqual(mutants.sources("Lanes.Lib.Mail.AddressSound"),
                             ["Lanes/Lib/Mail/Address.lean"])

    def test_the_checker_runs_its_checks(self):
        self.assertIn("lanesCheck", mutants.check_of("Lanes/Check/Search.lean")["run"])
        self.assertNotIn("lanesCheck", mutants.check_of("Lanes/Db/Model.lean")["run"])


class Restore(unittest.TestCase):
    def test_nested_mutations_release_their_caches_even_on_failure(self):
        with directory({"A.lean": "a", "B.lean": "b"}):
            original = os.environ.get("LAKE_CACHE_DIR")
            with mutants.mutated(pathlib.Path("A.lean"), "x"):
                outer = pathlib.Path(os.environ["LAKE_CACHE_DIR"])
                self.assertTrue(outer.is_absolute())
                with self.assertRaisesRegex(RuntimeError, "failed"):
                    with mutants.mutated(pathlib.Path("B.lean"), "y"):
                        inner = pathlib.Path(os.environ["LAKE_CACHE_DIR"])
                        (inner / "lanesTest").write_text("binary")
                        raise RuntimeError("failed")
                self.assertFalse(inner.exists())
                self.assertTrue(outer.is_dir())
                self.assertEqual(os.environ["LAKE_CACHE_DIR"], str(outer))
            self.assertFalse(outer.exists())
            self.assertEqual(os.environ.get("LAKE_CACHE_DIR"), original)

    def test_sigterm_writes_the_file_back(self):
        with directory({"A.lean": "original\n"}) as root:
            child = subprocess.Popen([sys.executable, "-c", textwrap.dedent(f"""\
                import pathlib, sys, time
                sys.path.insert(0, {str(HERE)!r})
                import mutants
                mutants.stop_on_signals()
                with mutants.mutated(pathlib.Path("A.lean"), "mutant\\n"):
                    print("ready", flush=True)
                    mutants.sh("sleep 30")
                """)], cwd=root, stdout=subprocess.PIPE, text=True)
            self.assertEqual(child.stdout.readline().strip(), "ready")
            self.assertEqual((root / "A.lean").read_text(), "mutant\n")
            time.sleep(0.2)
            child.send_signal(signal.SIGTERM)
            self.assertEqual(child.wait(timeout=10), 128 + signal.SIGTERM)
            child.stdout.close()
            self.assertEqual((root / "A.lean").read_text(), "original\n")


class ListedMutants(unittest.TestCase):
    """Every hand-written mutant in `mutants.MUTANTS` matches an existing file uniquely."""

    def test_every_listed_mutant_matches_uniquely(self):
        root = HERE.parent
        seen = set()
        problems = []
        for entry in mutants.MUTANTS:
            name, rel, old, new = entry[:4]
            check = entry[4] if len(entry) > 4 else "lanesTest"
            if name in seen:
                problems.append(f"duplicate name: {name}")
            seen.add(name)
            if check not in mutants.CHECKS:
                problems.append(f"unknown check {check!r}: {name}")
            if old == new:
                problems.append(f"no-op mutant: {name}")
            path = root / rel
            if not path.is_file():
                problems.append(f"missing file {rel}: {name}")
                continue
            count = path.read_text().count(old)
            if count != 1:
                problems.append(f"expected 1 match in {rel}, found {count}: {name}")
        self.assertEqual(problems, [])

    def test_listed_build_signal_and_oom_are_errors_not_kills(self):
        with directory(FILES):
            self.assertEqual(mutants.verdict(build("exit 137"))[0], "error")
            self.assertEqual(mutants.verdict(build("kill -9 $$"))[0], "error")
            self.assertEqual(mutants.verdict(build("echo 'No space left on device'; exit 1"))[0], "error")
            self.assertEqual(mutants.verdict(build("sleep 30", limit_s=1))[0], "error")

    def test_a_group_of_tests_that_did_not_end_is_a_hang_with_its_name(self):
        def ends(script):
            return mutants.verdict(dict(cwd=".", build="true", run=script, limit_s=60))
        group = "echo 'FAIL (test) live store: not ended after 180000 ms'; exit 1"
        with directory(FILES):
            self.assertEqual(ends(group), ("hung", "no test failed and a group of tests did not end "
                                                   "(live store: not ended after 180000 ms)"))
            how, word = ends("echo 'FAIL (test) a: b'; " + group)
            self.assertEqual(how, "failed")
            self.assertIn("live store: not ended after 180000 ms", word)
            self.assertEqual(mutants.verdict(dict(cwd=".", build="true", run="sleep 30",
                                                  limit_s=1))[0], "hung")

    def test_every_check_runs_the_tests_under_the_group_limit(self):
        for check in (*mutants.CHECKS.values(), mutants.PROOFS, mutants.PROOFS_AND_CHECKS):
            self.assertIn(f"LANES_TEST_LIMIT_S={mutants.GROUP_LIMIT_S} ", check["run"])
            self.assertLess(mutants.GROUP_LIMIT_S, check["limit_s"])

    def test_collect_fails_on_crashed_and_error(self):
        entries = [("m1", "A.lean", "a", "b", "lanesTest")]
        for bad in ("crashed", "error", "hung"):
            report = dict(baseline=[], verdicts=[dict(name="m1", how=bad, word="boom")])
            with directory({"v.json": json.dumps(report)}) as root:
                with contextlib.redirect_stdout(io.StringIO()):
                    with self.assertRaises(SystemExit) as stop:
                        mutants.collect([str(root / "v.json")], entries)
                self.assertEqual(stop.exception.code, 1)


class AxiomHeaders(unittest.TestCase):
    """Every module header in `LanesTests/Axioms/*.lean` is parseable and maps to an existing module."""

    def test_malformed_header_raises(self):
        files = {
            "LanesTests/Axioms/Bad.lean": "-- Lanes.Db.SequencedSound (Phase 6a)\nlanes_gate [x]\n",
            "TRUST.md": "",
        }
        with directory(files):
            with self.assertRaises(ValueError):
                mutants.claimed_files()

    def test_all_repo_axiom_headers_are_valid_and_claimed(self):
        old = os.getcwd()
        os.chdir(HERE.parent)
        try:
            claimed = mutants.claimed_files()
            self.assertIn("Lanes/Db/DbM.lean", claimed)
            self.assertIn("Lanes/Web/Http/Route.lean", claimed)
            for gate in sorted(pathlib.Path("LanesTests/Axioms").glob("*.lean")):
                for lineno, text in enumerate(gate.read_text().splitlines(), 1):
                    if text.startswith("-- "):
                        m = mutants.re.match(r"^-- ([A-Z][\w.]*)$", text)
                        self.assertIsNotNone(m, f"{gate}:{lineno}: non-standard header {text!r}")
                        mod_path = pathlib.Path(m.group(1).replace(".", "/") + ".lean")
                        self.assertTrue(mod_path.is_file(), f"{gate}:{lineno}: missing {mod_path}")
        finally:
            os.chdir(old)


class TrustedEntries(unittest.TestCase):
    """A file is trusted when TRUST.md lists it with a line count, not when its prose names it."""

    FILES = {
        "LanesTests/Axioms/Db.lean":
            "-- Lanes.Db.LeaseSound\nlanes_gate [\n  Lanes.Db.Lease.oneLease\n]\n"
            "-- Lanes.Web.RunSound\nlanes_gate [Lanes.Web.run_ok]\n",
        "Lanes/Db/Lease.lean": "", "Lanes/Db/LeaseSound.lean": "",
        "Lanes/Web/Run.lean": "", "Lanes/Web/RunSound.lean": "",
        "TRUST.md":
            "`Lanes/Web/Run.lean`, 12 lines\n"
            "- **Does:** Performs the steps of a worker's programs (`Lanes/Db/Lease.lean`).\n"
            "- A claim. proved: `Lanes.Db.Lease.oneLease`\n- Another. proved: `Lanes.Web.run_ok`\n",
    }

    def test_entries_are_the_counted_paths(self):
        self.assertEqual(mutants.trusted_entries(self.FILES["TRUST.md"]), {"Lanes/Web/Run.lean"})

    def test_a_file_named_in_prose_is_mutated_and_a_listed_one_is_not(self):
        with directory(self.FILES):
            self.assertEqual(list(mutants.claimed_files()), ["Lanes/Db/Lease.lean"])

    def test_lease_is_mutated_in_the_repository(self):
        old = os.getcwd()
        os.chdir(HERE.parent)
        try:
            self.assertIn("Lanes/Db/Lease.lean", mutants.claimed_files())
            self.assertTrue(any(file == "Lanes/Db/Lease.lean" for _, file, *_ in mutants.MUTANTS))
        finally:
            os.chdir(old)


if __name__ == "__main__":
    unittest.main()
