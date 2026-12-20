"""Compile the actual Reset tutorial in a disposable application made by lanes new."""
import pathlib
import re
import subprocess
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[1]


def change(app):
    """Apply the documented Lean blocks to a fresh my-app, failing on template drift."""
    tutorial = (ROOT / "docs/TUTORIAL.md").read_text().split("## 4. Evolve")[1].split("## 6.")[0]
    blocks = re.findall(r"```lean\n(.*?)\n```", tutorial, re.S)

    def snippet(prefix):
        (result,) = [b for b in blocks if b.lstrip().startswith(prefix)]
        return result

    def replace(file, start, new, end=None):
        path = app / file
        source = path.read_text()
        if source.count(start) != 1:
            raise ValueError(f"{file}: expected exactly one {start!r}")
        a = source.index(start)
        b = source.index(end, a) if end else a + len(start)
        path.write_text(source[:a] + new + source[b:])

    replace("MyApp/Domain.lean", "/-- What the application writes:",
            snippet("/-- Reset the main") + "\n\n", "/-- Everything the application writes")
    web = "MyApp/Web.lean"
    replace(web, "namespace Routes", snippet("namespace Routes"), "\n\n/-- The page's stylesheet")
    handler = "  return answer request (← Http.HandlerM.cmd Cmd.increment)"
    replace(web, handler, handler + "\n\n" + snippet("def reset (request"))
    replace(web, "  endpoints := [", snippet("endpoints :="), "\n\n/-- The application's router")
    replace(web, "    </Form>", "    </Form>\n" + snippet("<Form"))
    checks = "Tests/Service.lean"
    replace(checks, "/-- Databases of", snippet("def resetChecks") + "\n\n/-- Databases of")
    replace(checks, "  let problem :", snippet("let problem") + "\n", "  [problem.toSearch")
    replace("Tests/Main.lean", "/-- The proofs built,", snippet("open Http.Loopback") + "\n\n/-- The proofs built,")
    replace("Tests/Main.lean", "inMemory, served]", "inMemory, served, resetTest]")
    replace("Tests/Main.lean", ".checks [modelCheck],", ".checks [modelCheck],\n      .results resetChecks,")
    replace("Proofs/Domain.lean", "  -- A command that reads and writes nothing", snippet("case reset"),
            "\n  unfold increment readCount")
    replace("Proofs/Domain.lean", "end MyApp", snippet("/-- Reset commits") + "\n\nend MyApp")
    replace("Proofs/Axioms.lean", "  MyApp.cmd_preserves,", "  MyApp.cmd_preserves,\n  MyApp.reset_sets_zero,")


def negative_controls(app):
    """Both broken transactions must compile. The positive post-state theorem must reject them."""
    domain = app / "MyApp/Domain.lean"
    original = domain.read_text()
    proof = (app / "Proofs/Domain.lean").read_text()
    first = proof[:proof.index("theorem reset_sets_zero")].count("\n") + 1
    mutants = [("\n  MyAppDb.countsRef.upsert_ next", ""),
               ("name := mainKey, value := 0", "name := mainKey, value := -1")]
    try:
        for old, new in mutants:
            if original.count(old) != 1:
                raise ValueError(f"stale Reset mutation {old!r}")
            domain.write_text(original.replace(old, new))
            subprocess.run(["lake", "build", "MyApp.Domain"], cwd=app, check=True)
            result = subprocess.run(["lake", "build", "Proofs.Domain"], cwd=app,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            errors = re.findall(r"Proofs/Domain.lean:(\d+):\d+:", result.stdout)
            if not result.returncode or not any(int(n) >= first for n in errors):
                raise RuntimeError(f"Reset proof did not catch {new!r}\n{result.stdout}")
    finally:
        domain.write_text(original)


def main():
    with tempfile.TemporaryDirectory() as tmp:
        app = pathlib.Path(tmp) / "my-app"
        subprocess.run(["lake", "exe", "lanes", "new", "my-app", "--dir", str(app),
                        "--lanes-path", str(ROOT)], cwd=ROOT, check=True)
        change(app)
        negative_controls(app)
        for args in (["build", "--wfail"], ["test"],
                     ["exe", "lanesReach", "--app", ".", "--receipt", "--write"],
                     ["exe", "lanesReach", "--app", "."]):
            subprocess.run(["lake", *args], cwd=app, check=True)


if __name__ == "__main__":
    main()
