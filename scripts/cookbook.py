"""Compile the cookbook's literal Lean blocks and run the pure checks in a disposable tree."""
import os
from pathlib import Path
import re
import subprocess
import tempfile
import textwrap

ROOT = Path(__file__).resolve().parents[1]

TABLES = """
lanes_data structure Member where
  name : String
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  table members key name

lanes_data structure Post where
  id : Int64
  posted_s : Int64
  author : String
  deriving DecidableEq, Repr, Hashable, ToJson, FromJson
  table posts key id
  index by_author on author
"""

SETTINGS = """import MyApp.Domain
namespace MyApp
open Lanes
structure Settings where
  origin : String
  keys : Auth.Keys
  secure : Bool
  sessions : Auth.Rows.Sessions.Config

"""


def check(directory):
    blocks = re.findall(r"```lean\n(.*?)\n *```", (ROOT / "docs/COOKBOOK.md").read_text(), re.S)
    schema, migrations, domain, hot, query, web, api, auth, loopback, simulation, proof, routes, memory = blocks
    (directory / "lean-toolchain").write_bytes((ROOT / "lean-toolchain").read_bytes())
    env = os.environ.copy()
    lean_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True)
    paths = [str(ROOT / p) for p in lean_path.strip().split(os.pathsep)]
    env["LEAN_PATH"] = os.pathsep.join([str(directory), *paths])

    def compile_block(module, source, reject=None):
        file = directory / (module.replace(".", "/") + ".lean")
        file.parent.mkdir(exist_ok=True)
        file.write_text(source + "\n")
        result = subprocess.run(["lean", "-DwarningAsError=true", "-o", str(file.with_suffix(".olean")),
                                 str(file)], env=env, cwd=directory, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if reject:
            if not result.returncode or reject not in result.stdout:
                raise RuntimeError(f"expected {reject} in negative control\n{result.stdout}")
        elif result.returncode:
            raise RuntimeError(f"{module} failed\n{result.stdout}")
        print(f"{module} {'rejected as expected' if reject else 'passed'}", flush=True)

    compile_block("MyApp.Schema", schema)
    compile_block("MyApp.Migrations", migrations)
    compile_block("MyApp.Domain", domain)
    compile_block("MyApp.Web", web)
    compile_block("Browser", loopback)
    for name, source in [("Faults", simulation), ("DomainProof", proof), ("WebProof", routes),
                         ("Memory", memory)]:
        compile_block(name, source)
    compile_block("BadCapture", web.replace("Http.Route Http.Slug", "Http.Route String"), "Slug")

    # The HTTP and fault checks use native hashing. Run them in a linked executable.
    (directory / "lakefile.toml").write_text(f"""name = "recipes"
enableArtifactCache = true
restoreAllArtifacts = true
[[require]]
name = "lanes"
path = "{ROOT}"
[[lean_lib]]
name = "MyApp"
[[lean_lib]]
name = "Browser"
[[lean_lib]]
name = "Faults"
[[lean_exe]]
name = "recipes"
root = "Main"
""")
    (directory / "Main.lean").write_text("""import Browser
import Faults
def main : IO Unit := do
  for (name, ok) in ← checkRouter do
    unless ok do throw (IO.userError name)
  unless checks do throw (IO.userError "search or simulation failed")
""")
    subprocess.run(["lake", "exe", "recipes"], cwd=directory, check=True)

    # Compile the extension against the additional tables it declares as prerequisites.
    row, add = textwrap.dedent(hot).split("def add")
    extended = schema.replace("lanes_data schema", TABLES + row + "\nlanes_data schema").replace(
        "  counts\n", "  counts\n  increments\n  members\n  posts\n  sessions : (Auth.Rows.Sessions.tableCodec {})\n")
    compile_block("MyApp.Schema", extended)
    compile_block("MyApp.Domain", domain)
    compile_block("MyApp.Web", web)
    compile_block("Hot", "import MyApp.Domain\nnamespace MyApp\nopen Lanes Lanes.Db\ndef add" + add)
    compile_block("MyApp.Queries", "import MyApp.Schema\nnamespace MyApp\nopen Lanes Lanes.Db\n" + query)
    compile_block("Api", "import MyApp.Web\nimport MyApp.Queries\nnamespace MyApp.Web\nopen Lanes\n" + api)
    compile_block("Auth", SETTINGS + auth)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
