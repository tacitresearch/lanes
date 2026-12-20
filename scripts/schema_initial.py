"""Round-trip an initial migration preview through Lean and both SQL renderers."""
from pathlib import Path
import subprocess
import sys
import tempfile

EXAMPLES = {"payments": "Shop", "rookery": "Rookery", "counter": "Counter"}


def check(app):
    name = EXAMPLES[app.name]
    module = f"{name}.Schema"
    schema = f"{name}.{name}Db.schema"
    ids = app.name != "counter"
    command = ["lake", "exe", "lanes", "schema", "initial", module, schema]
    if ids:
        command.append("--ids")
    text = subprocess.check_output(command, cwd=app, text=True)
    if not text.startswith("Lanes.Db.Migration.ofOps") or schema in text:
        raise ValueError(f"expected a literal migration for {name}")
    again = subprocess.check_output(command, cwd=app, text=True)
    if text != again:
        raise ValueError("the migration preview changed between identical runs")
    with tempfile.TemporaryDirectory() as tmp:
        file = Path(tmp) / "Check.lean"
        file.write_text(f"""import {module}
import Lanes.Testing.Migrations
open Lanes Lanes.Db
def frozen : Migration :=
  {text.strip()}
def expected := Migration.ofSchema "0001_initial" {schema} {('[.createSequence]' if ids else '[]')}
#guard Testing.migrationsDeclare [frozen] {schema}
#guard Migration.runSchema [frozen] == Migration.runSchema [expected]
#guard Migration.postgresFiles [frozen] == Migration.postgresFiles [expected]
#guard Migration.sqliteFiles [frozen] == Migration.sqliteFiles [expected]
#guard !Testing.migrationsDeclare [frozen] ({schema}.map fun t =>
  {{ t with columns := t.columns ++ [{{ name := "added", ty := .text }}] }})
""")
        subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", str(file)], cwd=app, check=True)


if __name__ == "__main__":
    for path in sys.argv[1:]:
        app = Path(path).resolve()
        if app.name in EXAMPLES:
            check(app)
