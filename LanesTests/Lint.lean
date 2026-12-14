/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import LanesCli.Lint
import LanesCli.New
import LanesTests.Live

/-! `lanes lint` and `lanes lint --fix` on a small project written to a temporary directory. -/

namespace LanesTests.Lint

open Lanes.Cli Lanes.Cli.Lint

def write (root : System.FilePath) (path text : String) : IO Unit := do
  if let some dir := (root / path).parent then IO.FS.createDirAll dir
  IO.FS.writeFile (root / path) text

def read (root : System.FilePath) (path : String) : IO String :=
  IO.FS.readFile (root / path)

def rules (report : Report) : List String :=
  report.findings.map (·.rule)

def project (root : System.FilePath) : IO Unit := do
  write root "Shell.lean" (String.join (List.replicate 60 "-- a line\n"))
  write root "TRUST.md" "| The shell | `Shell.lean`, 7 lines | |\n"
  write root "README.md" "Trusted code.\n"

def fixTests (root : System.FilePath) : IO (List (String × Bool)) := do
  project root
  let before ← lint root
  let fixed ← lint root { fix := true }
  let again ← lint root { fix := true }
  let trusted ← read root "TRUST.md"
  let readme ← read root "README.md"
  return [
    ("lint: a wrong count is reported", rules before == ["unproved-size"]),
    ("lint --fix: no findings after it", fixed.findings.isEmpty && fixed.fixed.length == 1),
    ("lint --fix: a second run changes nothing", again.fixed.isEmpty && again.findings.isEmpty),
    ("lint --fix: the count is the file's", trusted == "| The shell | `Shell.lean`, 60 lines | |\n"),
    ("lint --fix: the README holds no total", readme == "Trusted code.\n")]

def totalTests (root : System.FilePath) : IO (List (String × Bool)) := do
  project root
  write root "Lanes.lean" ""
  write root "LanesCli/Layers.lean" ""
  let lines := fun (n : Nat) => String.join (List.replicate n "-- a line\n")
  write root "Shell.lean" (lines 2600)
  discard <| lint root { fix := true }
  let says := fun (n : String) => s!"Trusted: about {n} lines as `lake exe lanes stats` prints it.\n"
  write root "README.md" (says "2,600")
  let stale ← lint root
  let fixed ← lint root { fix := true }
  let readme ← read root "README.md"
  let again ← lint root { fix := true }
  write root "Shell.lean" (lines 3400)
  discard <| lint root { fix := true }
  let near ← read root "README.md"
  write root "Shell.lean" (lines 3500)
  let grown ← lint root { fix := true }
  let readmeGrown ← read root "README.md"
  let wrapped := "Trusted: about 4,000 lines as `lake exe lanes stats`\nprints it.\n"
  write root "README.md" wrapped
  let broken ← lint root { fix := true }
  return [
    ("lint unproved-total: a README total that is not what `lanes stats` counts, to the nearest thousand, is reported",
      rules stale == ["unproved-total"]),
    ("lint unproved-total: --fix writes the rounded count, and a second run changes nothing",
      fixed.findings.isEmpty && readme == says "3,000" && again.fixed.isEmpty && again.findings.isEmpty),
    ("lint unproved-total: a change that keeps the nearest thousand leaves the total, and one past it moves it",
      near == says "3,000" && grown.findings.isEmpty && readmeGrown == says "4,000"),
    ("lint unproved-total: a total its sentence no longer gives on one line is a finding --fix cannot repair",
      rules broken == ["unproved-total"] && broken.fixed.isEmpty),
    ("lint unproved-total: the number before the sentence is replaced, and what it held is told",
      Generated.rewriteReadmeTotal (s!"a {says "7"}b {says ""}") 1587
        == (s!"a {says "1,587"}b {says "1,587"}", ["7", ""])),
    ("lint unproved-total: totals round to the nearest thousand, half up",
      [0, 499, 500, 10979, 11091, 11499, 11500].map Generated.roundedTotal
        == [0, 0, 1000, 11000, 11000, 11000, 12000])]

def citing : String :=
  "See `Lanes/A.lean`, `Lanes/{A,B}.lean` and `Lanes/`.\n"
    ++ "Gone: `Lanes/Gone.lean`, and `Lanes/{A,Lost}.lean`.\n"
    ++ "Not paths: `net/http`, `Lanes.A`, `docs/changes/<slug>.md`, `Lanes/*.lean`, `a / b`, "
    ++ "`https://example.com/x`, `/dev/urandom`, `.lake/packages`.\n"
    ++ "```bash\nlake env lean Lanes/InAFence.lean\n```\n"
    ++ "A span `across\nlines` keeps the rest paired: `Lanes/Missing/`.\n"

def linkTests (root : System.FilePath) : IO (List (String × Bool)) := do
  project root
  discard <| lint root { fix := true }
  write root "Lanes/A.lean" ""
  write root "Lanes/B.lean" ""
  write root "README.md" ("Trusted code.\n" ++ citing)
  write root "docs/GUIDE.md" "Cites `Lanes/Nowhere.lean`.\n"
  write root "docs/area/notes.md" "- `Lanes/Away.lean`.\n"
  write root "Lanes/C.lean" ("/-! Beside `Lanes/A.lean`. -/\n/-- Not `Lanes/Ghost.lean`. -/\n"
    ++ "def c := \"`Lanes/InAString.lean`\"\n-- `Lanes/Line.lean`\n")
  write root ".github/runners/README.md" "`Lanes/Gone.lean`\n"
  write root ".github/runners/notes.md" "`Lanes/Unread.lean`\n"
  write root "examples/app/lakefile.toml" ""
  write root "examples/app/App/Main.lean" "-- `App/Main.lean`, `App/Lost.lean`, `Lanes/A.lean`\n"
  write root "notes/README.md" "`lanes/A.lean`, `Lanes/a.lean`, `Lanes/A.lean`\n"
  write root "examples/app/README.md" "`App/Main.lean`, `examples/app/App/Main.lean`, `App/Gone.lean`\n"
  let report ← lint root { fix := true }
  let links := report.findings.filter (·.rule == "links")
  let found := links.map fun f => (f.file.toString, f.line, f.message)
  let lean := found.filter fun (file, _, _) => file.endsWith ".lean"
  let nested := found.filter fun (file, _, _) => file.startsWith ".github/runners/" || file.startsWith "examples/"
  return [
    ("lint links: a path in a Lean comment is checked, and one in a string literal is not",
      lean == [("Lanes/C.lean", 2, "`Lanes/Ghost.lean` does not exist"),
        ("Lanes/C.lean", 4, "`Lanes/Line.lean` does not exist"),
        ("examples/app/App/Main.lean", 1, "`App/Lost.lean` does not exist")]),
    ("lint links: every README is checked, and an example's may name its package's files",
      nested.filter (·.1.endsWith ".md")
        == [(".github/runners/README.md", 1, "`Lanes/Gone.lean` does not exist"),
          ("examples/app/README.md", 1, "`App/Gone.lean` does not exist")]),
    ("lint links: a missing path is reported, at its file and line, and one in braces by name",
      found.filter (fun (file, _, _) => file.endsWith ".md"
        && (!file.contains '/' || file.startsWith "docs/")) == [("README.md", 3, "`Lanes/Gone.lean` does not exist"),
        ("README.md", 3, "`Lanes/Lost.lean` does not exist"),
        ("README.md", 9, "`Lanes/Missing/` does not exist"),
        ("docs/GUIDE.md", 1, "`Lanes/Nowhere.lean` does not exist"),
        ("docs/area/notes.md", 1, "`Lanes/Away.lean` does not exist")]),
    ("lint links: a name in another case is not the entry's, in a first part or a last",
      found.filter (·.1 == "notes/README.md")
        == [("notes/README.md", 1, "`Lanes/a.lean` does not exist")]),
    ("codeSpans: double backquotes, and spans outside fences only",
      codeSpans "a ``x ` y`` b `z`\n```\n`no`\n```\n`w`" == [(1, "x ` y"), (1, "z"), (5, "w")]),
    ("expandBraces", expandBraces "a/{b,c}/{d,e}.lean"
      == ["a/b/d.lean", "a/b/e.lean", "a/c/d.lean", "a/c/e.lean"]
      && expandBraces "a/b.lean" == ["a/b.lean"])]

def manifest : String :=
  "# Oracles\n\n## References\n\n| Folder | Reference |\n| --- | --- |\n| `oracles/go` | Go |\n"
    ++ "| `oracles/gone` | none |\n\n## Protocol modules\n\n| Module | Oracle | Or why not |\n"
    ++ "| --- | --- | --- |\n| `Lanes/Lib/A.lean` | `oracles/go` | |\n"
    ++ "| `Lanes/Lib/B.lean` | | A reason |\n| `Lanes/Lib/C.lean` | | |\n"
    ++ "| `Lanes/Lib/Gone.lean` | `oracles/go/lost` | |\n\n## Outside models\n\n"
    ++ "| Model | Recorded run | Or why not |\n| --- | --- | --- |\n"

def oracleTests (root : System.FilePath) : IO (List (String × Bool)) := do
  project root
  discard <| lint root { fix := true }
  for path in ["Lanes/Lib/A.lean", "Lanes/Lib/B.lean", "Lanes/Lib/C.lean", "Lanes/Lib/ASound.lean",
      "Lanes/Lib/IO/D.lean", "Lanes/Web/E.lean", "Lanes/Outside/M.lean", "oracles/go/main.go",
      "oracles/py/main.py"] do
    write root path ""
  write root "oracles/README.md" manifest
  let report ← lint root { fix := true }
  let found := (report.findings.filter (·.rule == "oracles")).map fun f => (f.line, f.message)
  return [
    ("lint oracles: a module gone, a path gone, a row without a reason, a module or a folder without a row",
      found == [(8, "`oracles/gone` is not a folder"),
        (1, "`oracles/py` has no row under References: its reference, version and pin"),
        (16, "Lanes/Lib/C.lean names no oracle and gives no reason"),
        (17, "`Lanes/Lib/Gone.lean` does not exist"), (17, "`oracles/go/lost` does not exist"),
        (1, "`Lanes/Web/E.lean` has no row under Protocol modules: name its oracle, or why it has none"),
        (1, "`Lanes/Outside/M.lean` has no row under Outside models: name its oracle, or why it has none")])]

def layerTests (root : System.FilePath) : IO (List (String × Bool)) := do
  project root
  discard <| lint root { fix := true }
  write root "Lanes.lean" "import Lanes.Web.B\n"
  write root "LanesCli/Layers.lean" ""
  write root "Lanes/Db/A.lean"
    "module\n\npublic import Std\npublic import Lanes.Data.C\nimport all Lanes.Web.B\n"
  write root "Lanes/Web/B.lean" "module\n\n/- import Lanes.Web.D -/\npublic import Lanes.Db.A\n"
  write root "Lanes/Data/C.lean" "module\n"
  write root "Lanes/Stray.lean" "module\n"
  write root "Lanes/Services/S/A.lean" "module\n\npublic import Lanes.Web.B\n"
  write root "Lanes/Web/F.lean" "module\n\npublic import Lanes.Services.S.A\n"
  write root "Lanes/Services/Redis.lean" "module\n\npublic import Lanes.Services.Redis.Model\n"
  write root "Lanes/Services/Redis/Model.lean" "module\n"
  let report ← lint root
  let found := (report.findings.filter (·.rule == "layering")).map fun f => (f.file.toString, f.line)
  return [
    ("lint layering: an import of a package not required, of a service from the core, of a "
        ++ "verification model from a production service entrypoint, and a module in no package, "
        ++ "are found; imports down, of Std and in comments are not",
      found == [("Lanes/Db/A.lean", 5), ("Lanes/Stray.lean", 1), ("Lanes/Web/F.lean", 3),
        ("Lanes/Services/Redis.lean", 3)]),
    ("Layers: what each package requires, below too, and zero verification imports in production",
      Layers.Package.db.mayImport .lib && Layers.Package.web.mayImport .lib
        && Layers.Package.web.mayImport .db && Layers.Package.lanes.mayImport .web
        && !Layers.Package.lib.mayImport .db && !Layers.Package.db.mayImport .web
        && !Layers.Package.lanes.mayImport .model && !Layers.Package.lanes.mayImport .check
        && !Layers.Package.lanes.mayImport .proofs && !Layers.Package.lanes.mayImport .testing
        && !Layers.Package.model.mayImport .check && Layers.Package.check.mayImport .model
        && Layers.Package.services.mayImport .lanes
        && Layers.Package.all.all (fun p => p == .services || p == .testing || !p.mayImport .services)
        && Layers.Package.all.all fun p => p.mayImport p),
    ("Layers.home?: Directory == Library == Layer with role-based verification siblings",
      Layers.home? "Lanes/Lib/Environment.lean" == some .lib
        && Layers.home? "Lanes/Runtime/IO/Environment.lean" == some .runtime
        && Layers.home? "Lanes/Web/Http/Basic.lean" == some .web
        && Layers.home? "Lanes/Db/DbM.lean" == some .db
        && Layers.home? "Lanes/Db/DbMModel.lean" == some .model
        && Layers.home? "Lanes/Db/LeaseCheck.lean" == some .check
        && Layers.home? "Lanes/Web/Http/WireSound.lean" == some .proofs
        && Layers.home? "Lanes/Services/Postgres/Conn.lean" == some .services
        && Layers.home? "Lanes/Services/S3/Testing.lean" == some .testing
        && Layers.home? "LanesTests/Main.lean" == none),
    ("Layers.imported?: the module of an import line, with its modifiers",
      Layers.imported? "public meta import all Lanes.X" == some "Lanes.X"
        && Layers.imported? "import Lanes" == some "Lanes"
        && Layers.imported? "def x := 1" == none)]


def wordTests (root : System.FilePath) : IO (List (String × Bool)) := do
  write root "TRUST.md" "| Counted | `Counted.lean`, 2 lines | |\nSee also `Named.lean`.\n"
  write root "Counted.lean" "partial def f : Nat := f\nunsafe def g := 1\n"
  write root "Named.lean" "partial def f : Nat := f\n"
  write root "Words.lean" ("theorem a : True := by native_decide\ntheorem b : True := by bv_decide\n"
    ++ "theorem c : True := by decide +native\ndef d : Nat := unreachable!\n"
    ++ "theorem e : False := Lean.ofReduceBool _ _ rfl\ntheorem f : False := sorryAx _\n"
    ++ "def quote := '\\\"'\ntheorem g : False := sorry -- \"\n"
    ++ "def interp : String := s!\"{sorry}\"\ndef qual : Nat := Init.panic! \"x\"\n"
    ++ "theorem h : False := Lean.ofReduceNat _ _ rfl\n")
  let found := (← lint root).findings.map fun f => (f.file.toString, f.line, f.rule)
  return [
    ("lint unproved-listed: a trusted word is allowed where `TRUST.md` gives the file a line "
        ++ "count, and not where it only names the file",
      found.filter (·.1 != "Words.lean") == [("Named.lean", 1, "unproved-listed")]),
    ("lint unproved-listed: `native_decide`, `bv_decide`, `+native`, `unreachable!`, "
        ++ "`ofReduceBool`, `ofReduceNat` and qualified `Init.panic!` are trusted words",
      (found.filter (·.2.2 == "unproved-listed")).map (·.2.1) == [1, 1, 2, 3, 4, 5, 10, 11]),
    ("lint no-sorry: `sorryAx`, `sorry` after a quote literal, and `s!\"{sorry}\"` are found",
      (found.filter (·.2.2 == "no-sorry")).map (·.2.1) == [6, 8, 9])]

def seamTests (root : System.FilePath) : IO (List (String × Bool)) := do
  let arms := "def f : Nat → Nat → Nat\n  | 0, 0 => 0\n  | _, _ => 1\n"
    ++ "def g (x : Option Nat) := match x with | some _ => 1 | _ => 0\n"
    ++ "def h : IO Unit := do\n  try pure () catch _ => pure ()\n"
    ++ "def k := fun (_ : Nat) => 0 -- | _ => 0\n"
  write root "App/IO/Client.lean" arms
  write root "App/Pure.lean" (arms
    ++ "def classify : Nat → Nat\n  | 0 => 0\n  | _ => 1\n"
    ++ "def Reply.answer : Nat → Nat\n  | 0 => 0\n  | _ => 1\n"
    ++ "def interpret : Nat → Nat\n  | 0 => 0\n  | _ => 1\n"
    ++ "def again : IO Unit := do\n  try pure () catch _ => pure ()\n"
    ++ "def after : Nat → Nat\n  | 0 => 0\n  | _ => 1\n")
  write root "Tests/Pure.lean" "def answer : Nat → Nat\n  | 0 => 0\n  | _ => 1\n"
  write root "LanesTests/Pure.lean" "def answer : Nat → Nat\n  | 0 => 0\n  | _ => 1\n"
  let seams (options : Options := {}) : IO (List (String × Nat)) := do
    return ((← lint root options).findings.filter (·.rule == "seams")).map
      fun f => (f.file.toString, f.line)
  let found ← seams
  let afterFix ← seams { fix := true }
  let patterns := ["| _\n  =>", "| (_, _) =>", "| ⟨_, _⟩ =>", "| (_) =>", "| _n =>", "| n@_ =>",
    "| x =>", "| a, _ =>", "catch _e =>", "catch e =>", "catch _ : IO.Error =>", "catch _\n  =>"]
  let named := ["| none =>", "| .ok _ =>", "| some x =>", "| (a, b) =>", "| ⟨a, b⟩ =>", "| 0, _ =>",
    "| some \"http\" =>", "| some '\"' =>", "fun x =>", "fun _ =>", "a || b =>", "| [] =>", "| x :: _ =>"]
  return [
    ("lint seams: in a file of an `IO` directory, an arm of only `_` and a `catch _` are findings "
        ++ "(and `--fix` baselines nothing); outside `IO/` directories (including functions named "
        ++ "`classify`, `answer`, `interpret`, `again`), an arm that names a constructor, a `fun _`, "
        ++ "and a comment are not",
      found == [("App/IO/Client.lean", 3), ("App/IO/Client.lean", 4), ("App/IO/Client.lean", 6)]
        && afterFix == found
        && Seams.inIO "App/IO/Client.lean"
        && Seams.inIO "Lanes/Services/Postgres/IO/Conn.lean"
        && !Seams.inIO "App/Pure.lean"
        && !Seams.inIO "App/IO.lean"),
    ("lint seams: each pattern that takes every case is one, where its `|` or `catch` is",
      patterns.all fun pat => Seams.catchAlls s!"match x with\n  | .a => 1\n  {pat} 2" == [3]),
    ("lint seams: a pattern that names a constructor, or takes a pair apart by name, is none",
      named.all fun pat => Seams.catchAlls s!"match x with\n  {pat} 2" == []),
    ("lint seams: a `catch` of plain statements that ends in throwing again what it caught is "
        ++ "none; any other is",
      let handler (body : String) := Seams.catchAlls s!"def f : IO Unit := do\n  try g\n  catch e =>{body}\n  h\n"
      let on (ls : List String) := handler (String.join (ls.map ("\n    " ++ ·)))
      handler " throw e" == [] && on ["throw e"] == [] && on ["c a.b (x)", "throw e"] == []
        && on ["for x in ← made.get do Loop.close x", "throw e"] == []
        && on ["for x in (← made.get) do Loop.close x", "throw e"] == []
        && [" c e", " throw other", " c; throw e", " if b then c else throw e",
          " if b then pure (); throw e", " unless b do pure (); throw e",
          " for x in xs do c; throw e", " c\n    throw e"].all (handler · == [3])
        && [["if b then pure () else", "throw e"], ["match b with", "| true => pure ()", "| false =>", "throw e"],
          ["let some _ := x", "| pure ()", "throw e"], ["let e := other", "throw e"],
          ["let e ← other", "throw e"], ["e ← other", "throw e"], ["c", "if b then", "  throw e"],
          ["if b then return", "throw e"], ["unless b do", "  throw e"], ["unless b do", "throw e"],
          ["for x in xs do", "throw e"], ["for x in xs do c; d", "throw e"], ["c; d", "throw e"],
          ["c <|>", "throw e"], ["c <|", "throw e"], ["c $", "throw e"], ["discard fun _", "throw e"],
          ["set_option x true in", "throw e"], ["c", "  throw e"], ["throw e", "c"],
          ["c", "<|> d", "throw e"], ["throw (IO.userError \"other\")", "throw e"],
          ["throw other", "throw e"], ["throwThe IO.Error x", "throw e"],
          ["IO.Process.exit 1", "throw e"], ["e <- other", "throw e"]].all (on · == [3])),
    ("lint seams: a `catch` whose type follows its name with no space is read as one",
      let typed (head body : String) :=
        Seams.catchAlls s!"def f : IO Unit := do\n  try g\n  {head} =>\n    {body}\n"
      typed "catch e: IO.Error" "IO.println \"swallowed\"" == [3]
        && typed "catch e:IO.Error" "IO.println \"swallowed\"" == [3]
        && typed "catch e: IO.Error" "throw e" == [])]

def twinTests (root : System.FilePath) : IO (List (String × Bool)) := do
  write root "Lanes.lean" ""
  write root "LanesCli/Layers.lean" ""
  write root "Lanes/Data/A.lean" "namespace A\n/-- Legacy. -/\ndef step := 1\ndef stepTyped := 2\nend A\n"
  write root "examples/shop/B.lean" "namespace B\n/-- Legacy. -/\ndef run := 1\ndef runNew := 2\nend B\n"
  let twins (options : Options := {}) : IO (List (String × Nat)) := do
    return ((← lint root options).findings.filter (·.rule == "twins")).map
      fun f => (f.file.toString, f.line)
  let found ← twins
  let afterFix ← twins { fix := true }
  write root "Lanes/Data/A.lean" "namespace A\ndef step := 1\nend A\n"
  write root "examples/shop/B.lean" "namespace B\ndef run := 1\nend B\n"
  let clean ← twins
  return [
    ("lint twins: twin pairs under `Lanes/` and `examples/` and kept-code comments under `Lanes/` are unconditionally reported, `--fix` baselines nothing, and clean files pass",
      found == [("Lanes/Data/A.lean", 4), ("examples/shop/B.lean", 4), ("Lanes/Data/A.lean", 2)]
        && afterFix == found
        && clean.isEmpty)]

/-- The rows `superseded` finds in `code`, by name, with their lines. -/
def superseded (code : String) (proof : Bool := false) : List (Nat × String) :=
  (Superseded.findings (stripLeanComments code) proof).map fun (line, row) => (line, row.name)

/-- Each row of `Superseded.rows`: a hand-rolled form it finds, and a near miss it does not. -/
def supersededCases : List (String × String × String) := [
  ("mapError-nofun", "  let c ← liftQuery (readCount.mapError nofun)\n",
    "  let c ← readCount\n  let d ← (q.mapError ShopError.db)\n"),
  ("postgres-reset", "    let e ← Postgres.Database.once pg (Postgres.reset Db.schema names)\n",
    "  Postgres.Testing.withReset \"app\" Db.schema migrations fun pg => do\n"),
  ("sealed-cookie-read", "  (req.cookie? s.cookieName).bind (sessionBox.unbox? s.keys now_s)\n",
    "  let c := req.cookie? s.cookieName\n  let v := apiBox.unbox? s.keys now_s token\n"),
  ("fresh-bytes", "  | none => let made ← Hmac.Key.fresh; pure ⟨made.bytes, made.long⟩\n",
    "  let pepper ← pepper.getDM Secret.Bytes.fresh\n  let p := ⟨made.bytes, h⟩\n"),
  ("form-field", "  (Node.elementsAll f.children).find? (·.attr? \"name\" == some n)\n",
    "  (p.formFor? route ()).bind (·.field? \"name\")\n  e.attr? \"class\" == some \"x\"\n"),
  ("csrf-supplied", "  (req.header? (shelfAuth s).csrf.header.toLower).orElse fun _ => none\n",
    "  (shelfAuth s).csrf.supplied? req = some tok\n  (shelfAuth s).csrf.header\n"),
  ("count-all", "    m.countWhere (fun _ => true) = m.size := by\n",
    "    m.countWhere (fun r => r.live) = 0 := by\n"),
  ("cookie-header", "  [(\"cookie\", s!\"{name}={(box.box k 4 who).getD \"\"}\"), (\"origin\", o)]\n",
    "  [(\"cookie\", Http.cookieHeader [(name, v)]), (\"accept\", s!\"{t}\")]\n"),
  ("race-sleep", "  match ← Async.race (Async.sleep 5000) work with\n",
    "  match ← Lanes.Async.within 5000 work with\n  let r ← Async.race a b\n  Async.sleep 10\n"),
  ("wall-clock", "  let now := (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch\n",
    "  let now ← Lanes.Clock.wallMs\n  let stamp ← Std.Time.Timestamp.now\n"),
  ("job-key", "def keyPayload : Db.Jobs.Payload (Name × Db.Jobs.Run) :=\n",
    "  .send (j.run.key config.name) body\n  def p : Db.Jobs.Payload Name := x\n"),
  ("utf8-bound", "private theorem utf8ByteSize_le (l : List Char) : (String.ofList l).utf8ByteSize ≤ 4 * l.length := by\n",
    "    have := utf8ByteSize_ofList_le cs\n    have := Char.utf8Size_le_four c\n  s.utf8ByteSize ≤ 64\n"),
  ("split-path", "  (link.splitOn \"/\").filter (· != \"\")\n",
    "  Testing.segments link\n  match mime.splitOn \"/\" with\n  (date.splitOn \"/\").map String.toNat!\n")]

def supersededTests : List (String × Bool) :=
  [("lint superseded: each row has a case, and every case is a row",
      Superseded.rows.map (·.name) == supersededCases.map (·.1))]
  ++ supersededCases.map (fun (name, fires, nearMiss) =>
      (s!"lint superseded `{name}`: the hand-rolled form is found, and its near miss is not",
        superseded fires == [(1, name)] && superseded nearMiss == []))
  ++ [("lint superseded: a form in a comment or a string is not found, and one on a later line is at its line",
        superseded "-- liftQuery (readCount.mapError nofun)\n/- x.mapError nofun -/\ndef s := \"x.mapError nofun\"\n" == []
          && superseded "def a := 1\n\n  q.mapError nofun\n" == [(3, "mapError-nofun")]),
      ("lint superseded: a proof may state what a lifted read is, and may not hand-roll a CSRF token",
        superseded "  (q c).mapError nofun := rfl\n" (proof := true) == []
          && superseded "  x.csrf.header.toLower\n" (proof := true) == [(1, "csrf-supplied")]),
      ("lint superseded: a character literal opens no string, whatever quote it holds",
        superseded "def q := '\"'\ndef a := x.mapError nofun\n" == [(2, "mapError-nofun")]
          && superseded "def e := '\\''\ndef b := '\\\"'\ndef a := x.mapError nofun\n"
            == [(3, "mapError-nofun")]
          && superseded "theorem h' : x.mapError nofun = y := rfl\n" == [(1, "mapError-nofun")]),
      ("lint superseded: a form is on one line",
        superseded "  let c := req.cookie? n\n  box.unbox? k t\n" == []),
      ("lint superseded: a finding names the helper",
        (Superseded.rows.find? (·.name == "postgres-reset")).any fun r =>
          r.message.startsWith "hand-rolled `postgres-reset`: use `Postgres.Testing.withReset")]

def supersededLintTests (root : System.FilePath) : IO (List (String × Bool)) := do
  write root "Lanes.lean" ""
  write root "LanesCli/Layers.lean" ""
  let form := "def f := liftQuery (readCount.mapError nofun)\n"
  write root "Lanes/Db/Lift.lean" form
  write root "examples/shop/Shop/Domain.lean" form
  let inLanes := ((← lint root).findings.filter (·.rule == "superseded")).map (·.file.toString)
  let downstream := root / "app"
  write downstream "App/Domain.lean" form
  let inApp := ((← lint downstream).findings.filter (·.rule == "superseded")).map (·.file.toString)
  write downstream "Proofs/Domain.lean" "import Lanes.Proofs\nimport App.Domain\n"
  write downstream "Proofs/Axioms.lean" "import Proofs.Domain\n"
  write downstream "Proofs/Loose.lean" "import Lanes.Db\n-- import Lanes.Proofs\n"
  write downstream "App/Proofs/Notes.lean" "import App.Domain\n"
  let unlinted := ((← lint downstream).findings.filter (·.rule == "proof-unfolds-library")).map
    (·.file.toString)
  return [("lint superseded: in Lanes, examples are read and the library is not; a downstream project is read",
    inLanes == ["examples/shop/Shop/Domain.lean"] && inApp == ["App/Domain.lean"]),
    ("lint proof-unfolds-library: a proof module that does not import `Lanes.Proofs` itself is found, and a module not named `Proofs.…` is no proof",
      unlinted == ["Proofs/Axioms.lean", "Proofs/Loose.lean"])]

def gateTests : List (String × Bool) :=
  let gate (doc name : String) := gates s!"{doc}\n#guard_msgs in #print axioms {name}\n"
  let none_ := "/-- info: 'A.x' does not depend on any axioms -/"
  [ ("lint claims: a gate's answer is the docstring before it, about its name, a prime included",
      gate none_ "A.x" == [("A.x", some [])]
        && gate "/-- info: 'A.x'' depends on axioms: [propext,\n sorryAx] -/" "A.x'"
          == [("A.x'", some ["sorryAx"])]
        && gate none_ "A.y" == [("A.y", none)] && gate "" "A.x" == [("A.x", none)]),
    ("lint claims: a gate in another form is found, and one in a comment or a string is not",
      otherForms ("#guard_msgs (info) in #print axioms A.x\n#guard_msgs in\n#print axioms A.x\n"
          ++ "  #guard_msgs in #print axioms A.x\n#guard_msgs in #print axioms A.x\n"
          ++ "-- #print axioms A.x\ndef s := \"#print axioms A.x\"\n") == [1, 2, 3, 4]),
    ("lint claims: a comment is not the docstring a gate expects",
      let wrong := "/-- error: Unknown constant `A.x` -/"
      [s!"{wrong}\n-- 'A.x' does not depend on any axioms", s!"{wrong}\n-- {none_}",
        s!"{wrong}\n/- {none_} -/", s!"{wrong}\n/-\n{none_}\n-/", s!"{none_}\n{wrong}"].all fun doc =>
        gate doc "A.x" == [("A.x", none)]),
    ("lint claims: `improved` and `unproved` before a name are not `proved`",
      !provedWithoutColon "improved `X`" && !provedWithoutColon "unproved `X`"
        && provedWithoutColon "is proved `X`" && provedWithoutColon "Proved by `X`"
        && provedNames "improved: `X`" == [] && provedNames "unproved: `X`" == []
        && provedNames "not proved: `X`" == [] && provedNames "proved: `X`. tested: `Y`" == ["X"]) ]

def claimTests (root : System.FilePath) : IO (List (String × Bool)) := do
  write root "lakefile.toml" "[[lean_lib]]\nname = \"Tests\"\nglobs = [\"Tests.+\"]\n"
  write root "app/lakefile.toml" "[[lean_lib]]\nname = \"App\"\nroots = [\"Proofs.Axioms\"]\n"
  write root "loose/lakefile.toml" "[[lean_lib]]\nname = \"Loose\"\nroots = [\"Loose\"]\n"
  write root "loose/Loose/Axioms.lean" "/-- info: 'Loose.unbuilt' depends on axioms: [propext] -/\n#guard_msgs in #print axioms Loose.unbuilt\n"
  write root "Tests/Axioms/Bad.lean" ("/-- info: 'Lanes.Bad.sorried' depends on axioms: [propext,\n"
    ++ " sorryAx] -/\n#guard_msgs in #print axioms Lanes.Bad.sorried\n"
    ++ "/-- info: 'Lanes.Bad.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
    ++ "#guard_msgs in #print axioms Lanes.Bad.sound\n"
    ++ "#exit\n#guard_msgs in #print axioms Lanes.Bad.afterExit\n")
  write root "Tests/Axioms/Area.lean" ("/-- info: 'Lanes.Area.kept' depends on axioms: [propext] -/\n#guard_msgs in #print axioms Lanes.Area.kept\n"
    ++ "/-- info: 'Lanes.Area.Inner.held' does not depend on any axioms -/\n"
    ++ "#guard_msgs in #print axioms Lanes.Area.Inner.held\n"
    ++ "/-- error: Unknown constant `Lanes.Area.missing` -/\n"
    ++ "#guard_msgs in #print axioms Lanes.Area.missing\n"
    ++ "-- #guard_msgs in #print axioms Lanes.Area.noted\n"
    ++ "/- #guard_msgs in #print axioms Lanes.Area.blocked\n-/\n"
    ++ "#print axioms Lanes.Area.unguarded\n"
    ++ "/-- info: 'Tests.Fixtures.App.safe' depends on axioms: [propext] -/\n#guard_msgs in #print axioms Tests.Fixtures.App.safe\n")
  write root "app/Proofs/Axioms.lean" "/-- info: 'App.safe' depends on axioms: [propext] -/\n#guard_msgs in #print axioms App.safe\n"
  write root "TRUST.md" ("# Claims\n\n- It is kept. proved: `Lanes.Area.kept`, `Lanes.Area.Inner.held`. rests on: the shell\n"
    ++ "- The app is safe. proved: `App.safe`. tested: `Lost.name`\n"
    ++ "- It is lost. proved: `Lanes.Area.lost`, `Area.kept`\n- It is bare. proved: none\n- It is open. not proved\n"
    ++ "- A comment is no gate. proved: `Lanes.Area.noted`, `Lanes.Area.blocked`\n"
    ++ "- Nor is a line without `#guard_msgs`. proved: `Lanes.Area.unguarded`\n"
    ++ "- Twice. proved: `Lanes.Area.kept`. tested: `Lost.name`. proved: `Lanes.Area.second`\n"
    ++ "- Not built. proved: `Loose.unbuilt`\n- After `#exit`. proved: `Lanes.Bad.afterExit`\n"
    ++ "- No colon. proved `Lanes.Area.kept`\n- Sound. proved: `Lanes.Bad.sound`\n"
    ++ "- By. It is proved by `Lanes.Area.kept`\n- Capital. Proved `Lanes.Area.kept`\n"
    ++ "- Prose. What is proved holds, as `Lanes.Area.kept` says. proved: `Lanes.Area.kept`\n"
    ++ "- An error is no answer. proved: `Lanes.Area.missing`\n")
  let gateFindings := ((← lint root).findings.filter fun f =>
    f.rule == "claims" && f.file.toString != "TRUST.md").map fun f =>
      (f.file.toString, f.message)
  let claimsOf (root : System.FilePath) : IO (List (Nat × String)) := do
    return ((← lint root).findings.filter fun f =>
      f.rule == "claims" && f.file.toString == "TRUST.md").map fun f => (f.line, f.message)
  let claims ← claimsOf root
  IO.FS.removeFile (root / "app/Proofs/Axioms.lean")
  let ungated ← claimsOf root
  return [
    ("lint claims: a name after `proved:` is gated by its full name, in any gate; one in no gate, "
        ++ "one written short, and a line that names none, are reported",
      claims.filter (·.1 ≤ 6) == [(5, "`Lanes.Area.lost` is in no axiom gate"),
        (5, "`Area.kept` is in no axiom gate (`Lanes.Area.kept` is)"),
        (6, "`proved:` names no theorem")]),
    ("lint claims: `#print axioms` in a comment, or without `#guard_msgs`, gates nothing",
      claims.filter (fun c => c.1 == 8 || c.1 == 9) == [(8, "`Lanes.Area.noted` is in no axiom gate"),
        (8, "`Lanes.Area.blocked` is in no axiom gate"), (9, "`Lanes.Area.unguarded` is in no axiom gate")]),
    ("lint claims: the names after every `proved:` of a line are read",
      claims.filter (·.1 == 10) == [(10, "`Lanes.Area.second` is in no axiom gate")]),
    ("lint claims: a gate that expects another axiom than the standard three is a finding, and "
        ++ "so is a gate file its lakefile does not build",
      gateFindings == [("Tests/Axioms/Area.lean", "the gate of `Lanes.Area.missing` expects no "
          ++ "answer about its axioms, so it gates nothing"),
        ("Tests/Axioms/Area.lean", "a gate is the one line `#guard_msgs in #print axioms X`"),
        ("Tests/Axioms/Bad.lean", "the gate of `Lanes.Bad.sorried` expects sorryAx"),
        ("loose/Loose/Axioms.lean", "`Loose.Axioms` is neither a root nor under a glob of its "
          ++ "lakefile, so no build checks its gates")]),
    ("lint claims: a gate in a file no build checks, after `#exit`, or that expects an error, "
        ++ "gates nothing; `proved` or `proved by` before a name needs its colon, in either case",
      claims.filter (·.1 ≥ 11) == [(11, "`Loose.unbuilt` is in no axiom gate"),
        (12, "`Lanes.Bad.afterExit` is in no axiom gate"),
        (13, "write `proved:` before a theorem's name"),
        (15, "write `proved:` before a theorem's name"),
        (16, "write `proved:` before a theorem's name"),
        (18, "`Lanes.Area.missing` is in no axiom gate")]),
    ("lint claims: a name loses its gate though another gate has a name that ends with it",
      ungated.filter (·.1 == 4)
        == [(4, "`App.safe` is in no axiom gate (`Tests.Fixtures.App.safe` is)")])]

def blockLines (code : String) : List Nat :=
  discardedBlocks (stripCommentsAndStrings code)

@[inline] def dropping (x : IO Unit) : BaseIO Unit :=
  discard x.toBaseIO

def tookMs (x : BaseIO Unit) : BaseIO Nat := do
  let start ← IO.monoMsNow
  x
  return (← IO.monoMsNow) - start

def liftLines (code : String) : List Nat :=
  eagerLifts (stripCommentsAndStrings code)

def liftTests : List (String × Bool) := [
  ("eager-lift: a lift in the right operand of `&&`/`||` is found, on its line or the next",
    liftLines "  if ready && !(← sent.get) then\n    send\n" == [1]
      && liftLines "  let ok := a == 0 || (← probe x).isEmpty\n" == [1]
      && liftLines "  let ok := a == 0\n    || (← probe x)\n" == [2]
      && liftLines "  match res, late || (← timedOut.get) with\n  | _, _ => pure ()\n" == [1]
      && liftLines "  return [(\"x\", a && f (b, (← c)))]\n" == [1]),
  ("eager-lift: a lift in the left operand, or in an operand a comma closed, is not",
    liftLines "  if (← sent.get) && ready then\n    send\n" == []
      && liftLines "  if (← a) == 0 || b then pure ()\n" == []
      && liftLines "  let r := { ok := a && b, n := (← count) }\n" == []),
  ("eager-lift: a lift in a branch of a term-level `if` or `match` is found",
    liftLines "  let v := if c then (← a) else b\n" == [1]
      && liftLines "  return if c then 0 else (← a)\n" == [1]
      && liftLines "  let v := if c then\n      1\n    else (← a)\n" == [3]
      && liftLines "  pure <| match x with\n    | .a => 0\n    | .b => (← y)\n" == [3]),
  ("eager-lift: a lift in a branch of a statement-level `if` or `match` is not",
    liftLines "  if c then foo (← a) else bar\n" == []
      && liftLines "  if c then\n    foo\n  else\n    bar (← a)\n" == []
      && liftLines "  let x ← if c then pure 1 else pure (← a)\n" == []
      && liftLines "  match x with\n  | .a => pure ()\n  | .b => foo (← y)\n" == []
      && liftLines "  if ← done then return\n  if ← closed then return\n  tell (event (← receive))\n"
        == []),
  ("eager-lift: a lift in a nested `do`, in a branch or an operand, is a statement of that `do`, and is not found",
    liftLines "  let v ← f (if c then do pure (← a) else pure 0)\n" == []
      && liftLines "  let v := ok && (do pure (← a))\n" == []
      && liftLines "  | [l, r] => if l ≠ [] then do expand (← l.mapM g) else none\n" == []),
  ("eager-lift: an `if` or `match` under `catch … =>` is a statement, and a branch on the left of a comma \
    or `:=` is a sibling's",
    liftLines "  try\n    foo\n  catch e =>\n    if c then bar (← a) else baz\n" == []
      && liftLines "  try foo catch e =>\n    match e with\n    | .x => bar (← a)\n" == []
      && liftLines "  return (if c then a else b, (← z))\n" == []
      && liftLines "  let r := { a := if c then 1 else 2, b := (← z) }\n" == []),
  ("eager-lift: the bitwise `&&&` and `|||` evaluate both operands; the lazy `<|>` does not, and a \
    `return` takes a term-level `if` on the next line",
    liftLines "  let m := x &&& (← y)\n  let n := x ||| (← y)\n" == []
      && liftLines "  let v := a <|> (← b)\n" == [1]
      && liftLines "  return\n    if c then 0 else (← a)\n" == [2]
      && liftLines "def f : IO Nat :=\n  match o with\n  | some n => return n\n  | none => return (← eff)\n"
        == []),
  ("eager-lift: an `if` lifted by `(← if …)` is a term, and one after `;` a statement",
    liftLines "  foo (← if c then pure 1 else (← b))\n" == [1]
      && liftLines "  x := 1; if c then foo (← a) else bar\n" == []
      && liftLines "  foo (← match x with | a => pure 1 | b => (← c))\n" == [1]
      && liftLines "  let x ← if c then pure 1 else (← b)\n" == []),
  ("eager-lift: `(←` in a string or a comment is not code",
    liftLines "  let s := a && \"(← b)\" == t -- c && (← d)\n" == []
      && liftLines "  /- a && (← b) -/ pure ()\n" == [])]

/-- The shape `block-discarded` flags, and what it does once compiled: `dropping` hides it from
the text check. -/
def blockTests : IO (List (String × Bool)) := do
  let nap : Std.Async.Async Unit := Std.Async.sleep 200
  let dropped ← tookMs (dropping nap.block)
  let waited ← tookMs do
    match ← nap.asTask.toBaseIO with
    | .ok task => discard <| IO.wait task
    | .error _ => pure ()
  return [
    ("block-discarded: a `.block` made a `toBaseIO` is found",
      blockLines "  discard <| (sleep 9).block.toBaseIO\n" == [1]
        && blockLines "  x\n  match ← (y).block\n    |>.toBaseIO with\n" == [2]
        && blockLines "  discard <| (x.block (prio := .dedicated)).toBaseIO\n" == [1]
        && blockLines "  discard x.block.toIO'\n" == [1]),
    ("block-discarded: a `.block` in a `try` whose handler gives `()` is found",
      blockLines "  try (sleep 9).block\n  catch _ => pure ()\n" == [1]
        && blockLines "  try (sleep 9).block\n  catch _ =>\n    pure ()\n" == [1]
        && blockLines "  try x.block catch e => return ()\n" == [1]),
    ("block-discarded: a `.block` whose value or error is used is not",
      blockLines "  let v ← x.block\n  try y.block catch e => log e\n  try discard z.block finally w\n"
        == []
        && blockLines "  let n := c.block.toList\n  discard x.blocks.toBaseIO\n" == []
        && blockLines "  -- x.block.toBaseIO\n" == []
        && blockLines "  discard <| (Lanes.block (x)).toBaseIO\n" == []),
    (s!"block-discarded: the compiler drops the wait of the flagged shape, {dropped} ms of 200 "
        ++ "(a failure here means Lean keeps this one: measure the other shapes before the check goes)", dropped < 100),
    (s!"block-discarded: `IO.wait` on the task waits, {waited} ms of 200", waited ≥ 190)]

def hardeningTests (root : System.FilePath) : IO (List (String × Bool)) := do
  let hsum := String.ofList (List.replicate 64 'a')
  write root "native/ok.h" "int ok(void);\n"
  write root "native/vendor.h" "int vendor(void);\n"
  write root "native/unlisted.h" "int hidden(void);\n"
  write root "App/Raw.lean"
    ("def raw1 := r#\"sorry \\\"#\ntheorem realBad : False := sorry\n"
      ++ "def raw2 := r##\" \"sorry\"# \"##\n"
      ++ "def raw3 := r#\"a\"# ++ \"b\"\n")
  write root "App/Imports.lean"
    ("import all Mathlib.Data.List\npublic import Mathlib.Tactic\n"
      ++ "public meta import all Cslib.Basic\n")
  write root "TRUST.md"
    ("- Good. rests on: \"Kept\". rests on: \"Assumed\"\n"
      ++ "- Code quotes ok. rests on: `text COLLATE \"C\"` orders bytes\n"
      ++ "- Stale one. rests on: \"Missing Heading\"\n"
      ++ "- Stale two. rests on: \"Gone\"\n"
      ++ "### Kept\n\n`native/ok.h`, 1 lines\n"
      ++ s!"`native/vendor.h`, third-party: V 1.0, SHA-256 `{hsum}`\n\n"
      ++ "## Assumptions\n\n- **Assumed.** Holds.\n")
  write root "App/Domain.lean"
    "import Lanes\nimport App.Web\nimport Lanes.Services.Postgres\n"
  write root "App/Web.lean"
    "import App.Domain\nimport Tests.Fakes.Stripe\nimport Lanes.Testing\n"
  write root "Tests/Web.lean"
    "import App.Web\nimport Lanes.Testing\n"
  let found := (← lint root).findings.map fun f => (f.file.toString, f.line, f.rule, f.message)
  let rawFindings := found.filter (·.1 == "App/Raw.lean")
  let impFindings := found.filter (·.1 == "App/Imports.lean")
  let domFindings := found.filter (·.1 == "App/Domain.lean")
  let webFindings := found.filter (·.1 == "App/Web.lean")
  let tstFindings := found.filter (·.1 == "Tests/Web.lean")
  let hdrFindings := found.filter (·.1.endsWith ".h")
  let claimFindings := found.filter (·.1 == "TRUST.md")
  return [
    ("lint raw-strings: `r#\"...\"#` ignores backslashes and keeps code after it visible",
      rawFindings.map (fun x => (x.2.1, x.2.2.1)) == [(2, "no-sorry")]),
    ("lint layering: `import all Mathlib.*`, `public import Mathlib.*`, and `public meta import all Cslib.*` are caught",
      impFindings.map (fun x => (x.2.1, x.2.2.1)) == [(1, "layering"), (2, "layering"), (3, "layering")]),
    ("lint app layering: Domain cannot import Web or DB drivers; production code cannot import Tests or Lanes.Testing; Tests can",
      domFindings.map (fun x => (x.2.1, x.2.2.1)) == [(2, "layering"), (3, "layering")]
        && webFindings.map (fun x => (x.2.1, x.2.2.1)) == [(2, "layering"), (3, "layering")]
        && tstFindings.isEmpty),
    ("lint unproved-listed: unlisted `.h` is reported; counted and third-party `.h` pass",
      hdrFindings.map (fun x => (x.1, x.2.2.1)) == [("native/unlisted.h", "unproved-listed")]),
    ("lint claims: quoted `TRUST.md` refs after `rests on:` must exist; code-span quotes are ignored",
      claimFindings.map (fun x => (x.2.1, x.2.2.2)) == [
        (3, "`\"Missing Heading\"` is not a heading or assumption in `TRUST.md`"),
        (4, "`\"Gone\"` is not a heading or assumption in `TRUST.md`")])]

def parserBlindSpotTests (root : System.FilePath) : IO (List (String × Bool)) := do
  write root "Shell.lean" "-- ok\n"
  write root "App/Interp.lean"
    ("def a := m!\"{sorry}\"\n"
      ++ "def b := f!\"{sorry}\"\n"
      ++ "def c := m!\"sorry\" ++ f!\"panic\"\n"
      ++ "def d : Nat := panic \"boom\"\n"
      ++ "def e : Nat := panicWithPos \"f\" 1 1 \"boom\"\n"
      ++ "def f : Nat := dbgTrace \"hi\" fun _ => 0\n"
      ++ "set_option debug.skipKernelTC true\n"
      ++ "def g := m!\"{panic \\\"boom\\\"}\"\n"
      ++ "def h : Nat := panic! \"bang\"\n")
  write root "App/SeamEdges.lean"
    ("@[inline, expose] def classify : Nat → Nat\n  | 0 => 0\n  | (x) => x\n"
      ++ "local def answer : Nat → Nat\n  | 0 => 0\n  | (_) => 1\n"
      ++ "scoped def interpret : Nat → Nat\n  | 0 => 0\n  | ((x)) => x\n"
      ++ "meta def again : IO Unit := do\n  try pure ()\n  catch (e) => pure ()\n"
      ++ "mutual\n"
      ++ "  def helper : Nat → Nat\n    | _ => 0\n"
      ++ "  def classify : Nat → Nat\n    | 0 => 0\n    | _ => 1\n"
      ++ "  def trailing : Nat → Nat\n    | _ => 2\n"
      ++ "end\n"
      ++ "def safeCatch : IO Unit := do\n  try pure ()\n  catch (e) => throw e\n")
  write root "App/IO/Paren.lean"
    ("def f : IO Unit := do\n  try pure ()\n  catch (e) => pure ()\n"
      ++ "def g : IO Unit := do\n  try pure ()\n  catch (e) => throw e\n"
      ++ "def h : IO Unit := do\n  try pure ()\n  catch (e : IO.Error) => pure ()\n"
      ++ "def m (x : Nat) := match x with\n  | 0 => 0\n  | (y) => y\n"
      ++ "def ok (p : Nat × Nat) := match p with\n  | (a, b) => a + b\n"
      ++ "def interp (x : Nat) := f!\"{match x with | 0 => 0 | _ => 1}\"\n")
  write root "commented/lakefile.lean"
    ("-- lean_lib Commented where\n--   globs := #[.submodules `Commented]\n"
      ++ "/- lean_lib Hidden where\n   roots := #[`Commented.Axioms]\n-/\n"
      ++ "lean_lib Real where\n  roots := #[`Other]\n")
  write root "commented/Commented/Axioms.lean"
    "/-- info: 'Commented.th' depends on axioms: [propext] -/\n#guard_msgs in #print axioms Commented.th\n"
  write root "LanesTests/Axioms/Multi.lean"
    ("/-- info: 'Lanes.M.a' depends on axioms: [propext] -/\n#guard_msgs in #print axioms Lanes.M.a\n"
      ++ "/-- info: 'Lanes.M.b' depends on axioms: [propext] -/\n#guard_msgs in #print axioms Lanes.M.b\n")
  write root "lakefile.lean"
    "lean_lib LanesTests where\n  globs := #[.submodules `LanesTests]\n"
  write root "TRUST.md"
    ("- Multi ok. proved: `Lanes.M.a`,\n  `Lanes.M.b`.\n  tested: `LanesTests/Fake.lean`\n"
      ++ "- Multi missing. proved: `Lanes.M.a`,\n  `Lanes.M.missing`.\n  tested: `LanesTests/Fake.lean`\n"
      ++ "- Multi next line. proved:\n  `Lanes.M.a`, `Lanes.M.missing2`\n"
      ++ "- Next bullet `NotAClaim`.\n"
      ++ "- Commented lakefile. proved: `Commented.th`\n"
      ++ "\n| Shell | `Shell.lean`, 1 lines |\n")
  let found := (← lint root).findings.map fun f => (f.file.toString, f.line, f.rule, f.message)
  let interpFindings := found.filter (·.1 == "App/Interp.lean")
  let seamEdgeLines := (found.filter fun f => f.1 == "App/SeamEdges.lean" && f.2.2.1 == "seams").map (·.2.1)
  let ioParenLines := (found.filter fun f => f.1 == "App/IO/Paren.lean" && f.2.2.1 == "seams").map (·.2.1)
  let claimFindings := found.filter fun f => f.1 == "TRUST.md" && f.2.2.1 == "claims"
  let lakefileCommented := found.filter fun f => f.1 == "commented/Commented/Axioms.lean" && f.2.2.1 == "claims"
  return [
    ("lint splitComments: `m!\"{sorry}\"` and `f!\"{sorry}\"` are caught, literal text inside them is not",
      (interpFindings.filter (·.2.2.1 == "no-sorry")).map (·.2.1) == [1, 2]),
    ("lint unproved-listed: `panic`, `panicWithPos`, `dbgTrace`, `debug.skipKernelTC`, and `m!\"{panic ...}\"` are flagged without double-flagging `panic!`",
      (interpFindings.filter (·.2.2.1 == "unproved-listed")).map (·.2.1) == [4, 5, 6, 7, 8, 9]),
    ("lint builds: commented-out roots and globs in `lakefile.lean` do not count as built",
      !builds "-- globs := #[.submodules `Foo]\n" "Foo.Axioms"
        && !builds "/- roots := #[`Foo.Axioms] -/\n" "Foo.Axioms"
        && builds "lean_lib Foo where\n  globs := #[.submodules `Foo] -- comment\n" "Foo.Axioms"
        && lakefileCommented.length == 1),
    ("lint provedNames: multi-line `proved:` lists continue across lines until sentence end, next tag, blank line, or bullet",
      provedNames "proved: `A`,\n  `B`,\n  `C`.\n  tested: `D`" == ["A", "B", "C"]
        && provedNames "proved:\n  `A`, `B`\n  rests on: `C`" == ["A", "B"]
        && provedNames "proved: `A`,\n  `B`\n- Next `C`" == ["A", "B"]
        && provedNames "proved: `A`,\n  `B`\n\nParagraph `C`" == ["A", "B"]),
    ("lint claims: multi-line `proved:` checks theorems on continuation lines and rejects gates from commented lakefiles",
      claimFindings.map (fun f => (f.2.1, f.2.2.2)) == [
        (5, "`Lanes.M.missing` is in no axiom gate"),
        (8, "`Lanes.M.missing2` is in no axiom gate"),
        (10, "`Commented.th` is in no axiom gate")]),
    ("lint seams: parenthesized and interpolated catch-alls in `IO/` are caught while non-`IO/` functions (`classify`, `answer`, `interpret`, `again`) are ignored",
      seamEdgeLines == []
        && ioParenLines == [3, 9, 12, 15]
        && Seams.stripAttrsAndMods "@[inline, expose] local scoped meta def classify : Nat"
          == ["def", "classify", ":", "Nat"])]

/-- An application whose lakefile puts its modules under `srcDir`: its slots, and the files in no
slot they import, are read there. -/
def srcDirTests (root : System.FilePath) : IO (List (String × Bool)) := do
  write root "TRUST.md" "| Shell | `Shell.lean`, 1 lines |\n"
  write root "Shell.lean" "-- ok\n"
  write root "app/lakefile.toml" "name = \"app\"\nsrcDir = \"./src/\" # the modules\n"
  write root "app/src/App/Domain.lean" "import App.Schema\nimport App.Util\n"
  write root "app/src/App/Util.lean" "import App.Web\n"
  write root "app/src/App/Web.lean" "import App.Domain\n"
  write root "app/src/App/Schema.lean" "import App.Web\n"
  let found := (← lint root).findings.filter (·.rule == "layering") |>.map fun f =>
    (f.file.toString, f.line, f.message)
  return [("lint app slots: a package's `srcDir` is where its modules, and their slots, are",
    found.map (fun f => (f.1, f.2.1)) == [("app/src/App/Domain.lean", 2), ("app/src/App/Schema.lean", 1)]
      && found.any fun f => f.2.2 ==
        "through `App.Util`, in no slot: a `Domain` module may not import `Web` (docs/APP_LAYOUT.md)")]

def dagAndEdgeTests (root : System.FilePath) : IO (List (String × Bool)) := do
  write root "Shell.lean" "-- ok\n"
  write root "README.md" "Run `lake exe lanes stats` to check trusted lines.\n"
  write root "App/IO/Client.lean" "def f : Nat → Nat\n  | 0 => 0\n  | (x : Nat) => x\n"
  write root "App/RawZero.lean" "def s := r\"\\\"\ntheorem bad : False := sorry\n"
  write root "App/SoundImp.lean" "import Lanes.Db.Sound\nimport Lanes.Proof.List\n"
  write root "App/Schema.lean" "import App.Domain\nimport Lanes.Services.Sqlite\n"
  write root "App/Domain.lean" "import App.Schema\nimport App.Jobs\n"
  write root "App/Jobs.lean" "import App.Domain\nimport App.Web\n"
  write root "App/Web.lean" "import App.Jobs\nimport App.Serve\nimport Lanes.Services.Postgres\n"
  write root "App/Serve.lean" "import App.Web\nimport Main\nimport Lanes.Services.Postgres\n"
  write root "App/Tabs.lean" "import\tMathlib.Tactic\n"
  write root "App/Migrations.lean" "import App.Schema\nimport App.Domain\nimport App.Web\n"
  write root "App/Model.lean" "import App.Web\nimport Lanes.Check\n"
  write root "App/Domain/Uses.lean" "import App.Schema\nimport App.Model\n"
  write root "Tests/Main.lean" "import App.Model\nimport Proofs.Domain\nimport Lanes.Proofs\n"
  write root "Proofs/Checked.lean" "import Lanes.Proofs\nimport Tests.Main\nimport App.Model\n"
  write root "cli/Main.lean" "import App.Model\nimport App.Web\n"
  write root "App/Domain/Model.lean" "import App.Schema\n"
  write root "App/Web/Pages.lean" "import App.Domain.Model\n"
  write root "Test/Sound.lean" "import Lanes.Db.Sound\n"
  write root "App/Web/Model/Form.lean" "import App.Domain\n"
  write root "App/Web/Uses.lean" "import App.Web.Model.Form\nimport Other.Model.X\n"
  write root "App/Services/Domain.lean" "import App.Schema\n"
  write root "App/Schema/Uses.lean" "import App.Services.Domain\nimport Web\n"
  write root "Web.lean" "import App.Domain\n"
  write root "App/Util.lean" "import App.Schema\nimport App.Util.Deep\n"
  write root "App/Util/Deep.lean" "import App.Util\nimport App.Web\n"
  write root "App/Domain/Helped.lean" "import App.Schema\nimport App.Util\n"
  write root "App/Web/Helped.lean" "import App.Util\n"
  write root "App/Domain/Plain.lean" "import App.Plain\n"
  write root "App/Plain.lean" "import App.Schema\n"
  write root "Examples/Uses.lean" "import Proofs.Domain\n"
  write root "toml/lakefile.toml" "# [[lean_lib]]\n# globs = [\"Toml.+\"]\n[[lean_lib]]\nname = \"Other\"\n"
  write root "toml/Toml/Axioms.lean" "/-- info: 'Toml.th' depends on axioms: [propext] -/\n#guard_msgs in #print axioms Toml.th\n"
  write root "TRUST.md" "- Toml commented. proved: `Toml.th`\n| Shell | `Shell.lean`, 1 lines |\n"
  let rep ← lint (root.toString ++ "/")
  let found := rep.findings.map fun f => (f.file.toString, f.line, f.rule, f.message)
  let byFile (p : String) := (found.filter (·.1 == p)).map fun x => (x.2.1, x.2.2.1)
  let seamMsgs := (found.filter fun f => f.1 == "App/IO/Client.lean" && f.2.2.1 == "seams").map (·.2.2.2)
  return [
    ("lint relativeTo: handles trailing slashes cleanly",
      relativeTo "examples/counter/" "examples/counter/Counter/Domain.lean" == "Counter/Domain.lean"
        && relativeTo "./" "./Main.lean" == "Main.lean"
        && relativeTo "./" ".//.github/runners/README.md" == ".github/runners/README.md"
        && relativeTo "/" "/a/b.lean" == "a/b.lean"),
    ("lint downstream: README mentioning `lake exe lanes stats` has no unproved-total finding, and seams report clean finding messages",
      (found.filter (·.2.2.1 == "unproved-total")).isEmpty
        && seamMsgs == ["a seam names every case, and this takes the rest"]),
    ("lint raw-strings: 0-hash raw string r\"\\\" does not hide subsequent sorry",
      byFile "App/RawZero.lean" == [(2, "no-sorry")]),
    ("lint downstream proof imports: *Sound and Lanes.Proof.* are rejected outside proof files",
      byFile "App/SoundImp.lean" == [(1, "layering"), (2, "layering")]),
    ("lint seams: typed catch-all arms are caught while list cons and typed constructors are not",
      ["| (x : Nat) =>", "| (_ : Nat) =>", "| x : Nat =>", "| (a : Nat), (b : Nat) =>"].all
          (fun p => Seams.catchAlls s!"match x with\n  | 0 => 0\n  {p} 1" == [3])
        && ["| x :: _ =>", "| (none : Option Nat) =>", "| some (x : Nat) =>"].all
          (fun p => Seams.catchAlls s!"match x with\n  {p} 1" == [])),
    ("lint tabs: tab-separated imports are caught in both Lint and Layers",
      byFile "App/Tabs.lean" == [(1, "layering")]
        && Layers.imported? "public\timport\tLanes.Web.B" == some "Lanes.Web.B"),
    ("lint builds: TOML # comments are stripped in lakefile.toml",
      !builds "# globs = [\"Toml.+\"]\n" "Toml.Axioms" true
        && builds "globs = [\"Toml.+\"] # ok\n" "Toml.Axioms" true
        && byFile "toml/Toml/Axioms.lean" == [(1, "claims")]),
    ("lint app DAG: enforces Schema -> Domain -> Jobs/Web -> Serve -> Main and keeps Serve store-generic",
      byFile "App/Schema.lean" == [(1, "layering"), (2, "layering")]
        && byFile "App/Domain.lean" == [(2, "layering")]
        && byFile "App/Jobs.lean" == [(2, "layering")]
        && byFile "App/Web.lean" == [(2, "layering"), (3, "layering")]
        && byFile "App/Serve.lean" == [(2, "layering"), (3, "layering")]),
    ("lint app slots: Migrations imports no Domain or Web, only Model, proofs and tests import Model, and a test imports no proof",
      byFile "App/Migrations.lean" == [(2, "layering"), (3, "layering")]
        && byFile "App/Model.lean" == [] && byFile "App/Domain/Uses.lean" == [(2, "layering")]
        && byFile "Tests/Main.lean" == [(2, "layering"), (3, "layering")]
        && byFile "Proofs/Checked.lean" == []
        && byFile "cli/Main.lean" == [(1, "layering")]
        && byFile "App/Web/Pages.lean" == [] && importedAppLayer? "App.Domain.Model" == some .domain
        && byFile "Test/Sound.lean" == [(1, "layering")]
        && byFile "App/Web/Model/Form.lean" == [] && byFile "App/Web/Uses.lean" == []
        && appLayerOf "App/Web/Model/Form.lean" == some .web
        && byFile "App/Schema/Uses.lean" == [(2, "layering")]
        && importedAppLayer? "App.Services.Domain" == some .services
        && importedAppLayer? "Web" == none && appLayerOf "Web.lean" == none
        && appLayerOf "LanesCli/Web.lean" == none && byFile "Web.lean" == []
        && !isAppTestFile "Examples/Uses.lean" && isAppTestFile "app/Test/Main.lean"
        && AppLayer.migrations.mayImport .schema && !AppLayer.migrations.mayImport .config
        && appLayerOf "Shop/Model/Stripe.lean" == some .model
        && appLayerOf "Shop/Migrations.lean" == some .migrations
        && isAppTestFile "examples/chat/Tests/Service.lean" && !isAppTestFile "LanesTests/Lint.lean"),
    ("lint app slots: a file in no slot is part of each slot that imports it, so `Domain` reaches no `Web` through one, by any path or cycle",
      byFile "App/Domain/Helped.lean" == [(2, "layering")]
        && found.any (fun f => f.1 == "App/Domain/Helped.lean" && f.2.2.2 ==
          "through `App.Util → App.Util.Deep`, in no slot: a `Domain` module may not import `Web` (docs/APP_LAYOUT.md)")
        && found.any (fun f => f.1 == "App/Schema/Uses.lean" && f.2.2.2 ==
          "through `Web`, in no slot: a `Schema` module may not import `Domain` (docs/APP_LAYOUT.md)")
        && byFile "App/Web/Helped.lean" == [] && byFile "App/Domain/Plain.lean" == []
        && byFile "App/Util.lean" == [] && byFile "App/Util/Deep.lean" == []) ]

def standaloneAndTemplateTests (root : System.FilePath) : IO (List (String × Bool)) := do
  write root "TRUST.md" "| Shell | `Shell.lean`, 1 lines |\n"
  write root "Shell.lean" "-- ok\n"
  write root "README.md" "Standalone app.\n"
  write root "lakefile.toml" "[[lean_lib]]\nname = \"Proofs\"\nroots = [\"Proofs.Axioms\"]\n"
  write root "Proofs/Axioms.lean"
    ("import Lanes.Proofs\n/-- info: 'App.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
      ++ "#guard_msgs in #print axioms App.sound\n")
  write root "LanesCli/templates/Bad.lean" "theorem ignoredTemplate : False := sorry\n"
  let clean ← lint root
  write root "App/Web/templates/View.lean" "theorem userTemplateBad : False := sorry\n"
  write root "unbuilt/lakefile.toml" "[[lean_lib]]\nname = \"Unbuilt\"\nroots = [\"Unbuilt\"]\n"
  write root "unbuilt/Proofs/Axioms.lean"
    "/-- info: 'Unbuilt.ok' depends on axioms: [propext] -/\n#guard_msgs in #print axioms Unbuilt.ok\n"
  write root "Proofs/Axioms.lean"
    ("/-- info: 'App.sorried' depends on axioms: [propext, sorryAx] -/\n"
      ++ "#guard_msgs in #print axioms App.sorried\n"
      ++ "/-- error: Unknown constant `App.missing` -/\n"
      ++ "#guard_msgs in #print axioms App.missing\n"
      ++ "#print axioms App.unguarded\n")
  let broken ← lint root
  let found := broken.findings.map fun f => (f.file.toString, f.line, f.rule, f.message)
  return [
    ("lint claims without TRUST.md: a valid built `Proofs/Axioms.lean` passes and `LanesCli/templates/` is skipped",
      clean.findings.isEmpty),
    ("lint claims without TRUST.md: catches `sorryAx` gates, missing answers, bare `#print axioms`, and unbuilt gate files",
      (found.filter (·.2.2.1 == "claims")) == [
        ("Proofs/Axioms.lean", 1, "claims", "the gate of `App.sorried` expects sorryAx"),
        ("Proofs/Axioms.lean", 1, "claims",
          "the gate of `App.missing` expects no answer about its axioms, so it gates nothing"),
        ("Proofs/Axioms.lean", 5, "claims",
          "a gate is the one line `#guard_msgs in #print axioms X`"),
        ("unbuilt/Proofs/Axioms.lean", 1, "claims",
          "`Proofs.Axioms` is neither a root nor under a glob of its lakefile, so no build checks its gates")]),
    ("lint sourceFiles: user `templates/` directories are scanned while `LanesCli/templates/` is ignored",
      (found.filter (·.2.2.1 == "no-sorry")).map (fun f => (f.1, f.2.1))
        == [("App/Web/templates/View.lean", 1)]),
    ("lanes new: reserves `Test`, `Testing`, `Examples`, and `Semantics` so app directories never trigger lint exemptions",
      !New.validName "test" && !New.validName "testing"
        && !New.validName "examples" && !New.validName "semantics") ]

def mechanizedProseTests (root : System.FilePath) : IO (List (String × Bool)) := do
  write root "Lanes.lean" "module\n"
  write root "LanesCli/Layers.lean" ""
  write root "lean-toolchain" "leanprover/lean4:v4.37.0-rc1\n"
  write root "Lanes/Data/NoMod.lean" "def x := 1\n"
  write root "Lanes/Data/BadEnv.lean" "module\ndef leak := IO.getEnv \"X\"\n"
  write root "Lanes/Runtime/IO/Environment.lean" "module\ndef load := IO.getEnv \"X\"\n"
  write root "app/lakefile.toml"
    ("[[input_dir]]\nname = \"assets\"\npath = \"assets\"\n"
      ++ "[[lean_lib]]\nname = \"App\"\nglobs = [\"App.+\"]\nneeds = [\"@/assets\"]\n")
  write root "app/assets/ok.css" "body {}\n"
  write root "app/untracked.txt" "hi\n"
  write root "app/App/Domain.lean"
    "def badAssert : Nat := Id.run do\n  assert! true\n  return 1\ndef badSt (s : ST.Ref s Nat) := s\n"
  write root "app/App/Web.lean"
    ("def okCss := include_str \"../assets/ok.css\"\n"
      ++ "def untrk := include_str \"../untracked.txt\"\n"
      ++ "def ghost := include_str \"../missing.txt\"\n"
      ++ "def badIo : IO Unit := pure ()\n")
  write root "app/App/Serve.lean" "def badEnv := IO.getEnv \"PORT\"\n"
  write root "app/App/Helper.lean" "import Lanes.Services.Postgres\n"
  write root "app/Main.lean" "import Lanes.Services.Postgres\ndef mainEnv := IO.getEnv \"HOST\"\n"
  write root "app/Tests/Vacuous.lean"
    "def props := [.always \"inv\" fun s => s > 0]\ndef run := Check.search m props {}\n"
  write root "app/Tests/Witnessed.lean"
    ("def props := [.always \"inv\" fun s => s > 0, .sometimes \"hit\" fun s => s == 2]\n"
      ++ "def run := Check.search m props { states_max := 5000 }\ndef envOk := IO.getEnv \"LANES_POSTGRES\"\n")
  let rep ← lint root
  let byRule (r : String) := (rep.findings.filter (·.rule == r)).map fun f => (f.file.toString, f.line)
  return [
    ("lint module-system: requires `module` in `Lanes/` files when `lean-toolchain` is present",
      byRule "module-system" == [("Lanes/Data/NoMod.lean", 1)]),
    ("lint pure-no-io (extended): catches `assert!`, `ST`, and `IO` in downstream pure `Domain`/`Web` layers",
      (byRule "pure-no-io").filter (·.1.startsWith "app/") == [
        ("app/App/Domain.lean", 2),
        ("app/App/Domain.lean", 4),
        ("app/App/Web.lean", 4)]),
    ("lint no-env-lookup: catches `IO.getEnv` in `Lanes/` and `Serve` while allowing `Environment.lean`, downstream `Main.lean`, and `Tests/`",
      byRule "no-env-lookup" == [("Lanes/Data/BadEnv.lean", 2), ("app/App/Serve.lean", 1)]),
    ("lint layering (app DB driver boundary): catches DB driver import even in unslotted `App/Helper.lean` while allowing `Main.lean`",
      (byRule "layering").filter (·.1.startsWith "app/") == [("app/App/Helper.lean", 1)]),
    ("lint include-str-tracked: passes `input_dir` + `@/` tracked asset and flags untracked or missing `include_str` targets",
      byRule "include-str-tracked" == [("app/App/Web.lean", 2), ("app/App/Web.lean", 3)]),
    ("lint vacuity-witness: flags model-check `.always` without `.sometimes` and passes witnessed properties",
      byRule "vacuity-witness" == [("app/Tests/Vacuous.lean", 1)]),
    ("lint bounded-check-search: flags `Check.search` without `states_max` in app tests and passes bounded searches",
      byRule "bounded-check-search" == [("app/Tests/Vacuous.lean", 2)]) ]

def tests : IO (List (String × Bool)) := do
  let root ← LanesTests.Live.scratch "lint-1"
  let third ← LanesTests.Live.scratch "lint-2"
  let fourth ← LanesTests.Live.scratch "lint-3"
  let sixth ← LanesTests.Live.scratch "lint-4"
  let seventh ← LanesTests.Live.scratch "lint-5"
  let eighth ← LanesTests.Live.scratch "lint-6"
  let ninth ← LanesTests.Live.scratch "lint-7"
  let tenth ← LanesTests.Live.scratch "lint-8"
  let eleventh ← LanesTests.Live.scratch "lint-9"
  let twelfth ← LanesTests.Live.scratch "lint-10"
  let thirteenth ← LanesTests.Live.scratch "lint-11"
  let fourteenth ← LanesTests.Live.scratch "lint-12"
  let fifteenth ← LanesTests.Live.scratch "lint-13"
  let sixteenth ← LanesTests.Live.scratch "lint-14"
  let seventeenth ← LanesTests.Live.scratch "lint-15"
  let eighteenth ← LanesTests.Live.scratch "lint-16"
  let nineteenth ← LanesTests.Live.scratch "lint-17"
  try
    write sixteenth "Lanes/Db/Pure.lean"
      ("public import Std.Async\npublic import Lanes.Web.IO.Client\n"
        ++ "-- IO BaseIO Async in comment\ndef okErr (e : IO.Error) : String := toString e\n"
        ++ "structure Bad where\n  cb : String → IO Bool\n  bg : Async Unit\n  ref : IO.Ref Nat\n")
    write sixteenth "Lanes/Web/IO/Shell.lean"
      "public import Std.Async\ndef run : IO Unit := pure ()\n"
    write sixteenth "Lanes/Services/Redis.lean"
      "public import Lanes.Services.Redis.IO.Client\n"
    let pureIoHits := ((← lint sixteenth).findings.filter (·.rule == "pure-no-io")).map
      fun f => (f.file.toString, f.line)
    let results := (← fixTests root) ++ (← linkTests third)
      ++ (← oracleTests fourth) ++ (← layerTests sixth) ++ (← claimTests seventh)
      ++ gateTests ++ (← wordTests eighth) ++ (← seamTests ninth) ++ (← totalTests tenth)
      ++ (← hardeningTests eleventh) ++ (← parserBlindSpotTests twelfth) ++ (← dagAndEdgeTests thirteenth)
      ++ (← twinTests fourteenth) ++ (← standaloneAndTemplateTests fifteenth)
      ++ (← mechanizedProseTests seventeenth) ++ (← srcDirTests eighteenth)
      ++ (← blockTests) ++ liftTests ++ supersededTests ++ (← supersededLintTests nineteenth)
    return results ++ [
      ("lint pure-no-io: catches Std.Async, IO/ imports, IO, Async, and IO.Ref in pure Lanes/ modules while allowing IO.Error, comments, IO/, and service umbrellas",
        pureIoHits == [
          ("Lanes/Db/Pure.lean", 1),
          ("Lanes/Db/Pure.lean", 2),
          ("Lanes/Db/Pure.lean", 6),
          ("Lanes/Db/Pure.lean", 7),
          ("Lanes/Db/Pure.lean", 8)]),
      ("withCommas", Generated.withCommas 1587 == "1,587" && Generated.withCommas 50 == "50"
        && Generated.withCommas 1000000 == "1,000,000"),
      ("countless: an entry whose count a merge dropped is found, prose after a comma is not",
        Generated.countless "| a | `A/B.lean`,  lines  It | `C.c`, 12 lines | `T.lean`, against x |"
          == ["A/B.lean"]),
      ("--json: a string is quoted with JSON's escapes",
        jsonString "a \"b\"\\\n\x01" == "\"a \\\"b\\\"\\\\\\n\\u0001\""),
      ("--json: a `sorry` is a proof's failure, the rest checks",
        (Finding.mk "A.lean" 3 "no-sorry" "x").kind == "proof"
          && (Finding.mk "B.md" 1 "links" "z").kind == "check"),
      ("--json: the report gives the files, what was fixed, and each finding with its place",
        (Report.mk [⟨"A.lean", 3, "no-sorry", "no"⟩] [] 2).json
          == "{\"files\":2,\"fixed\":[],\"failed\":1,\"results\":[{\"name\":\"no-sorry\",\"kind\":\"proof\",\"status\":\"failed\",\"path\":\"A.lean\",\"line\":3,\"detail\":\"no\"}]}")]
  finally
    for dir in [root, third, fourth, sixth, seventh, eighth, ninth, tenth, eleventh, twelfth, thirteenth, fourteenth, fifteenth, sixteenth, seventeenth, eighteenth, nineteenth] do
      if ← dir.pathExists then IO.FS.removeDirAll dir

end LanesTests.Lint
