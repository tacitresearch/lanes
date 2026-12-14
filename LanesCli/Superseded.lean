/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
`superseded`: application code that hand-rolls what the library provides. Each row of `rows` is
one hand-rolled form, matched token for token (`Piece`), the helper that replaces it, and why;
a finding names the helper.

It reads an application's code: every file under `examples/` in Lanes itself, and every file of
a downstream project (`lanes lint` run in an application), the files `lanes new` writes among
them. The library is where the helpers are written, so it is not read.

**A library change that adds a helper replacing a hand-rolled form adds its row here in the same
change**, with a test of `LanesTests/Lint.lean` that the form fires and that a near miss (the
helper itself, or the nearest legitimate form) does not. A row matches the hand-rolled form
exactly: one that fires on code that is right is a bug of the row.
-/

namespace Lanes.Cli.Superseded

/-- A token of code (comments removed, strings kept): a name with its dots, a string literal
(an interpolated `s!"…"` with what it interpolates), a number, a bracket, or a run of other
symbols. With its line, from 1. -/
structure Token where
  text : String
  line : Nat
  deriving Repr, BEq, Inhabited

def symbolChars : List Char :=
  ['·', '⟨', '⟩', '←', '→', '↦', '∀', '∃', '≤', '≥', '≠', '∧', '∨', '¬', '×', '∘', '▸', 'λ', '∈',
   '∉', '⁻', '¹', '↑', '⦃', '⦄', '‹', '›', '∣', '⊢', '⊆', '∪', '∩', '∅', '≫', '≪', '•', '‖']

def isNameChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '.' || c == '!' || c == '?' || c == '\''
    || (c.toNat > 127 && !symbolChars.contains c)

def isBracket (c : Char) : Bool := "()[]{}⟨⟩".contains c

/-- The end, past its closing quote, of the string literal whose opening quote is at `k`; inside
an interpolated one (`interp`), `{…}` is code, which may hold strings of its own. Each step reads
one character, so `cs.size` steps reach the end. -/
def stringEnd (cs : Array Char) (k : Nat) (interp : Bool) : Nat :=
  go cs.size (k + 1) [] interp
where
  /-- At `i`, inside the strings and braces `stack` holds, the innermost first: `true` for a
  string (`interp` for one that interpolates), `false` for a brace of code. -/
  go : Nat → Nat → List Bool → Bool → Nat
    | 0, i, _, _ => i
    | fuel + 1, i, stack, interp =>
      match stack, cs[i]? with
      | _, none => i
      -- in the string itself (`stack` empty) or in a string within a brace (`true :: _`)
      | [], some '\\' | true :: _, some '\\' => go fuel (i + 2) stack interp
      | [], some '"' => i + 1
      | true :: rest, some '"' => go fuel (i + 1) rest interp
      | [], some '{' => if interp then go fuel (i + 1) [false] interp else go fuel (i + 1) [] interp
      | true :: _, some _ => go fuel (i + 1) stack interp
      -- in a brace of code
      | false :: _, some '"' => go fuel (i + 1) (true :: stack) interp
      | false :: _, some '{' => go fuel (i + 1) (false :: stack) interp
      | false :: rest, some '}' => go fuel (i + 1) rest interp
      | _, some _ => go fuel (i + 1) stack interp

/-- The tokens of `code`, a file's text with its comments removed and its strings kept. -/
def tokens (code : String) : Array Token := Id.run do
  let cs := code.toList.toArray
  let mut out : Array Token := #[]
  let mut k := 0
  let mut line := 1
  while k < cs.size do
    let c := cs[k]!
    if c == '\n' then
      line := line + 1
      k := k + 1
    else if c.isWhitespace then
      k := k + 1
    else if c == '\'' && (k == 0 || !isNameChar cs[k - 1]!)
        && (cs[k + 2]? == some '\'' || cs[k + 1]? == some '\\') then
      -- A character literal (`'"'`, `'\''`, `'\x41'`): one token, so that a quote in it opens no
      -- string. A `'` after a name is its prime (`h'`).
      let mut j := k + 2
      if cs[k + 1]? == some '\\' then
        j := k + 3
        while j < cs.size && cs[j]! != '\'' && cs[j]! != '\n' do j := j + 1
      out := out.push ⟨String.ofList (cs.extract k (j + 1)).toList, line⟩
      k := j + 1
    else if c == '"' || ((c == 's' || c == 'm' || c == 'f') && cs[k + 1]? == some '!'
        && cs[k + 2]? == some '"') then
      let start := if c == '"' then k else k + 2
      let stop := stringEnd cs start (c != '"')
      let text := String.ofList (cs.extract k stop).toList
      out := out.push ⟨text, line⟩
      line := line + (text.toList.filter (· == '\n')).length
      k := stop
    else if isBracket c then
      out := out.push ⟨c.toString, line⟩
      k := k + 1
    else if isNameChar c then
      let mut j := k
      while j < cs.size && isNameChar cs[j]! do j := j + 1
      out := out.push ⟨String.ofList (cs.extract k j).toList, line⟩
      k := j
    else
      let mut j := k
      while j < cs.size && !isNameChar cs[j]! && !isBracket cs[j]! && !cs[j]!.isWhitespace
          && cs[j]! != '"' do
        j := j + 1
      out := out.push ⟨String.ofList (cs.extract k j).toList, line⟩
      k := j
  return out

/-- One piece of a hand-rolled form. -/
inductive Piece where
  /-- This token. -/
  | is (text : String)
  /-- One of these tokens. -/
  | oneOf (texts : List String)
  /-- The name `n` or a qualified form of it: `Postgres.reset` matches `Postgres.reset` and
  `Lanes.Postgres.reset`. -/
  | name (n : String)
  /-- A field or method `f` of something: `mapError` matches `q.mapError` and the `.mapError`
  after `(…)`. -/
  | field (f : String)
  /-- An interpolated string `s!"…"`. -/
  | interpolated
  /-- One token, or one bracketed group. -/
  | any
  /-- Any tokens, as few as can be. Every piece of a form is on the line it starts on. -/
  | gap
  deriving Repr

/-- Whose code a row reads. -/
inductive Scope where
  /-- Every file of the application. -/
  | all
  /-- Every file but its proofs (`Proofs/`), which may state what a form means. -/
  | notProofs
  deriving Repr, BEq

/-- A hand-rolled form, the helper that replaces it, and why. -/
structure Row where
  /-- The row's name, as a finding gives it. -/
  name : String
  pattern : List Piece
  /-- The helper to use instead. -/
  use : String
  why : String
  scope : Scope := .notProofs

/-- The hand-rolled forms. -/
def rows : List Row := [
  { name := "mapError-nofun", pattern := [.field "mapError", .oneOf ["nofun", "Empty.elim"]]
    use := "`DbM.liftTotal`: read the `QueryM Db Empty α` with `←` as it is"
    why := "a read that cannot fail is lifted into any transaction or query by `MonadLift`" },
  { name := "postgres-reset", pattern := [.name "Postgres.reset"]
    use := "`Postgres.Testing.withReset name schema migrations test`"
    why := "it starts the server and clears the tables, the id sequence and the migrations' records" },
  { name := "sealed-cookie-read", pattern := [.field "cookie?", .gap, .field "unbox?"]
    use := "`Http.SealedCookie.read` (and `make`, `clear` for the cookie it sets)"
    why := "one sealed cookie has one name, its `__Host-` prefix, its flags and its lifetime" },
  { name := "fresh-bytes", pattern := [.is "⟨", .field "bytes", .is ",", .field "long", .is "⟩"]
    use := "`Secret.Bytes.fresh`"
    why := "it draws fresh secret bytes once, with the proof of their length" },
  { name := "form-field", pattern := [.field "attr?", .is "\"name\"", .is "==", .is "some"]
    use := "`Testing.Html.Element.field?`"
    why := "it reads a form's field by its name as a browser submits it" },
  { name := "csrf-supplied", pattern := [.field "csrf.header.toLower"]
    use := "`CsrfNames.supplied?` (its header, else its field), and the CSRF lemmas of "
      ++ "`Lanes/Web/Http/RouterSound.lean`"
    why := "it is what `defaultCheckCsrf` reads, so a theorem about it names the check's own input"
    scope := .all },
  { name := "count-all", pattern := [.field "countWhere", .is "(", .is "fun", .is "_", .is "=>",
      .is "true", .is ")"]
    use := "`TableMap.size` (`TableMap.countWhere_true` is the simp lemma)"
    why := "the count of every row is the table's size"
    scope := .all },
  { name := "cookie-header", pattern := [.is "(", .is "\"cookie\"", .is ",", .interpolated]
    use := "`Http.cookieHeader`, or a `Testing.Browser` that keeps the cookies it is set"
    why := "a cookie header written by hand is not the one a browser sends" },
  { name := "race-sleep", pattern := [.name "Async.race", .gap, .name "Async.sleep"]
    use := "`Lanes.Async.within timeout_ms work`"
    why := "it bounds a step by a deadline, and says `none` when it passed" },
  { name := "wall-clock", pattern := [.name "Std.Time.Timestamp.now", .gap,
      .field "toMillisecondsSinceUnixEpoch"]
    use := "`Lanes.Clock.wallMs`"
    why := "the wall clock in milliseconds is read one way, and tests replace it" },
  { name := "job-key", pattern := [.name "Payload", .is "(", .gap, .name "Jobs.Run", .is ")"]
    use := "`Db.Jobs.Run.key run name`"
    why := "a job's key is one encoding of its run and name, proved injective (`Run.key_inj`)"
    scope := .all },
  { name := "utf8-bound", pattern := [.field "utf8ByteSize", .is "≤", .is "4", .is "*"]
    use := "`Lanes.utf8ByteSize_ofList_le` (`Lanes/Lib/Encoding/Utf8.lean`), or `S3.Key.numbered` "
      ++ "for a key with a number"
    why := "a string's UTF-8 size is bounded by its characters once, in the library"
    scope := .all },
  { name := "split-path", pattern := [.field "splitOn", .is "\"/\"", .is ")", .field "filter"]
    use := "the typed routes (`Route.path.print`, `Endpoint.request`), or in a test `Testing.segments`"
    why := "a path split into its segments, the empty ones dropped, is what a route parses and prints" }]

/-- Whether `t` is the name `n` or a qualified form of it. -/
def isName (t n : String) : Bool := t == n || t.endsWith ("." ++ n)

/-- Whether `t` is the field `f` of something. -/
def isField (t f : String) : Bool := t.endsWith ("." ++ f)

/-- The index past the bracketed group that opens at `k`, or past the token at `k`. -/
def skipUnit (ts : Array Token) (k : Nat) : Nat := Id.run do
  let opens := ["(", "[", "{", "⟨"]
  let closes := [")", "]", "}", "⟩"]
  let some t := ts[k]? | return k
  unless opens.contains t.text do return k + 1
  let mut depth := 0
  let mut i := k
  while i < ts.size do
    let s := ts[i]!.text
    if opens.contains s then depth := depth + 1
    else if closes.contains s then
      depth := depth - 1
      if depth == 0 then return i + 1
    i := i + 1
  return i

/-- Whether `pieces` match the tokens from `k`. Each step reads a token or a piece, so
`ts.size + pieces.length + 1` steps decide it. -/
def matchesAt (ts : Array Token) (line : Nat) (pieces : List Piece) (k : Nat) : Bool :=
  go (ts.size + pieces.length + 1) pieces k
where
  go : Nat → List Piece → Nat → Bool
    | _, [], _ => true
    | 0, _ :: _, _ => false
    | fuel + 1, .gap :: rest, k =>
      if go fuel rest k then true
      else match ts[k]? with
        | some t => t.line == line && go fuel (.gap :: rest) (k + 1)
        | none => false
    | fuel + 1, .any :: rest, k => k < ts.size && go fuel rest (skipUnit ts k)
    | fuel + 1, p :: rest, k =>
      match ts[k]? with
      | none => false
      | some t =>
        let hit := match p with
          | .is s => t.text == s
          | .oneOf ss => ss.contains t.text
          | .name n => isName t.text n
          | .field f => isField t.text f
          | .interpolated => ["s!\"", "m!\"", "f!\""].any (t.text.startsWith ·)
          | .gap | .any => false
        hit && t.line == line && go fuel rest (k + 1)

/-- The lines, from 1, where `row`'s form starts in the tokens `ts`. -/
def linesOf (row : Row) (ts : Array Token) : List Nat := Id.run do
  let mut found : Array Nat := #[]
  for h : k in [0:ts.size] do
    let line := ts[k].line
    if matchesAt ts line row.pattern k then
      if found.back? != some line then found := found.push line
  return found.toList

/-- Each row's form in `code` (a file's text with comments removed and strings kept), with its
line: those of `rows` whose scope reads the file (`proof` when it is one of `Proofs/`). -/
def findings (code : String) (proof : Bool) (table : List Row := rows) : List (Nat × Row) :=
  let ts := tokens code
  table.flatMap fun row =>
    if proof && row.scope == .notProofs then []
    else (linesOf row ts).map (·, row)

/-- A finding's text. -/
def Row.message (row : Row) : String :=
  s!"hand-rolled `{row.name}`: use {row.use}; {row.why}"

end Lanes.Cli.Superseded
