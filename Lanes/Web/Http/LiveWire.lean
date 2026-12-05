/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Version
public import Lanes.Lib.Encoding.Base64
public import Lanes.Web.Auth.Token
public import Lanes.Web.Http.Sse
public import Lanes.Db.Live

/-! # Live routes' text: values, changes, spans and versions as text with no `|`, `;` or `~` in them, and a watch, a live route's version and spans under the server's key -/

@[expose] public section

namespace Lanes.Http.Live

open Lanes.Db

def b64 (b : ByteArray) : String := Base64.encode .rawUrl b

def cell : Option Value → String
  | none => "-"
  | some .null => "n"
  | some (.int i) => s!"i{i.toInt}"
  | some (.bytes b) => "b" ++ b64 b
  | some (.text t) => "t" ++ b64 t.toUTF8
  | some (.bool true) => "T"
  | some (.bool false) => "F"

def cell? (s : String) : Option (Option Value) :=
  match s.toList with
  | ['-'] => some none
  | ['n'] => some (some .null)
  | ['T'] => some (some (.bool true))
  | ['F'] => some (some (.bool false))
  | 'i' :: rest => (String.ofList rest).toInt?.map fun i => some (.int (Int64.ofInt i))
  | 'b' :: rest => (Base64.decode .rawUrl (String.ofList rest)).map fun b => some (.bytes b)
  | 't' :: rest => do some (some (.text (← String.fromUTF8? (← Base64.decode .rawUrl (String.ofList rest)))))
  | _ => none

def value (v : Value) : String := cell (some v)

def value? (s : String) : Option Value := do (← cell? s)

def splitChar (s : String) (c : Char) : List String :=
  (s.toList.splitOn c).map String.ofList

def change (c : Change) : String := "|".intercalate (c.table :: c.cells.map cell)

def change? (s : String) : Option Change :=
  match splitChar s '|' with
  | table :: cells => do some { table, cells := ← cells.mapM cell? }
  | [] => none

def cond : Cond → String
  | .eq v => "e" ++ value v
  | .gt v => "g" ++ value v
  | .ge v => "G" ++ value v
  | .lt v => "l" ++ value v
  | .le v => "L" ++ value v
  | .mem vs => "m" ++ ",".intercalate (vs.map value)

def cond? (s : String) : Option Cond :=
  match s.toList with
  | 'e' :: v => .eq <$> value? (String.ofList v)
  | 'g' :: v => .gt <$> value? (String.ofList v)
  | 'G' :: v => .ge <$> value? (String.ofList v)
  | 'l' :: v => .lt <$> value? (String.ofList v)
  | 'L' :: v => .le <$> value? (String.ofList v)
  | 'm' :: rest =>
    if rest.isEmpty then some (.mem [])
    else .mem <$> (splitChar (String.ofList rest) ',').mapM value?
  | _ => none

def span : Span → String
  | .key t k => "|".intercalate ("k" :: t :: k.map value)
  | .range t conds => "|".intercalate ("r" :: t :: conds.map fun (n, c) => s!"{n}:{cond c}")

def span? (s : String) : Option Span :=
  match splitChar s '|' with
  | "k" :: t :: k => do some (.key t (← k.mapM value?))
  | "r" :: t :: conds => do
    some (.range t (← conds.mapM fun c => match splitChar c ':' with
      | [n, c] => do some (← n.toNat?, ← cond? c)
      | _ => none))
  | _ => none

/-- A version as PostgreSQL writes a snapshot, `xmin:xmax:xip,…`. -/
def version (v : Version) : String := s!"{v.xmin}:{v.xmax}:" ++ ",".intercalate (v.xip.map toString)

def version? (s : String) : Option Version :=
  match splitChar s ':' with
  | [lo, hi, ip] => do
    let xmin ← lo.toNat?
    let xmax ← hi.toNat?
    let xip ← if ip.isEmpty then some [] else (splitChar ip ',').mapM String.toNat?
    if xmin ≤ xmax && xip.all fun k => xmin ≤ k && k < xmax then some { xmin, xmax, xip } else none
  | _ => none

/-- What a live route's response gives its client to watch it by: the route, as the client
fetches it again, the version it read at and the spans it read. -/
structure Watch where
  route : String
  version : Version
  spans : List Span
  deriving DecidableEq, Repr

/-- Version tag of `Watch.encodeText`, so future wire formats fail closed instead of misparsing. -/
def watchVersion : String := "v1"

/-- The raw text encoding of `w` before encryption. -/
def Watch.encodeText (w : Watch) : String :=
  "~".intercalate ([watchVersion, b64 w.route.toUTF8, Live.version w.version] ++ w.spans.map span)

def Watch.decodeText? (text : String) : Option Watch := do
  match splitChar text '~' with
  | ver :: route :: v :: spans =>
    if ver == watchVersion then
      some { route := ← String.fromUTF8? (← Base64.decode .rawUrl route), version := ← version? v
             spans := ← spans.mapM span? }
    else none
  | _ => none

/-- The route goes in base64 too, since a route may hold `~`. -/
def Watch.payload (w : Watch) : String :=
  b64 w.encodeText.toUTF8

def Watch.ofPayload? (p : String) : Option Watch := do
  let text ← String.fromUTF8? (← Base64.decode .rawUrl p)
  Watch.decodeText? text

def purpose : Auth.Purpose := { name := "lanes-live" }

/-- The most bytes of a watch's token: one whose spans would pass it is not given, and the route
is not live for that response. -/
def token_max : Nat := 480

/-- Coarsen spans to one whole-table range per distinct table, preserving coverage. -/
def coarsen (spans : List Span) : List Span :=
  (spans.map Span.table).eraseDups.map fun t => .range t []

/-- The encrypted, session-bound token of a watch, valid until `expires_s`. If fine-grained spans
pass `token_max`, coarsens them to table-level ranges so wide queries stay live; `none` if even
that passes `token_max`. -/
def Watch.token (w : Watch) (keys : Auth.Keys) (expires_s : Nat) (session : String := "") :
    Option String :=
  let t := Auth.box keys purpose expires_s w.encodeText.toUTF8 session
  if t.utf8ByteSize ≤ token_max then some t
  else
    let coarse := Auth.box keys purpose expires_s
      { w with spans := coarsen w.spans }.encodeText.toUTF8 session
    if coarse.utf8ByteSize ≤ token_max then some coarse else none

/-- The watch a token names, if it decrypts and verifies under `keys` for `session` and has not
expired at `now_s`. -/
def Watch.ofToken? (keys : Auth.Keys) (now_s : Nat) (token : String) (session : String := "") :
    Option Watch :=
  if token.utf8ByteSize ≤ token_max then
    (Auth.unbox? keys purpose now_s token session).bind fun bs =>
      (String.fromUTF8? bs).bind Watch.decodeText?
  else none

/-- The watch and expiry second a token names, if it decrypts and verifies under `keys` for
`session` and has not expired at `now_s`. -/
def Watch.ofTokenWithExpiry? (keys : Auth.Keys) (now_s : Nat) (token : String)
    (session : String := "") : Option (Watch × Nat) :=
  if token.utf8ByteSize ≤ token_max then
    match Auth.boxedFields token with
    | some (_, expires_s, _) => (Watch.ofToken? keys now_s token session).map (·, expires_s)
    | none => none
  else none

/-- Every row `new` covers, `old` covers: a key `old` holds, or a range whose every condition is
one of `old`'s. -/
def Span.within : Span → Span → Bool
  | .key t k, .key t' k' => t == t' && k == k'
  | .key t k, .range t' conds => t == t' && conds.all fun (n, c) => (k[n]?).any c.holds
  | .range t cs, .range t' ds => t == t' && ds.all (cs.contains ·)
  | .range _ _, .key _ _ => false

/-- Whether spans watched cover new ones: if so, the watch need not be made again. -/
def covered (old new : List Span) : Bool := new.all fun n => old.any (Span.within n)

theorem Span.within_table (s : Span) : Span.within s (.range s.table []) = true := by
  cases s <;> simp [Span.within, Span.table]

theorem covered_coarsen (spans : List Span) : covered (coarsen spans) spans = true := by
  simp only [covered, List.all_eq_true, List.any_eq_true, coarsen, List.mem_map]
  intro s hs
  refine ⟨.range s.table [], ⟨s.table, ?_, rfl⟩, Span.within_table s⟩
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨s, hs, rfl⟩)

/-! ## The stream -/

/-- `GET /_lanes/live?w=…&w=…`, a stream of events with a watch's token for each `w`. -/
def streamPath : List String := ["_lanes", "live"]

def scriptPath : List String := ["_lanes", "live.js"]

/-- The response header of a live route's token. -/
def tokenHeader : String := "lanes-live"

/-- The request header of the token a client watches a route under when it fetches it again. -/
def watchingHeader : String := "lanes-watching"

/-- The response header that says whether the client must watch the route again: `1` when what
it read is not covered by the token it sent, else `0`. -/
def rewatchHeader : String := "lanes-rewatch"

/-- The most tokens of one stream. -/
def tokens_max : Nat := 16

/-- A stream's request line, its tokens at their longest, fits in the 8,192 bytes of
`Request.Limits.line_max` by default, which is nginx's default too. -/
theorem stream_fits : streamPath.length + tokens_max * (token_max + 3) + 64 ≤ 8192 := by
  decide

/-- The tokens a stream's request names, or why it is refused: none, or more than `tokens_max`. -/
def tokens (r : Request) : Except String (List String) :=
  let ts := (r.query.filter (·.1 == "w")).map (·.2)
  if ts.isEmpty then .error "a stream watches at least one route"
  else if ts.length ≤ tokens_max then .ok ts
  else .error s!"a stream watches at most {tokens_max} routes, and this one names {ts.length}"

/-- An event's id: the connection, and the number of the event on it. -/
def eventId (conn n : Nat) : String := s!"{conn}:{n}"

/-- The connection and the number of the last event a pull's `after` names. -/
def eventId? (s : String) : Option (Nat × Nat) :=
  match s.splitOn ":" with
  | [c, n] => do some (← c.toNat?, ← n.toNat?)
  | _ => none

/-- An event; its `data` is not empty, since a part with no bytes is no part (`Stream.part`). -/
def event (conn n : Nat) (name data : String) : Response :=
  Sse.Event.response { data, event := some name, id := some (eventId conn n) }

/-! ## Decisions -/

/-- Whether a client must watch a route again: unless the token it fetched under, if it verifies,
names the same route and covers what the response read. -/
def rewatch (old : Option Watch) (w : Watch) : Bool :=
  match old with
  | some o => !(o.route == w.route && covered o.spans w.spans)
  | none => true

/-- A live route's headers: its version, and with a token, the token and whether to watch again;
with none, no token, which tells the client to stop watching the route. -/
def headers (v : Version) (token : Option String) (again : Bool) : List (String × String) :=
  ("lanes-version", version v) ::
    match token with
    | some t => [(tokenHeader, t), (rewatchHeader, if again then "1" else "0")]
    | none => []

/-- What waits for a stream's next pull: every kind of output once, each query once, so at most
the stream's watches. -/
structure Pending where
  full : Bool := false
  resync : Bool := false
  refused : List Nat := []
  changed : List Nat := []
  deriving DecidableEq, Repr

def addNew (l : List Nat) (q : Nat) : List Nat := if l.contains q then l else l ++ [q]

def Pending.add (p : Pending) : Db.Live.Out Nat Nat → Pending
  | .full _ => { p with full := true }
  | .resync _ => { p with resync := true }
  | .refused _ q => { p with refused := addNew p.refused q }
  | .changed _ qs => { p with changed := qs.foldl addNew p.changed }

def indexes (qs : List Nat) : String := " ".intercalate (qs.map toString)

/-- The event a pull is answered with, and what waits for the next: a connection refused ends the
rest; a resync covers what changed; a refusal, the changes of the queries it names. -/
def Pending.next (p : Pending) : Option ((String × String) × Pending) :=
  if p.full then some (("full", "conns_max"), {})
  else if p.resync then some (("resync", "all"), { p with resync := false, changed := [] })
  else if !p.refused.isEmpty then
    some (("refused", indexes p.refused), { p with refused := [], changed := p.changed.filter (!p.refused.contains ·) })
  else if !p.changed.isEmpty then some (("changed", indexes p.changed), {})
  else none

end Lanes.Http.Live
