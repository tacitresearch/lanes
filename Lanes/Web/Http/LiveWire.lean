/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Version
public import Lanes.Lib.Encoding.Base64
public import Lanes.Web.Auth.Token
public import Lanes.Web.Http.Sse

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

def change (c : Change) : String := "|".intercalate (c.table :: c.cells.map cell)

def change? (s : String) : Option Change :=
  match s.splitOn "|" with
  | table :: cells => do some { table, cells := ← cells.mapM cell? }
  | [] => none

def cond : Cond → String
  | .eq v => "e" ++ value v
  | .gt v => "g" ++ value v
  | .ge v => "G" ++ value v
  | .lt v => "l" ++ value v
  | .le v => "L" ++ value v

def cond? (s : String) : Option Cond :=
  match s.toList with
  | 'e' :: v => .eq <$> value? (String.ofList v)
  | 'g' :: v => .gt <$> value? (String.ofList v)
  | 'G' :: v => .ge <$> value? (String.ofList v)
  | 'l' :: v => .lt <$> value? (String.ofList v)
  | 'L' :: v => .le <$> value? (String.ofList v)
  | _ => none

def span : Span → String
  | .key t k => "|".intercalate ("k" :: t :: k.map value)
  | .range t conds => "|".intercalate ("r" :: t :: conds.map fun (n, c) => s!"{n}:{cond c}")

def span? (s : String) : Option Span :=
  match s.splitOn "|" with
  | "k" :: t :: k => do some (.key t (← k.mapM value?))
  | "r" :: t :: conds => do
    some (.range t (← conds.mapM fun c => match c.splitOn ":" with
      | [n, c] => do some (← n.toNat?, ← cond? c)
      | _ => none))
  | _ => none

/-- A version as PostgreSQL writes a snapshot, `xmin:xmax:xip,…`. -/
def version (v : Version) : String := s!"{v.xmin}:{v.xmax}:" ++ ",".intercalate (v.xip.map toString)

def version? (s : String) : Option Version :=
  match s.splitOn ":" with
  | [lo, hi, ip] => do
    let xmin ← lo.toNat?
    let xmax ← hi.toNat?
    let xip ← if ip.isEmpty then some [] else (ip.splitOn ",").mapM String.toNat?
    if xmin ≤ xmax && xip.all fun k => xmin ≤ k && k < xmax then some { xmin, xmax, xip } else none
  | _ => none

/-- What a live route's response gives its client to watch it by: the route, as the client
fetches it again, the version it read at and the spans it read. -/
structure Watch where
  route : String
  version : Version
  spans : List Span
  deriving DecidableEq, Repr

def Watch.payload (w : Watch) : String :=
  b64 ("~".intercalate ([w.route, Live.version w.version] ++ w.spans.map span)).toUTF8

def Watch.ofPayload? (p : String) : Option Watch := do
  let text ← String.fromUTF8? (← Base64.decode .rawUrl p)
  match text.splitOn "~" with
  | route :: v :: spans => some { route, version := ← version? v, spans := ← spans.mapM span? }
  | _ => none

def purpose : Auth.Purpose := { name := "lanes-live" }

/-- The most bytes of a watch's token: one whose spans would pass it is not given, and the route
is not live for that response. -/
def token_max : Nat := 512

/-- The token of a watch, valid until `expires_s`; none past `token_max`. -/
def Watch.token (w : Watch) (keys : Auth.Keys) (expires_s : Nat) : Option String :=
  let t := Auth.sign keys purpose expires_s w.payload
  if t.utf8ByteSize ≤ token_max then some t else none

/-- The watch a token names, if the server's keys signed it and it has not expired at `now_s`. -/
def Watch.ofToken? (keys : Auth.Keys) (now_s : Nat) (token : String) : Option Watch :=
  if token.utf8ByteSize ≤ token_max then (Auth.verify keys purpose now_s token).bind Watch.ofPayload?
  else none

/-- Every value `c` admits, `d` admits. Unsure is `false`: the cost is a reconnection. -/
def Cond.implies : Cond → Cond → Bool
  | .eq v, d => d.holds v
  | .gt a, .gt b | .gt a, .ge b | .ge a, .ge b => a.compare b != .lt
  | .ge a, .gt b => a.compare b == .gt
  | .lt a, .lt b | .lt a, .le b | .le a, .le b => a.compare b != .gt
  | .le a, .lt b => a.compare b == .lt
  | .gt _, .eq _ | .gt _, .lt _ | .gt _, .le _ | .ge _, .eq _ | .ge _, .lt _ | .ge _, .le _
  | .lt _, .eq _ | .lt _, .gt _ | .lt _, .ge _ | .le _, .eq _ | .le _, .gt _ | .le _, .ge _ => false

/-- Every row `new` covers, `old` covers. -/
def Span.within : Span → Span → Bool
  | .key t k, .key t' k' => t == t' && k == k'
  | .key t k, .range t' conds => t == t' && conds.all fun (n, c) => (k[n]?).any c.holds
  | .range t cs, .range t' ds => t == t' && ds.all fun (n, d) => cs.any fun (m, c) => m == n && Cond.implies c d
  | .range _ _, .key _ _ => false

/-- Whether spans watched cover new ones: if so, the watch need not be made again. -/
def covered (old new : List Span) : Bool := new.all fun n => old.any (Span.within n)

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

/-- The most watches of one stream. -/
def watches_max : Nat := 16

/-- The tokens a stream's request names, or why it is refused: more than `watches_max`. -/
def tokens (r : Request) : Except String (List String) :=
  let ts := (r.query.filter (·.1 == "w")).map (·.2)
  if ts.length ≤ watches_max then .ok ts
  else .error s!"a stream watches at most {watches_max} routes, and this one names {ts.length}"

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

end Lanes.Http.Live
