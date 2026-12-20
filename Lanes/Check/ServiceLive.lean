/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Check.Service

/-! Live routes in the service model: the store announces its commits, instances hear them and tell their watches, and subscribers fetch again when told. -/

@[expose] public section

namespace Lanes.Check.Service.Live

open Lanes.Db Lanes.Http

/-- What a subscriber reads of a response it renders. -/
structure Got where
  version : Version
  token : Option String
  rewatch : Bool
  deriving DecidableEq, Repr

/-- A response as `live.js` reads it: rendered only with a status of success and a version. -/
def Got.ofResponse (r : Response) : Option Got :=
  if 200 ≤ r.status && r.status < 300 then
    ((r.header? "lanes-version").bind Live.version?).map fun version =>
      { version, token := r.header? Live.tokenHeader
        rewatch := r.header? Live.rewatchHeader != some "0" }
  else none

/-- A subscriber: a page that shows one live route. What it holds is the outside's. -/
structure Client (R : Type) where
  /-- The version and the response it shows. -/
  shown : Option (Version × R) := none
  /-- The token of the response it shows, which it watches the route under. -/
  token : Option String := none
  /-- Its stream on its instance, while open. -/
  conn : Option Nat := none
  /-- It fetches its route: at its start, when told, and when its stream opens again. -/
  due : Bool := true
  fetching : Bool := false
  /-- Its instance has not been sent the watch it shows. -/
  unsent : Bool := false
  deriving DecidableEq, Hashable, Repr

/-- The response of a fetch: one not rendered is fetched again; one older than what it shows is
dropped (`Db.Live.accepts`); a token is watched under, and none stops the watch. -/
def Client.take {R : Type} (k : Client R) (got : Option Got) (r : R) : Client R :=
  match got with
  | none => { k with fetching := false, due := true }
  | some g =>
    if Db.Live.accepts Live.footprint (k.shown.map (·.1)) g.version then
      { k with fetching := false, shown := some (g.version, r), token := g.token
               unsent := if g.token.isSome then g.rewatch || k.conn.isNone else k.conn.isSome }
    else { k with fetching := false }

/-- Its stream ended: it opens one again, watches again and fetches again. -/
def Client.dropped {R : Type} (k : Client R) : Client R :=
  { k with conn := none, unsent := k.token.isSome, due := true }

/-- An in-flight fetch wiped by a restart of its host or database crash is made due again. -/
def Client.cutFetch {R : Type} (k : Client R) : Client R :=
  if k.fetching then { k with fetching := false, due := true } else k

/-- An event of its stream: told, it fetches again; refused, it stops watching; over its client's
share of watches, it sends its watch again later; with no room for its stream, it opens one again. -/
def Client.told {R : Type} (k : Client R) (event : String) : Client R :=
  if event == "changed" || event == "resync" then { k with due := true }
  else if event == "refused" then { k with token := none }
  else if event == "share" then { k with unsent := k.token.isSome }
  else if event == "full" then { k with conn := none, unsent := k.token.isSome }
  else k

/-- An instance's live machine, as `Live.Shell` runs it: what it heard of the store's
announcements, and what waits for each stream's pull. -/
structure Instance where
  machine : Live.State := {}
  /-- The announcements heard: the next is the one at this index. -/
  heard : Nat := 0
  pending : List (Nat × Live.Pending) := []
  nextConn : Nat := 1
  deriving DecidableEq, Hashable, Repr

def Instance.take (pending : List (Nat × Live.Pending)) (out : Live.Out) : List (Nat × Live.Pending) :=
  let c := out.conn
  pending.map fun (c', p) => if c' == c then (c', p.add out) else (c', p)

/-- One input to the machine; each output waits for its stream's pull. -/
def Instance.feed (cfg : Db.Live.Config) (k : Instance) (x : Live.In) : Instance :=
  let (machine, outs) := Db.Live.step cfg Live.footprint k.machine x
  { k with machine, pending := outs.foldl Instance.take k.pending }

/-- An announcement or a loss, and the tick the machine's thread gives at once after it. -/
def Instance.hears (cfg : Db.Live.Config) (k : Instance) (x : Live.In) : Instance :=
  (k.feed cfg x).feed cfg .tick

/-- An instance at its start: its listener is told `lost` with the version now, and hears the
commits after. -/
def Instance.start (cfg : Db.Live.Config) (commits heard nextConn : Nat) : Instance :=
  ({ heard, nextConn } : Instance).hears cfg (.lost (.ofCount commits))

def Instance.marked (k : Instance) : Bool := k.machine.lost || k.machine.watches.any (·.dirty)

/-- The faults and the re-checks still to come. -/
structure Faults where
  /-- A subscriber's stream is cut. -/
  cuts : Nat := 0
  /-- An instance starts again, its machine empty. -/
  restarts : Nat := 0
  /-- An instance's listener falls behind and is told `lost`. -/
  losses : Nat := 0
  /-- An announcement reaches an instance never, and nothing says so. -/
  drops : Nat := 0
  rechecks : Nat := 0
  deriving DecidableEq, Hashable, Repr

/-- Subscriber `c` on an address of its own. -/
def subscriber (c : Nat) : Db.Live.Client := .peer (.v4 ⟨c % 2 ^ 32, Nat.mod_lt _ (by decide)⟩)

/-- An application with live routes as the model serves it. -/
structure Served (X S : Type) [DbState S] (E Q A R D OE : Type) where
  app : Setup X S E Q A R D OE
  /-- Each subscriber: the request it fetches, which no other task starts, and its instance. -/
  subs : List (X × Nat)
  instances : Nat := 1
  machine : Db.Live.Config := {}
  /-- Whom each subscriber's connections are counted against (`Db.Live.Config.connsShare`). -/
  client : Nat → Db.Live.Client := subscriber
  opts : Live.Options := {}
  keys : Auth.Keys
  now_s : Nat := 0
  got : R → Option Got
  faults : Faults := {}

structure State (X S A R D : Type) where
  base : Service.State X S A R D
  /-- The database after each commit: the store at version `n` is the entry at `n`. -/
  history : List S
  /-- The commits announced, numbered, oldest first. -/
  announced : List (Nat × List Change) := []
  instances : List Instance
  clients : List (Client R)
  faults : Faults
  deriving DecidableEq, Hashable

inductive Label (X A OE : Type) where
  | base (l : Service.Label X A OE)
  | hear (instance_ : Nat)
  | flush (instance_ : Nat)
  | recheck (instance_ : Nat)
  | lose (instance_ : Nat)
  | drop (instance_ : Nat)
  | restart (instance_ : Nat)
  | watch (sub : Nat)
  | pull (sub : Nat)
  | cut (sub : Nat)
  deriving DecidableEq, Hashable, Repr

def Label.kind {X A OE : Type} : Label X A OE → String
  | .base l => l.kind
  | .hear _ => "hear"
  | .flush _ => "tell"
  | .recheck _ => "recheck"
  | .lose _ => "lose"
  | .drop _ => "drop"
  | .restart _ => "restart"
  | .watch _ => "watch"
  | .pull _ => "pull"
  | .cut _ => "cut"

/-- Live steps and base service steps have distinct failure scopes. -/
def Label.describe {X A OE : Type} (name : X → String) (l : Label X A OE) : String :=
  match l with
  | .base step => step.describe name
  | .restart i => s!"restart listener {i}"
  | .hear i | .flush i | .lose i | .drop i | .recheck i => s!"{l.kind} on instance {i}"
  | .watch c | .pull c | .cut c => s!"{l.kind} subscriber {c}"

/-- The scheduler role of each live transition, including the service's own faults. -/
def Label.role {X A OE : Type} : Label X A OE → Dst.Role
  | .base l => l.role
  | .restart _ | .lose _ | .drop _ | .cut _ => .fault
  | .recheck _ => .clock
  | .watch _ | .pull _ | .hear _ | .flush _ => .progress

section Model

variable {X S E Q A R D OE : Type} [DbState S] [BEq X]

namespace Served

variable (lv : Served X S E Q A R D OE)

/-- The application with its subscribers' fetches: one may start at any moment. -/
def served : Setup X S E Q A R D OE :=
  { lv.app with recur := fun db now_ms inFlight => lv.app.recur db now_ms inFlight ++ lv.subs.map (·.1) }

def sub? (x : X) : Option Nat :=
  let i := lv.subs.findIdx (·.1 == x)
  if i < lv.subs.length then some i else none

def instanceOf (c : Nat) : Nat := (lv.subs[c]?.map (·.2)).getD 0

def init : State X S A R D where
  base := lv.served.init
  history := [lv.app.db]
  instances := List.replicate lv.instances (Instance.start lv.machine 0 0 1)
  clients := lv.subs.map fun _ => {}
  faults := lv.faults

/-- The changes of the transaction a step commits. -/
def committed (s : Service.State X S A R D) : Service.Label X A OE → List Change
  | .step j x .ran =>
    match s.tasks.find? (·.key == (x, j)) with
    | some r =>
      match lv.served.left r with
      | .txn c _ => lv.app.changes c s
      | .done _ | .query .. | .watch .. | .call .. | .offload .. => []
    | none => []
  | .late j x =>
    match s.lost.find? (·.key == (x, j)) with
    | some r =>
      match lv.served.left r with
      | .txn c _ => lv.app.changes c s
      | .done _ | .query .. | .watch .. | .call .. | .offload .. => []
    | none => []
  | .start .. | .step _ _ .failed | .step _ _ .unknown | .step _ _ .sent | .step _ _ (.replied _)
  | .step _ _ (.drew _) | .step _ _ .stepped | .crash .. | .restart _ | .dbCrash | .event ..
  | .tick _ => []

/-- The response a step ends a subscriber's fetch with. -/
def fetched (s : Service.State X S A R D) : Service.Label X A OE → Option (Nat × Option R)
  | .step j x .ran =>
    (s.tasks.find? (·.key == (x, j))).bind fun r =>
      (lv.sub? r.start).bind fun c =>
        match lv.served.left r with
        | .done result => some (c, some result)
        | .query .. | .txn .. | .watch .. | .call .. | .offload .. => none
  | .crash _ x => (lv.sub? x).map (·, none)
  | .start .. | .step _ _ .failed | .step _ _ .unknown | .step _ _ .sent | .step _ _ (.replied _)
  | .step _ _ (.drew _) | .step _ _ .stepped | .restart _ | .dbCrash | .late .. | .event ..
  | .tick _ => none

def _root_.Lanes.Check.Service.Live.State.setClient (s : State X S A R D) (c : Nat) (f : Client R → Client R) : State X S A R D :=
  { s with clients := s.clients.modify c f }

def _root_.Lanes.Check.Service.Live.State.setInstance (s : State X S A R D) (i : Nat) (f : Instance → Instance) : State X S A R D :=
  { s with instances := s.instances.modify i f }

/-- A step of the service as the store's listeners see it: a commit is recorded, and announced
when it changed a live table; a database crash tells every listener `lost` at the new version. -/
def commits (s : State X S A R D) (l : Service.Label X A OE) (b : Service.State X S A R D) :
    State X S A R D :=
  if b.commits == s.base.commits then { s with base := b }
  else
    let cs := lv.committed s.base l
    { s with base := b, history := s.history ++ [b.db]
             announced := if cs.isEmpty then s.announced else s.announced ++ [(b.commits, cs)]
             instances := match l with
               | .dbCrash => s.instances.map fun k =>
                 { k.hears lv.machine (.lost (.ofCount b.commits)) with
                   heard := s.announced.length }
               | .start .. | .step .. | .crash .. | .restart _ | .late ..
               | .event .. | .tick _ => s.instances }

/-- A step of the service `before` as the subscribers see it: a fetch that ended is taken, and
one cut short is made again. -/
def delivers (before : Service.State X S A R D) (l : Service.Label X A OE) (s : State X S A R D) :
    State X S A R D :=
  match l with
  | .restart i =>
    -- A fetch may run on a different host from the subscriber's stream.
    let cut := before.tasks.filterMap fun r => if r.inst == i then lv.sub? r.start else none
    { s with clients := s.clients.mapIdx fun c k => if cut.contains c then k.cutFetch else k }
  | .dbCrash => { s with clients := s.clients.map Client.cutFetch }
  | _ =>
    match lv.fetched before l with
    | some (c, some r) => s.setClient c (·.take (lv.got r) r)
    | some (c, none) => s.setClient c ({ · with fetching := false, due := true })
    | none => s

def observe (s : State X S A R D) (l : Service.Label X A OE) (b : Service.State X S A R D) :
    State X S A R D :=
  lv.delivers s.base l (lv.commits s l b)

/-- The service's steps; a subscriber's fetch starts when it is due and none of its is out. -/
def baseSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  (lv.served.next s.base).filterMap fun (l, b) =>
    match l with
    | .start x .. =>
      match lv.sub? x with
      | some c =>
        if (s.clients[c]?).any (fun k => k.due && !k.fetching) then
          some (.base l, (lv.commits s l b).setClient c ({ · with due := false, fetching := true }))
        else none
      | none => some (.base l, lv.observe s l b)
    | .step .. | .crash .. | .restart _ | .dbCrash | .late .. | .event .. | .tick _ =>
      some (.base l, lv.observe s l b)

def instanceSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  s.instances.zipIdx.flatMap fun (k, i) =>
    (match s.announced[k.heard]? with
      | some (n, cs) =>
        [(.hear i, State.setInstance s i fun k =>
          { k.hears lv.machine (.commit (.ofCount n) cs) with heard := k.heard + 1 })]
        ++ (if 0 < s.faults.drops then
          [(.drop i, State.setInstance { s with faults := { s.faults with drops := s.faults.drops - 1 } } i
            ({ · with heard := k.heard + 1 }))]
        else [])
      | none => [])
    ++ (if k.marked then [(.flush i, State.setInstance s i (·.feed lv.machine .tick))] else [])
    ++ (if 0 < s.faults.rechecks && !k.machine.watches.isEmpty then
      [(.recheck i, State.setInstance { s with faults := { s.faults with rechecks := s.faults.rechecks - 1 } } i
        (·.feed lv.machine .recheck))]
    else [])
    ++ (if 0 < s.faults.losses then
      [(.lose i, State.setInstance { s with faults := { s.faults with losses := s.faults.losses - 1 } } i fun k =>
        { k.hears lv.machine (.lost (.ofCount s.base.commits)) with heard := s.announced.length })]
    else [])
    ++ (if 0 < s.faults.restarts then
      [(.restart i,
        { s with faults := { s.faults with restarts := s.faults.restarts - 1 }
                 instances := s.instances.set i
                   (Instance.start lv.machine s.base.commits s.announced.length k.nextConn)
                 clients := s.clients.mapIdx fun n c =>
                   if lv.instanceOf n == i && c.conn.isSome then c.dropped else c })]
    else [])

/-- A subscriber sends its instance the watch it shows, opening its stream if it has none. A
token that does not verify is dropped, and the route fetched again. -/
def watch (s : State X S A R D) (c : Nat) (k : Client R) : State X S A R D :=
  let i := lv.instanceOf c
  match k.token, k.conn with
  | none, none => State.setClient s c ({ · with unsent := false })
  | none, some conn =>
    State.setClient (State.setInstance s i (·.feed lv.machine (.unwatch conn 0))) c ({ · with unsent := false })
  | some token, conn? =>
    match Live.Shell.verifySubWatches lv.keys lv.now_s none (max lv.opts.token_max Live.subToken_max)
        [⟨0, token⟩] with
    | some [(id, w, _)] =>
      match conn? with
      | some conn =>
        State.setClient (State.setInstance s i (·.feed lv.machine (.watch conn id w.spans w.version))) c
          ({ · with unsent := false })
      | none =>
        let conn := ((s.instances[i]?).map (·.nextConn)).getD 0
        State.setClient
          (State.setInstance s i fun k =>
            (({ k with nextConn := conn + 1, pending := k.pending ++ [(conn, ({} : Live.Pending))] }.feed lv.machine
              (.opened conn (lv.client c))).feed lv.machine (.watch conn id w.spans w.version)))
          c ({ · with unsent := false, conn := some conn })
    | some _ | none => State.setClient s c ({ · with token := none, unsent := false, due := true })

/-- A subscriber's pull: the next event that waits for its stream. -/
def pull (s : State X S A R D) (c conn : Nat) : Option (State X S A R D) :=
  let i := lv.instanceOf c
  match ((s.instances[i]?).bind (·.pending.lookup conn)).bind (·.next) with
  | none => none
  | some ((event, _), rest) =>
    let full := event == "full"
    some (State.setClient
      (State.setInstance s i fun k =>
        { k with pending := if full then k.pending.filter (·.1 != conn)
                            else k.pending.map fun (c', p) => if c' == conn then (c', rest) else (c', p) })
      c (·.told event))

def clientSteps (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  s.clients.zipIdx.flatMap fun (k, c) =>
    (if k.unsent then [(.watch c, lv.watch s c k)] else [])
    ++ (match k.conn with
      | some conn =>
        ((lv.pull s c conn).map (Label.pull c, ·)).toList
        ++ (if 0 < s.faults.cuts then
          [(.cut c,
            State.setClient
              (State.setInstance { s with faults := { s.faults with cuts := s.faults.cuts - 1 } }
                (lv.instanceOf c) fun i =>
                  { i.feed lv.machine (.gone conn) with pending := i.pending.filter (·.1 != conn) })
              c (·.dropped))]
        else [])
      | none => [])

def next (s : State X S A R D) : List (Label X A OE × State X S A R D) :=
  lv.baseSteps s ++ lv.instanceSteps s ++ lv.clientSteps s

end Served

/-- The service with its live routes, as the checkers take it. -/
def model (lv : Served X S E Q A R D OE) : Machine (State X S A R D) (Label X A OE) where
  init := [lv.init]
  next := lv.next

/-- What a fair run owes: what the service's owes, and each instance hears and tells, each
subscriber sends its watch and pulls. Re-checks and faults are not owed. -/
inductive Due (X : Type) where
  | base (due : Service.Due X)
  | hear (instance_ : Nat)
  | flush (instance_ : Nat)
  | watch (sub : Nat)
  | pull (sub : Nat)
  deriving DecidableEq, Hashable, Repr

def fairness (lv : Served X S E Q A R D OE) : Fairness (State X S A R D) (Label X A OE) (Due X) where
  due s :=
    (((Service.fairness lv.served).due s.base).filter fun
        | .start x =>
          (lv.sub? x).all fun c => (s.clients[c]?).any fun k => k.due && !k.fetching
        | .run .. | .tick => true).map .base
      ++ s.instances.zipIdx.flatMap (fun (k, i) =>
        (if (s.announced[k.heard]?).isSome then [Due.hear i] else [])
          ++ (if k.marked then [Due.flush i] else []))
      ++ s.clients.zipIdx.flatMap fun (k, c) =>
        (if k.unsent then [Due.watch c] else [])
          ++ (match k.conn with
            | some conn => if (lv.pull s c conn).isSome then [Due.pull c] else []
            | none => [])
  takes
    | .base l, .base d => (Service.fairness lv.served).takes l d
    | .hear i, .hear j | .flush i, .flush j => i == j
    | .watch c, .watch d | .pull c, .pull d => c == d
    | .base _, .hear _ | .base _, .flush _ | .base _, .watch _ | .base _, .pull _
    | .hear _, .base _ | .hear _, .flush _ | .hear _, .watch _ | .hear _, .pull _
    | .flush _, .base _ | .flush _, .hear _ | .flush _, .watch _ | .flush _, .pull _
    | .watch _, .base _ | .watch _, .hear _ | .watch _, .flush _ | .watch _, .pull _
    | .pull _, .base _ | .pull _, .hear _ | .pull _, .flush _ | .pull _, .watch _
    | .recheck _, _ | .lose _, _ | .drop _, _ | .restart _, _ | .cut _, _ => false

/-! ## What a subscriber is promised -/

/-- What `x` answers when every query of its program reads `db` at version `n`: none for a
program that writes or calls outside. -/
def answerAt (app : Setup X S E Q A R D OE) (moment : Moment) (db : S) (n : Nat) :
    Program S E Q A R → Option R
  | .done result => some result
  | .query q k => answerAt app moment db n (k (said q db moment 0))
  | .watch q k =>
    answerAt app moment db n
      (k (watchSaid q db moment (.ofCount n) (app.reads q moment db n)))
  | .txn .. | .call .. | .offload .. => none

/-- The version a subscriber shows is one the store reached, and what it shows is what its
route answers on the database the store held then. -/
def Honest [BEq R] (lv : Served X S E Q A R D OE) (s : State X S A R D) : Bool :=
  (s.clients.zip lv.subs).all fun (k, x, _) =>
    k.shown.all fun (v, r) =>
      v == .ofCount (v.xmax - 1) && (s.history[v.xmax - 1]?).any fun db =>
        answerAt lv.served (lv.app.moment s.base) db (v.xmax - 1)
          (lv.app.runProgram s.base.now_ms x) == some r

/-- The spans a subscriber watches its route under. -/
def watching (lv : Served X S E Q A R D OE) (k : Client R) : Option (List Span) :=
  k.token.bind fun token =>
    (Live.Watch.ofTokenWithMax? lv.keys lv.now_s token none (max lv.opts.token_max Live.subToken_max)).map
      (·.spans)

/-- A commit announced that the version a subscriber shows did not see changed what its watch
reads. -/
def Behind (lv : Served X S E Q A R D OE) (s : State X S A R D) (c : Nat) : Bool :=
  (s.clients[c]?).any fun k =>
    k.shown.any fun (v, _) =>
      (watching lv k).any fun spans =>
        s.announced.any fun (n, cs) => !v.sees n && Change.touches cs spans

/-- A subscriber behind is in time shown an answer at a version that saw the commit, or stops
watching. -/
def catchesUp (lv : Served X S E Q A R D OE) (c : Nat) : LivenessProp (State X S A R D) where
  name := s!"subscriber {c} behind a commit is shown a version that saw it"
  p s := Behind lv s c
  q s := !Behind lv s c

end Model

end Lanes.Check.Service.Live
