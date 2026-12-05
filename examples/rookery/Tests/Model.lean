import Rookery.Domain
import Lanes.Check
import Lanes.Db.Check
import Lanes.Testing
/-!
# Model checks, the router, and rookery on PostgreSQL

The relay beside the store's model (`Lanes/Db/Model.lean`), with rookery's own transactions:
every order of a script's requests, each sent once those it waits for are answered, and in the
last scenario answers lost, a lost `COMMIT` taking effect late or never, and the process
restarting. Each claim is judged in every database the store may hold. Bounds are small enough
to reach: two accounts, one session, two failures, three posts kept, one follow, two posts a
window, timelines of two. Every `always` has `sometimes` witnesses beside it.

The model gives each call one fresh id of its own, its request's number (`Db.ownIds`): the
session a log-in numbered 3 opens is session 3, and the post of request 6 is post 6.

Then the router, without a socket (`Http.RouterLoopback`). Then, with `LANES_POSTGRES` set, rookery over HTTP on a real
PostgreSQL, killed and started again (`Rookery.Live`).
-/

namespace Rookery.Check

open Lanes Lanes.Db

def config : Config :=
  { maxAccounts := 2, maxSessions := 1, maxFailures := 2, maxPosts := 3, maxFollows := 1,
    maxPerWindow := 2, timelineMax := 2, window_s := 10, lockout_s := 10 }

def ann : Name := ⟨"ann", rfl⟩
def bob : Name := ⟨"bob", rfl⟩
def hi : Body := ⟨"hi", rfl⟩
def yo : Body := ⟨"yo", rfl⟩

/-- A request, numbered, and the requests whose answers it waits for. -/
abbrev Script := List (Nat × Ask × List Nat)

def at0 (r : Request) : Ask := { at_s := 0, request := r }

/-- The browser and the bot: the requests still to send, and what came back. -/
structure Client where
  toSend : Script
  answered : List (Nat × Response) := []
  failed : List Nat := []
  unknown : List Nat := []
  deriving DecidableEq, Hashable

instance : BEq Client := instBEqOfDecidableEq

def Client.ready (d : Client) (waits : List Nat) : Bool :=
  waits.all fun w => d.answered.any (·.1 == w) || d.failed.contains w || d.unknown.contains w

def client (script : Script) :
    Lanes.Model.Outside (Db.CheckIn Ask Response) (Db.CheckOut Ask Response) Client where
  init := { toSend := script }
  allow d
    | .request n a =>
      match d.toSend.find? (·.1 == n) with
      | some (_, a', waits) =>
        if a' == a && d.ready waits then some { d with toSend := d.toSend.filter (·.1 != n) } else none
      | none => none
    | .store _ => none
  observe d
    | .answered n r => { d with answered := d.answered ++ [(n, r)] }
    | .failed n => { d with failed := d.failed ++ [n] }
    | .unknown n => { d with unknown := d.unknown ++ [n] }
    | .call _ => d

abbrev D := Client × Db.State Ask Response

abbrev RIn := Db.CheckIn Ask Response
abbrev ROut := Db.CheckOut Ask Response

def world (script : Script) :=
  (client script).combine
    (Db.outside {} (handler config) (Db.Db.empty (schema config)) (Db.checkStorePort Ask Response)
      (Db.ownIds (handler config)))
    fun x => x matches .request ..

def samples (losses : Bool) (d : D) : List RIn :=
  d.1.toSend.map (fun (n, a, _) => .request n a)
    ++ Db.samples (handler config) (Db.checkStorePort Ask Response) losses losses d.2 (Db.ownIds (handler config))

structure W where
  world : Lanes.Model.Process.World Unit RIn ROut × D
  restarts : Nat := 0
  deriving DecidableEq, Hashable

instance : BEq W := instBEqOfDecidableEq

def modelOf (script : Script) (losses : Bool) (restarts : Nat) (mayReorder : Bool := false) :
    Check.Model W (Lanes.Model.Process.Event RIn ROut) :=
  let fcfg : Lanes.Model.Process.FaultConfig := { mayCrash := restarts > 0, mayReorder }
  let base := (Db.checkProcess Ask Response).withOutsideModel (world script) fcfg (samples losses)
  { init := base.init.map fun w => { world := w }
    next := fun fw =>
      (base.next fw.world).filterMap fun (ev, w') =>
        match ev with
        | .crash => if fw.restarts < restarts then some (ev, { world := w', restarts := fw.restarts + 1 }) else none
        | _ => some (ev, { fw with world := w' }) }

/-! ## The claims, in every database the store may hold -/

def rowsOf {α : Type} (t : TableOf α) (db : Db.Db) : List α := (db.rows t.table.name).filterMap t.ofRow

def everyDb (w : W) (p : Db.Db → Bool) : Bool := w.world.2.2.worlds.all fun world => p world.db

def someDb (w : W) (p : Db.Db → Bool) : Bool := w.world.2.2.worlds.any fun world => p world.db

/-- Every bound of `Config` holds. -/
def bounded (db : Db.Db) : Bool :=
  let ms := rowsOf members db
  let sessions := rowsOf (Auth.Rows.Sessions.table config.sessions) db
  let attempts := rowsOf (Auth.Rows.Failures.table config.failures) db
  ms.length ≤ config.maxAccounts && ms.all fun m =>
    ((rowsOf posts db).filter (·.author == m.name)).length ≤ config.maxPosts
      && ((rowsOf follows db).filter (·.follower == m.name)).length ≤ config.maxFollows
      && (rowsOf windows db).all (·.count.toInt ≤ config.maxPerWindow)
      && (sessions.filter (·.user == m.name)).length ≤ config.maxSessions
      && attempts.all (·.failures.toInt ≤ config.maxFailures)

/-- No two posts have one id, and no two sessions: a call's id is given to one row. -/
def freshIds (db : Db.Db) : Bool :=
  let ids := (rowsOf posts db).map (·.id)
  let sessions := (rowsOf (Auth.Rows.Sessions.table config.sessions) db).map (·.id)
  ids.eraseDups.length == ids.length && sessions.eraseDups.length == sessions.length

/-- A member's posts are only ever its own: each post's author is a member. -/
def authored (db : Db.Db) : Bool :=
  (rowsOf posts db).all fun p => (rowsOf members db).any (·.name == p.author)

/-- A member has at most one API change remembered. -/
def oneKey (db : Db.Db) : Bool :=
  (rowsOf members db).all fun m =>
    ((rowsOf keys.rows db).filter fun (k, _) => k.startsWith (m.name ++ "/")).length ≤ 1

/-- Every API change remembered is under the key of its member's last: so a member has at most
one (`oneKey`), and the search can say so, since `oneKey` alone does not survive a sign-up beside
another's key. -/
def lastKey (db : Db.Db) : Bool :=
  (rowsOf keys.rows db).all fun (k, _) => (rowsOf members db).any fun m => k == keyOf m.name m.lastSeq

/-- `bob`'s API change of a later `seq` is remembered and the first one's is not: what `oneKey`
and `lastKey` hold of is reached. -/
def replaced (db : Db.Db) : Bool :=
  (rowsOf members db).any fun m => m.name == bob.val && m.lastSeq > 1 &&
    (rowsOf keys.rows db).any (·.1 == keyOf m.name m.lastSeq) &&
    !(rowsOf keys.rows db).any (·.1 == keyOf m.name 1)

def answers (w : W) : List (Nat × Response) := w.world.2.1.answered

def replyOf (w : W) (n : Nat) : Option Reply := ((answers w).find? (·.1 == n)).map (·.2.reply)

def always : List (Check.Property W) :=
  [ .always "every bound of Config holds, in every database the store may hold" (everyDb · bounded),
    .always "no two posts have one id, and no two sessions" (everyDb · freshIds),
    .always "every post's author is a member" (everyDb · authored),
    .always "a member has at most one API change remembered" (everyDb · oneKey),
    .always "every API change remembered is its member's last" (everyDb · lastKey) ]

def check (script : Script) (claims : List (Check.Property W)) (losses := false) (restarts := 0) :=
  Check.search (modelOf script losses restarts) (always ++ claims) {}

/-! ## Scripts -/

def signUp (n : Name) (bot := false) : Ask := at0 (.signUp n "hash" bot)
def logIn (n : Name) (checked : Checked := .right "hash" none) (at_s : Int64 := 0) : Ask :=
  { at_s, request := .logIn n checked }
def wrong : Checked := .wrong (some "hash")
def web (n : Name) (session : Int64) (op : Action) (at_s : Int64 := 0) : Ask :=
  { at_s, request := .web n session op }
def api (n : Name) (seq : Int64) (op : Action) (token : Int64 := 1) : Ask :=
  at0 (.api n token seq op)

/-- Both sign up and log in (sessions 3 and 4); `bob` follows `ann`; `ann` posts twice (posts 6
and 7), deletes her first post; `bob` reads his timeline after the delete, and `ann`'s posts are
read; `bob` tries to delete `ann`'s second post. -/
def social : Script :=
  [ (1, signUp ann, []), (2, signUp bob, [1]), (3, logIn ann, [2]), (4, logIn bob, [3]),
    (5, web bob 4 (.follow ann), [4]), (6, web ann 3 (.post hi), [5]), (7, web ann 3 (.post yo), [6]),
    (8, web ann 3 (.delete 6), [7]), (9, web bob 4 .timeline, [8]), (10, at0 (.profile ann), [8]),
    (11, web bob 4 (.delete 7), [8]) ]

def feedIds (r : Option Reply) : List Int64 :=
  match r with
  | some (.feed ps) => ps.map (·.id)
  | _ => []

def socialClaims : List (Check.Property W) :=
  [ .always "a post deleted is in no read asked for after its delete was answered" fun w =>
      replyOf w 8 != some .deleted || (!(feedIds (replyOf w 9)).contains 6 && !(feedIds (replyOf w 10)).contains 6),
    .always "a member cannot delete another's post" fun w => replyOf w 11 != some .deleted,
    .sometimes "a timeline shows a post of another account" fun w => feedIds (replyOf w 9) == [7],
    .sometimes "a post is deleted" fun w => replyOf w 8 == some .deleted ]

/-- `bob`, a bot, gets a token and posts: once with `seq` 1, again with it, as a bot that retries;
an older `seq`; two more, the window full; another change with a used `seq`. -/
def bots : Script :=
  [ (1, signUp bob true, []), (2, logIn bob, [1]), (3, at0 (.newToken bob 2), [2]),
    (4, api bob 1 (.post hi), [3]), (5, api bob 1 (.post hi), [3]), (6, api bob 0 (.post yo), [4, 5]),
    (7, api bob 2 (.post yo), [4, 5]), (8, api bob 3 (.post yo), [7]), (9, api bob 3 (.follow ann), [8]),
    (10, api bob 4 .timeline (token := 2), [8]) ]

def botClaims : List (Check.Property W) :=
  [ .always "a change sent twice with one seq is acted on once" fun w =>
      everyDb w fun db => ((rowsOf posts db).filter (·.body == "hi")).length ≤ 1,
    .always "both are answered as the first was" fun w =>
      match replyOf w 4, replyOf w 5 with
      | some a, some b => a == b
      | _, _ => true,
    .always "an older seq is stale" fun w => (replyOf w 6).all (· == .stale),
    .always "another change with a used seq is refused" fun w => (replyOf w 9).all (· == .reused),
    .always "a token of another generation is refused" fun w => (replyOf w 10).all (· == .badToken),
    .sometimes "the window is full" fun w => replyOf w 8 == some .rateLimited,
    .sometimes "an API change is remembered under a later seq, the earlier one's forgotten" fun w =>
      someDb w replaced,
    .sometimes "a retry is answered as the first" fun w =>
      (replyOf w 4).isSome && replyOf w 4 == replyOf w 5 ]

/-- Two wrong passwords lock `ann`; the right one is refused while locked, and let in once the
lock's time has passed; a second log-in of `bob` closes his first session; a session is no key
to another account; a log-out ends a session. -/
def abuse : Script :=
  [ (1, signUp ann, []), (2, signUp bob, [1]), (3, logIn ann wrong, [2]), (4, logIn ann wrong, [3]),
    (5, logIn ann, [4]), (6, logIn ann (at_s := 20), [5]), (7, logIn bob, [6]), (8, logIn bob, [7]),
    (9, web bob 7 .timeline, [8]), (10, web ann 8 (.post hi), [8]), (11, web bob 8 .timeline, [9, 10]),
    (12, at0 (.logOut bob 8), [11]), (13, web bob 8 .timeline, [12]) ]

def abuseClaims : List (Check.Property W) :=
  [ .always "a locked account is refused, even the right password" fun w =>
      (replyOf w 5).all (· == .locked),
    .always "a log-in past maxSessions closes the oldest session" fun w =>
      replyOf w 8 == none || (replyOf w 9).all (· == .noSession),
    .always "a session is no key to another account" fun w => (replyOf w 10).all (· == .noSession),
    .always "a session closed is closed" fun w => (replyOf w 13).all (· == .noSession),
    .sometimes "a lock lifts after its time" fun w => replyOf w 6 == some (.loggedIn 6 20),
    .sometimes "a session is let in" fun w => (replyOf w 11).any fun | .feed _ => true | _ => false ]

/-- A post, its answer lost, sent again with its `seq`, while the process restarts. -/
def lost : Script :=
  [ (1, signUp bob true, []), (2, logIn bob, [1]), (3, at0 (.newToken bob 2), [2]),
    (4, api bob 1 (.post hi), [3]), (5, api bob 1 (.post hi), [4]) ]

def lostClaims : List (Check.Property W) :=
  [ .always "a change sent twice with one seq is acted on once, with lost answers and restarts" fun w =>
      everyDb w fun db => ((rowsOf posts db).filter (·.body == "hi")).length ≤ 1,
    .sometimes "an answer is lost" fun w => w.world.2.2.worlds.any fun world => !world.lost.isEmpty,
    .sometimes "the retry is answered as a post" fun w => (replyOf w 5).any fun | .posted _ => true | _ => false ]

/-- `ann` logs in, and her hash is stored again as `new`. Then a log-in checked against the first
hash, whose transaction aborts, and one checked against the new one. -/
def stale : Script :=
  [ (1, signUp ann, []), (2, logIn ann (.right "hash" (some "new")), [1]), (3, logIn ann, [2]),
    (4, logIn ann (.right "new" none), [2]) ]

def staleClaims : List (Check.Property W) :=
  [ .always "a log-in checked against a hash no longer stored opens no session" fun w =>
      replyOf w 3 == none
        && everyDb w fun db => !(rowsOf (Auth.Rows.Sessions.table config.sessions) db).any (·.id == 3),
    .sometimes "such a log-in is sent" fun w =>
      !w.world.2.1.toSend.any (·.1 == 3) && everyDb w fun db => (rowsOf members db).all (·.hash == "new"),
    .sometimes "a log-in checked against the hash stored is let in" fun w =>
      replyOf w 4 == some (.loggedIn 4 0) ]

/-- Combined multi-user, bot-retry, delete, and cross-account script exercised under reordering,
lost store answers, and restarts via `Check.dstWithRole`. -/
def combined : Script :=
  [ (1, signUp ann, []), (2, signUp bob true, [1]), (3, logIn ann, [2]), (4, logIn bob, [3]),
    (5, at0 (.newToken bob 4), [4]), (6, web bob 4 (.follow ann), [5]),
    (7, web ann 3 (.post hi), [6]), (8, web ann 3 (.post yo), [7]),
    (9, web ann 3 (.delete 7), [8]), (10, web bob 4 (.delete 8), [8]),
    (11, api bob 1 (.post hi), [5]), (12, api bob 1 (.post hi), [5]),
    (13, api bob 2 (.post yo), [11, 12]) ]

def combinedClaims : List (Check.Property W) :=
  [ .always "a member cannot delete another's post" fun w => replyOf w 10 != some .deleted,
    .always "a bot change sent twice with one seq is acted on once" fun w =>
      everyDb w fun db => ((rowsOf posts db).filter fun p => p.author == bob.val && p.body == "hi").length ≤ 1,
    .sometimes "an answer is lost" fun w => w.world.2.2.worlds.any (!·.lost.isEmpty),
    .sometimes "the process restarts" fun w => w.restarts > 0,
    .sometimes "a post is deleted" fun w => replyOf w 9 == some .deleted,
    .sometimes "a bot API key is replaced by a later seq" fun w => someDb w replaced ]

def dstCheck (runs : Nat := 120) :=
  Check.dstWithRole (modelOf combined true 2 (mayReorder := true))
    (always ++ combinedClaims)
    Lanes.Model.Process.Event.role
    { runs, maxSteps := 160, firstSeed := 0, swarm := true }

end Rookery.Check
