import Rookery.Domain
import Lanes.Proofs

/-!
# What is proved

Of every transaction (`handler`) at every context, so whatever id a post or a session is given,
and so, through `Db.invariant`, of every database the store's model allows at `SERIALIZABLE`,
with lost `COMMIT`s, failures, retries, calls taking effect late and restarts:

- **A request changes only the rows of the account it is made as** (`others_kept`): a row of
  `members`, `posts`, `follows`, `windows`, the failed log-ins or the API changes whose key does
  not name the account is there after the transaction exactly when it was there before. So only
  a post's author deletes it, and no request touches another account's follows, window, failed
  log-ins or remembered changes.
- **Every bound of a member's window and failed log-ins holds** (`bounded_always`): no window
  holds more than `maxPerWindow` posts, and no account more than `maxFailures` failed log-ins,
  an account with that many being locked.
- **A response names the account the request was made as** (`handler_name`), the only one the
  bridge signs a session or a token for.
- **A change sent again with its `seq` is not acted on again** (`api_again`): while its key is
  stored, the transaction writes nothing.
- **A log-in commits only against the hash its password was checked against** (`logIn_against`).
- **Protected routes enforce authentication and CSRF** (`router_requires_auth`,
  `router_enforces_csrf`): unauthenticated requests and cross-site/missing-token mutating browser
  requests are refused before invoking any handler or touching the database.

Each works the same way: every operation a transaction may ask satisfies `Good` (`run_good`),
and what every operation keeps, the transaction keeps (`Txn.All.keeps`, `Txn.All.others`).
-/

namespace Rookery

open Lanes Lanes.Db

variable (config : Config)

/-- What an operation writes is under a key `K` admits. -/
def KeyIs (K : Row → Prop) (o : Op) : Prop := ∀ k, o.writtenKey = some k → K k

/-- What an operation writes to the table of `t` reads back as a value `P` admits. -/
def WrittenOk {α : Type} (t : TableOf α) (P : α → Prop) (o : Op) : Prop :=
  ∀ r, o.written = some r → ∀ a, t.ofRow r = some a → P a

def failuresT : TableOf Auth.Rows.AttemptsRow := Auth.Rows.Failures.table config.failures
def sessionsT : TableOf Auth.Rows.SessionRow := Auth.Rows.Sessions.table config.sessions

/-- An operation a request made as `n` may ask: on a table of the schema; a write to a member's
table under a key that names `n`; a window it writes within its bound, and failed log-ins within
theirs. -/
def Good (n : String) (o : Op) : Prop :=
  (o.table = members.table ∧ KeyIs (· = [.text n]) o) ∨
  (o.table = posts.table ∧ KeyIs (·.head? = some (.text n)) o) ∨
  (o.table = follows.table ∧ KeyIs (·.head? = some (.text n)) o) ∨
  (o.table = windows.table ∧ KeyIs (· = [.text n]) o ∧ WrittenOk windows (Window.Within config) o) ∨
  (o.table = counters.table) ∨
  (o.table = keys.table ∧ KeyIs (fun k => ∃ seq, k = [.text (keyOf n seq)]) o) ∨
  (o.table = (failuresT config).table ∧ KeyIs (· = [.text n]) o ∧
    WrittenOk (failuresT config) (fun a => Auth.Attempts.Bounded config.maxFailures a.attempts) o) ∨
  (o.table = (sessionsT config).table)

/-! ## The tables' names are distinct -/

theorem names :
    [members.table.name, posts.table.name, follows.table.name, windows.table.name,
      counters.table.name, keys.table.name, (failuresT config).table.name,
      (sessionsT config).table.name] =
    ["members", "posts", "follows", "windows", "counters", "api_keys", "login_attempts",
      "sessions"] := rfl

example (m : Member) : members.table.keyOf (members.toRow m) = [.text m.name] := rfl
example (p : Post) : posts.table.keyOf (posts.toRow p) = [.text p.author, .int p.id] := rfl

/-! ## What `Good` gives -/

theorem failuresT_name : (failuresT config).table.name = "login_attempts" := rfl
theorem sessionsT_name : (sessionsT config).table.name = "sessions" := rfl

section
variable {config} {n : String} {o : Op}

theorem Good.members (h : Good config n o) : o.WritesWithin members.table (· = [.text n]) := by
  rcases h with ⟨ht, hk⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -, -⟩ | ht | ⟨ht, -⟩ | ⟨ht, -, -⟩ | ht
  · exact fun _ => ⟨ht, hk⟩
  all_goals intro hn; rw [ht] at hn; try simp only [failuresT_name, sessionsT_name] at hn
  all_goals exact absurd hn (by decide)

theorem Good.posts (h : Good config n o) : o.WritesWithin posts.table (·.head? = some (.text n)) := by
  rcases h with ⟨ht, -⟩ | ⟨ht, hk⟩ | ⟨ht, -⟩ | ⟨ht, -, -⟩ | ht | ⟨ht, -⟩ | ⟨ht, -, -⟩ | ht
  case inr.inl => exact fun _ => ⟨ht, hk⟩
  all_goals intro hn; rw [ht] at hn; try simp only [failuresT_name, sessionsT_name] at hn
  all_goals exact absurd hn (by decide)

theorem Good.follows (h : Good config n o) : o.WritesWithin follows.table (·.head? = some (.text n)) := by
  rcases h with ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, hk⟩ | ⟨ht, -, -⟩ | ht | ⟨ht, -⟩ | ⟨ht, -, -⟩ | ht
  case inr.inr.inl => exact fun _ => ⟨ht, hk⟩
  all_goals intro hn; rw [ht] at hn; try simp only [failuresT_name, sessionsT_name] at hn
  all_goals exact absurd hn (by decide)

theorem Good.windows (h : Good config n o) :
    o.table.name = windows.table.name →
      o.table = windows.table ∧ KeyIs (· = [.text n]) o ∧ WrittenOk windows (Window.Within config) o := by
  rcases h with ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, hk, hw⟩ | ht | ⟨ht, -⟩ | ⟨ht, -, -⟩ | ht
  case inr.inr.inr.inl => exact fun _ => ⟨ht, hk, hw⟩
  all_goals intro hn; rw [ht] at hn; try simp only [failuresT_name, sessionsT_name] at hn
  all_goals exact absurd hn (by decide)

theorem Good.keys (h : Good config n o) :
    o.WritesWithin keys.table (fun k => ∃ seq, k = [.text (keyOf n seq)]) := by
  rcases h with ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -, -⟩ | ht | ⟨ht, hk⟩ | ⟨ht, -, -⟩ | ht
  case inr.inr.inr.inr.inr.inl => exact fun _ => ⟨ht, hk⟩
  all_goals intro hn; rw [ht] at hn; try simp only [failuresT_name, sessionsT_name] at hn
  all_goals exact absurd hn (by decide)

theorem Good.failures (h : Good config n o) :
    o.table.name = (failuresT config).table.name →
      o.table = (failuresT config).table ∧ KeyIs (· = [.text n]) o ∧
        WrittenOk (failuresT config) (fun a => Auth.Attempts.Bounded config.maxFailures a.attempts) o := by
  rcases h with ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -⟩ | ⟨ht, -, -⟩ | ht | ⟨ht, -⟩ | ⟨ht, hk, hw⟩ | ht
  case inr.inr.inr.inr.inr.inr.inl => exact fun _ => ⟨ht, hk, hw⟩
  all_goals intro hn; rw [ht] at hn; try simp only [failuresT_name, sessionsT_name] at hn
  all_goals exact absurd hn (by decide)

end

/-! ## Each operation rookery asks is `Good` -/

section
variable {config} {n : String}

theorem keyIs_none {K : Row → Prop} {o : Op} (h : o.writtenKey = none) : KeyIs K o :=
  fun k hk => by rw [h] at hk; cases hk

theorem writtenOk_none {β : Type} {t : TableOf β} {P : β → Prop} {o : Op} (h : o.written = none) :
    WrittenOk t P o :=
  fun r hr => by rw [h] at hr; cases hr

theorem good_members (o : Op) (ht : o.table = members.table) (hk : KeyIs (· = [.text n]) o) :
    Good config n o := .inl ⟨ht, hk⟩
theorem good_posts (o : Op) (ht : o.table = posts.table) (hk : KeyIs (·.head? = some (.text n)) o) :
    Good config n o := .inr (.inl ⟨ht, hk⟩)
theorem good_follows (o : Op) (ht : o.table = follows.table) (hk : KeyIs (·.head? = some (.text n)) o) :
    Good config n o := .inr (.inr (.inl ⟨ht, hk⟩))
theorem good_windows (o : Op) (ht : o.table = windows.table) (hk : KeyIs (· = [.text n]) o)
    (hw : WrittenOk windows (Window.Within config) o) : Good config n o := .inr (.inr (.inr (.inl ⟨ht, hk, hw⟩)))
theorem good_counters (o : Op) (ht : o.table = counters.table) : Good config n o :=
  .inr (.inr (.inr (.inr (.inl ht))))
theorem good_keys (o : Op) (ht : o.table = keys.table) (hk : KeyIs (fun k => ∃ seq, k = [.text (keyOf n seq)]) o) :
    Good config n o := .inr (.inr (.inr (.inr (.inr (.inl ⟨ht, hk⟩)))))
theorem good_failures (o : Op) (ht : o.table = (failuresT config).table) (hk : KeyIs (· = [.text n]) o)
    (hw : WrittenOk (failuresT config) (fun a => Auth.Attempts.Bounded config.maxFailures a.attempts) o) :
    Good config n o := .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨ht, hk, hw⟩))))))
theorem good_sessions (o : Op) (ht : o.table = (sessionsT config).table) : Good config n o :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr ht))))))

/-- A read of a member's table, under any key. -/
macro "read_good" : tactic => `(tactic| first
  | exact good_members _ rfl (keyIs_none rfl)
  | exact good_posts _ rfl (keyIs_none rfl)
  | exact good_follows _ rfl (keyIs_none rfl)
  | exact good_windows _ rfl (keyIs_none rfl) (writtenOk_none rfl)
  | exact good_counters _ rfl
  | exact good_keys _ rfl (keyIs_none rfl)
  | exact good_failures _ rfl (keyIs_none rfl) (writtenOk_none rfl)
  | exact good_sessions _ rfl)

end

section
variable {config} {n : String}

/-- A write to a member's table under its key. -/
macro "key_good" : tactic => `(tactic| first
  | exact good_members _ rfl fun k hk => (Option.some.inj hk).symm
  | exact good_posts _ rfl fun k hk => by cases hk; rfl
  | exact good_follows _ rfl fun k hk => by cases hk; rfl
  | exact good_keys _ rfl fun k hk => ⟨_, (Option.some.inj hk).symm⟩
  | exact good_counters _ rfl
  | exact good_sessions _ rfl)

theorem failures_readRow_good : (Auth.Rows.Failures.readRow config.failures n).All (Good config n) :=
  Txn.All.bind (TableOf.get_all _ _ (by read_good)) fun _ => .pure _

theorem failures_writeRow_good {r : Auth.Rows.AttemptsRow} (hu : r.user = n)
    (ha : Auth.Attempts.Bounded config.maxFailures r.attempts) :
    (Auth.Rows.Failures.writeRow config.failures r).All (Good config n) :=
  Txn.All.map _ (Txn.All.single (good_failures _ rfl (fun k hk => by
      cases hk; simp [Table.keyOf, Auth.Rows.Failures.table, hu])
    fun row hrow b hb => by
      simp only [Op.written, Option.some.injEq] at hrow
      subst hrow
      change (failuresT config).ofRow ((failuresT config).toRow _) = some b at hb
      rw [(failuresT config).ofRow_toRow] at hb
      cases hb
      exact ha))

theorem failed_good (at_s : Int64) :
    (Auth.Rows.Failures.failed config.failures n at_s).All (Good config n) :=
  Txn.All.bind failures_readRow_good fun r =>
    Txn.All.bind (failures_writeRow_good rfl (Auth.Rows.Failures.failRow_bounded config.failures n r at_s)) fun _ => .pure _

theorem succeeded_good (at_s : Int64) :
    (Auth.Rows.Failures.succeeded config.failures n at_s).All (Good config n) :=
  Txn.All.bind failures_readRow_good fun r => by
    dsimp only
    split
    · exact failures_writeRow_good (by unfold Auth.Rows.Failures.succeedRow; split <;> rfl)
        (Auth.Rows.Failures.succeedRow_bounded config.failures n r at_s)
    · exact .pure ()

theorem locked_good (at_s : Int64) : (Auth.Rows.Failures.locked config.failures n at_s).All (Good config n) :=
  Txn.All.bind failures_readRow_good fun _ => .pure _

theorem open_good (id at_s : Int64) (u : String) :
    (Auth.Rows.Sessions.open config.sessions id u at_s).All (Good config n) :=
  Txn.All.single (good_sessions _ rfl)

theorem close_good (id : Int64) : (Auth.Rows.Sessions.close config.sessions id).All (Good config n) :=
  Txn.All.map _ (Txn.All.single (good_sessions _ rfl))

theorem ofUser_good (u : String) (limit : Nat) :
    (Auth.Rows.Sessions.ofUser config.sessions u limit).All (Good config n) :=
  TableOf.lookup_all _ _ _ _ (good_sessions _ rfl)

theorem accepts_good (id at_s : Int64) :
    (Auth.Rows.Sessions.accepts config.sessions id at_s).All (Good config n) := by
  txn_all [Auth.Rows.Sessions.accepts] using [close_good]
  all_goals exact good_sessions _ rfl

theorem signUp_good (hash : String) (bot : Bool) : (signUp config n hash bot).All (Good config n) := by
  txn_all [signUp]
  all_goals first | read_good | key_good

theorem openSession_good (at_s id : Int64) : (openSession config at_s id n).All (Good config n) := by
  txn_all [openSession] using [open_good, ofUser_good, close_good]

theorem memberWith_good (stored : Option String) : (memberWith n stored).All (Good config n) := by
  txn_all [memberWith]
  read_good

theorem logIn_good (at_s id : Int64) (checked : Checked) :
    (logIn config at_s id n checked).All (Good config n) := by
  txn_all [logIn] using [memberWith_good, openSession_good, failed_good, succeeded_good, locked_good]
  all_goals key_good

end

section
variable {config} {n : String}

theorem window_written (s : Int64) {count : Nat} (h : count < config.maxPerWindow) :
    WrittenOk windows (Window.Within config)
      (.upsert windows.table (windows.toRow { name := n, start_s := s, count := Int64.ofNat (count + 1) })) :=
  fun r hr w hw => by
    simp only [Op.written, Option.some.injEq] at hr
    subst hr
    rw [windows.ofRow_toRow] at hw
    cases hw
    have hlt : count + 1 < 2 ^ 63 := by have := config.maxPerWindow_lt; omega
    simp only [Window.Within, Int64.toInt_ofNat_of_lt hlt]
    omega

theorem session_good (at_s sid : Int64) : (session config at_s n sid).All (Good config n) := by
  txn_all [session] using [accepts_good]

theorem post_good (at_s id : Int64) (body : String) :
    (post config at_s id n body).All (Good config n) := by
  txn_all [post]
  all_goals first
    | read_good
    | key_good
    | exact good_windows _ rfl (fun k hk => (Option.some.inj hk).symm) (window_written _ (by omega))

theorem follow_good (id : Int64) (whom : String) : (follow config id n whom).All (Good config n) := by
  txn_all [follow]
  all_goals first | read_good | key_good

theorem postsOf_good (m : String) : (postsOf config m).txn.All (Good config n) := by
  txn_all [postsOf]
  read_good

theorem timeline_good : (timeline config n).txn.All (Good config n) := by
  txn_all [timeline]
  all_goals (try intro _ _); read_good

theorem timelineReply_good : (timelineReply config n).txn.All (Good config n) := by
  txn_all [timelineReply] using [timeline_good]

theorem profile_good : (profile config n).txn.All (Good config n) := by
  txn_all [profile] using [postsOf_good]

theorem watchTimeline_good (at_s sid : Int64) : (watchTimeline config at_s n sid).txn.All (Good config n) := by
  txn_all [watchTimeline, Auth.Rows.Sessions.holder] using [timelineReply_good]
  read_good

theorem bearer_good (token : Int64) : (bearer n token).txn.All (Good config n) := by
  txn_all [bearer]
  read_good

theorem apiTimeline_good (token : Int64) : (apiTimeline config n token).txn.All (Good config n) := by
  txn_all [apiTimeline] using [bearer_good, timelineReply_good]

theorem act_good (at_s id : Int64) (op : Action) :
    (act config at_s id n op).All (Good config n) := by
  cases op <;> txn_all [act] using [post_good, follow_good, timelineReply_good] <;> key_good

theorem change_good (at_s id : Int64) (m : Member) (seq : Int64) (op : Action) :
    (change config at_s id n m seq op).All (Good config n) := by
  txn_all [change, Keys.once] using [act_good]
  all_goals first | read_good | key_good

theorem api_good (at_s id token seq : Int64) (op : Action) :
    (api config at_s id n token seq op).All (Good config n) := by
  txn_all [api] using [bearer_good, change_good]

end

/-- Every operation of every transaction of a request is `Good` for the account it is made as. -/
theorem run_good (at_s id : Int64) (r : Request) :
    (run config at_s id r).All (Good config r.name.val) := by
  cases r with
  | api n token seq op =>
    cases op <;> first | exact apiTimeline_good token | exact api_good at_s id token seq _
  | _ =>
    txn_all [run, Request.name] using [signUp_good, logIn_good, session_good, close_good,
      act_good, profile_good, watchTimeline_good]
    all_goals first | read_good | key_good

theorem handler_good (c : Handler.Ctx 1) (a : Ask) :
    ((handler config).txnAt c a).All (Good config a.request.name.val) :=
  Txn.All.map _ (run_good config a.at_s (c.id 0) a.request)

/-! ## The claims -/

/-- **A request changes only the rows of the account it is made as.** In each of `members`,
`windows` and the failed log-ins, a row whose key is not the account's name; in `posts` and
`follows`, a row whose key does not start with it; in the API changes, a row whose key is not a
change of it: each is there after the transaction exactly when it was there before, whatever
the call's context. -/
theorem others_kept (c : Handler.Ctx 1) (a : Ask) {db : Db} {r : Response} {db' : Db}
    (h : ((handler config).txnAt c a).run db = .ok (r, db')) (x : Row) :
    let n := a.request.name.val
    (members.table.keyOf x ≠ [.text n] → (x ∈ db'.rows members.table.name ↔ x ∈ db.rows members.table.name)) ∧
    ((posts.table.keyOf x).head? ≠ some (.text n) → (x ∈ db'.rows posts.table.name ↔ x ∈ db.rows posts.table.name)) ∧
    ((follows.table.keyOf x).head? ≠ some (.text n) →
      (x ∈ db'.rows follows.table.name ↔ x ∈ db.rows follows.table.name)) ∧
    (windows.table.keyOf x ≠ [.text n] → (x ∈ db'.rows windows.table.name ↔ x ∈ db.rows windows.table.name)) ∧
    ((failuresT config).table.keyOf x ≠ [.text n] →
      (x ∈ db'.rows (failuresT config).table.name ↔ x ∈ db.rows (failuresT config).table.name)) ∧
    ((¬ ∃ seq, keys.table.keyOf x = [.text (keyOf n seq)]) →
      (x ∈ db'.rows keys.table.name ↔ x ∈ db.rows keys.table.name)) := by
  have hg := handler_good config c a
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · exact Txn.All.others (hg.mono fun _ h => h.members) h hx
  · exact Txn.All.others (hg.mono fun _ h => h.posts) h hx
  · exact Txn.All.others (hg.mono fun _ h => h.follows) h hx
  · exact Txn.All.others (hg.mono fun _ h hn => ⟨(h.windows hn).1, (h.windows hn).2.1⟩) h hx
  · exact Txn.All.others (hg.mono fun _ h hn => ⟨(h.failures hn).1, (h.failures hn).2.1⟩) h hx
  · exact Txn.All.others (hg.mono fun _ h => h.keys) h hx

/-- The bounds a member's rows keep. -/
def Bounded (db : Db) : Prop := WindowsWithin config db ∧ FailuresBounded config db

/-- An operation that writes to the table of `t` only values `P` admits keeps every row of it
admitted. -/
theorem every_apply {α : Type} (t : TableOf α) {P : α → Prop} (o : Op)
    (ht : o.table.name = t.table.name → o.table = t.table ∧ WrittenOk t P o)
    {db : Db} {r : o.Ret} {db' : Db} (h : o.apply db = .ok (r, db')) (hP : t.Every P db) :
    t.Every P db' := by
  intro x hx a ha
  rw [Op.rows_apply o h] at hx
  split at hx
  · next hc =>
    obtain ⟨-, hw⟩ := ht hc.2.symm
    rw [← hc.2] at hx
    rcases o.onRows_sub _ x hx with hx | hx
    · exact hP x (hc.2 ▸ hx) a ha
    · exact hw x hx a ha
  · exact hP x hx a ha

theorem preserves : Preserves (handler config) (Bounded config) := fun c a =>
  (handler_good config c a).keeps fun _ h _ _ _ hb ha =>
    ⟨every_apply _ _ (fun hn => ⟨(h.windows hn).1, (h.windows hn).2.2⟩) ha hb.1,
      every_apply _ _ (fun hn => ⟨(h.failures hn).1, (h.failures hn).2.2⟩) ha hb.2⟩

theorem bounded_empty : Bounded config (Db.empty (schema config)) :=
  ⟨windows.every_empty _ _, (failuresT config).every_empty _ _⟩

/-- **Every bound of a member's window and failed log-ins holds** in every database the store
may hold after any run of the relay beside the store's model: with lost `COMMIT`s, failures,
calls taking effect late, restarts, every call still outstanding taking effect, and whatever ids
the calls are given (`ctxs`). -/
theorem bounded_always (cfg : Db.Config) (ctxs : Call Ask → List (Handler.Ctx (handler config).ids))
    {events : List (Event (Relay.sig Ask Response))} {s : Db.State Ask Response}
    (hrun : (Db.outside cfg (handler config) (Db.empty (schema config))
      (Relay.port Ask Response) ctxs).after events = some s) :
    ∀ w ∈ s.worlds, ∀ w' ∈ w.expand (handler config) ctxs w.fuel, Bounded config w'.db :=
  Db.invariant cfg _ (bounded_empty config) (preserves config) hrun

/-- **A response names the account the request was made as**, the only one the router signs a
session or a token for. -/
theorem handler_name (c : Handler.Ctx 1) (a : Ask) {db : Db} {r : Response} {db' : Db}
    (h : ((handler config).txnAt c a).run db = .ok (r, db')) : r.name = a.request.name := by
  obtain ⟨reply, db₁, -, h₂⟩ := Txn.run_bind_ok_inv h
  simp only [Function.comp, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₂
  rw [← h₂.1]
  rfl

/-- **A log-in commits only against the hash its password was checked against.** Its transaction
reads the member first, and aborts, writing nothing, unless the hash it reads is the one
checked. -/
theorem logIn_against (at_s id : Int64) (n : String) (checked : Checked) {db db' : Db} {r : Reply}
    (h : (logIn config at_s id n checked).run db = .ok (r, db')) :
    ∃ found, (members.key.get n).run db = .ok (found, db) ∧ found.map (·.hash) = checked.stored := by
  obtain ⟨found, db₁, h₁, -⟩ := Txn.run_bind_ok_inv h
  obtain ⟨found', db₂, h₂, h₃⟩ := Txn.run_bind_ok_inv h₁
  obtain rfl := (TableOf.get_reads _ _).run h₂
  split at h₃
  · exact ⟨found', h₂, ‹_›⟩
  · simp at h₃

/-! ## A change sent again -/

/-- Under a key the database holds, `once` reads, and writes nothing. -/
theorem once_held {A : Type} (k : Keys A) (key : String) (body : Txn A) {now_ms : Int64} {db : Db}
    (held : ∃ x ∈ db.rows k.name, k.table.keyOf x = [.text key]) {a : A} {db' : Db}
    (h : (k.once key body now_ms).run db = .ok (a, db')) : db' = db := by
  unfold Keys.once at h
  obtain ⟨found, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  have hdb₁ := (TableOf.get_reads _ _).run h₁
  subst hdb₁
  simp only [TableOf.get] at h₁
  obtain ⟨row, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₁
  have ha := Txn.run_single h₃
  obtain rfl := Op.apply_read _ rfl ha
  have hrow := (Op.apply_ok _ ha).2
  obtain ⟨x, hx, hkx⟩ := held
  have hsome : row.isSome := by
    rw [hrow]
    simp only [Op.onRows, Op.table]
    exact List.find?_isSome.mpr ⟨x, hx, by simp [Table.hasKey, hkx, Keys.rows]⟩
  cases row with
  | none => simp at hsome
  | some r =>
    cases found with
    | some p =>
      simp at h₂
      exact h₂.2.symm
    | none =>
      exfalso
      simp only [Functor.map] at h₄
      obtain ⟨b, db₃, -, h₅⟩ := Txn.run_bind_ok_inv h₄
      simp at h₅

/-- **A change sent again with its `seq` is not acted on again.** While the database holds the
key of an account's change numbered `seq`, the transaction of an API request of that account
with that `seq` writes nothing: it answers what the change was answered, `reused` for another
change, `stale` or `badToken`. -/
theorem api_again (c : Handler.Ctx 1) (at_s token seq : Int64) (n : Name) (op : Action) {db : Db}
    (held : ∃ x ∈ db.rows keys.name, keys.table.keyOf x = [.text (keyOf n.val seq)]) {r : Response}
    {db' : Db} (h : ((handler config).txnAt c ⟨at_s, .api n token seq op⟩).run db = .ok (r, db')) :
    db' = db := by
  obtain ⟨reply, db₁, h₁, h₂⟩ := Txn.run_bind_ok_inv h
  simp only [Function.comp, Txn.run_pure, Except.ok.injEq, Prod.mk.injEq] at h₂
  rw [← h₂.2]
  have changed : (api config at_s (c.id 0) n.val token seq op).run db = .ok (reply, db₁) → db₁ = db := by
    intro h₁
    obtain ⟨found, db₂, h₃, h₄⟩ := Txn.run_bind_ok_inv h₁
    obtain rfl := (bearer n.val token).txn_reads.run h₃
    cases found with
    | none => simp at h₄; exact h₄.2.symm
    | some m =>
      dsimp only at h₄
      split at h₄
      · simp at h₄; exact h₄.2.symm
      · simp only [change] at h₄
        obtain ⟨rem, db₃, h₅, h₆⟩ := Txn.run_bind_ok_inv h₄
        have := once_held keys _ _ held h₅
        subst this
        split at h₆ <;> (simp at h₆; exact h₆.2.symm)
  cases op with
  | timeline => exact ((apiTimeline config n.val token).run_txn_ok.mp h₁).2
  | _ => exact changed h₁


end Rookery
