import Lanes

/-! # Rookery's configuration: the limits it keeps (`Config`), and what `rookery` reads from its
environment at start (`Setup`, read by `setup`). -/

namespace Rookery

open Lanes

/-- The limits rookery keeps. Each is in the unit its name ends with (`_s` seconds, `_bytes`
bytes), and a count has no suffix. The commands, the router and the invariants all read this
one record. -/
structure Config where
  /-- Accounts rookery holds at most: a sign-up past it is refused. -/
  maxAccounts : Nat := 1000
  /-- Sessions an account has open at most: a log-in past it closes the oldest. -/
  maxSessions : Nat := 4
  /-- Failed log-ins from one visitor in a window of `lockout_s` that lock it out of logging in
  for the rest of the window. It is an `Int64` because the failures table counts in one. -/
  maxFailures : Int64 := 5
  /-- Visitors the failures table holds at most. A visitor it holds no row of is refused a
  log-in while it is full, before its password is used, so that no guess goes uncounted; the
  prune of windows run out (`pruneFailures`) makes room again. -/
  maxVisitors : Nat := 10000
  /-- Posts an account may make in one window of `window_s`. -/
  maxPerWindow : Int64 := 10
  /-- Posts a page of a timeline or a profile shows. -/
  timelineMax : Nat := 50
  /-- How long a rate-limit window lasts. -/
  window_s : Nat := 60
  /-- How long a visitor's window of failed log-ins lasts from its first failure: `maxFailures`
  in it lock the visitor out until it ends. -/
  lockout_s : Nat := 300
  /-- How long a session lasts after it was last used. -/
  idle_s : Nat := 86400
  /-- How long a session lasts after its log-in, however it is used: its row's limit, its sealed
  cookie's expiry, and how long the browser keeps the cookie. -/
  session_s : Nat := 30 * 24 * 3600
  /-- How long an API token verifies after it was made. -/
  apiToken_s : Nat := 365 * 24 * 3600
  /-- The fewest characters a new password has. Only sign-up checks it, so raising it locks no
  member out. -/
  minPassword : Nat := 8
  /-- The largest request body a route reads. -/
  maxBody_bytes : Nat := 4096

/-- The sessions table's limits. -/
def Config.sessions (config : Config) : Auth.Rows.Sessions.Config :=
  { idle_s := config.idle_s, absolute_s := config.session_s }

/-- What `rookery` reads from its environment at start: the library's variables
(`App.envReader`: origin, port, database), each secret as given, the cost of a password hash and
the limits. Whether a secret it lacks may be made at start depends on the store chosen
(`Serve.prepare`). -/
structure Setup where
  /-- The library's variables: origin, listen address, database and live key. -/
  env : App.EnvConfig
  /-- `ROOKERY_KEY`, when given. -/
  key : Option Hmac.Key
  /-- `ROOKERY_PEPPER`, when given. -/
  pepper : Option Secret.Bytes
  /-- The cost of a password hash. -/
  cost : Argon2id
  /-- The limits. -/
  config : Config

/-- The Argon2id cost of `kib` KiB of memory at two passes, when the library accepts that much. -/
def argon2idOfKib? (kib : Nat) : Option Argon2id :=
  if h : 8 ≤ kib.toUInt32 ∧ kib.toUInt32 ≤ Argon2id.maxMem_kib ∧ kib < 2 ^ 32 then
    some { ops := 2, mem_kib := kib.toUInt32, mem_min := h.1, mem_max := h.2.1 }
  else none

/-- The cost of a password hash when none is given: 19 MiB at two passes, OWASP's minimum. -/
def defaultCost : Argon2id := { ops := 2, mem_kib := 19456 }

/-- An Argon2id cost, read as its memory in KiB. -/
instance : Environment.Value Argon2id :=
  .refine (fun s => s.toNat?.bind argon2idOfKib?) (toString ·.mem_kib.toNat)
    s!"a whole number from 8 to {Argon2id.maxMem_kib}"

open Environment in
/-- The reader of `Setup`: `rookery --env-example` lists its variables. -/
def setup : Reader Setup := do
  let env ← App.envReader .live
  let key ← key? "ROOKERY_KEY" (doc := "Signing key for sessions, API tokens and forms: at least 32 \
    bytes of text, required on SQLite and PostgreSQL. Changing it signs everyone out. On \
    PostgreSQL it also signs /_lanes/live tokens when LANES_LIVE_KEY is unset.")
  let pepper ← secretBytes? "ROOKERY_PEPPER" (doc := "Secret mixed into every password hash: at \
    least 32 bytes of text, required on SQLite and PostgreSQL. Changing it invalidates every \
    password, so it is not the signing key and is never rotated with it.")
  let cost ← get "ROOKERY_ARGON2_MEM_KIB" defaultCost
    (doc := s!"Argon2id memory for a password hash, in KiB: from 8 to {Argon2id.maxMem_kib}.")
  -- A count of posts fits the window's `Int64` column, and a window of no posts would refuse
  -- every post.
  let maxPerWindow ← get "ROOKERY_POSTS_PER_WINDOW" 10 (rules := [.within 1 (2 ^ 63 - 1)])
    (doc := "Posts an account may make in each minute.")
  let lockout_s ← get "ROOKERY_LOCKOUT_S" 300 (rules := [.atLeast 1])
    (doc := "Seconds of a visitor's window of failed log-ins, from its first: five in it lock the \
      visitor (a client address, an IPv6 one by its /64) out until it ends.")
  distinct [("ROOKERY_KEY", key.map (·.bytes)), ("ROOKERY_PEPPER", pepper.map (·.val))]
  return { env, key, pepper, cost, config := { maxPerWindow := Int64.ofNat maxPerWindow, lockout_s } }

end Rookery
