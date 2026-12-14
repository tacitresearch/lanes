import Rookery.Web

/-! # Serving rookery: what it reads from its environment (`Setup`), and `Web.router` on per-core loops -/

namespace Rookery.Serve

open Lanes Lanes.Http Lanes.Db

/-- What `rookery` reads from its environment at start, before the store is chosen: each secret
as the environment gives it. -/
structure Setup where
  env : App.EnvConfig
  key : Option Hmac.Key
  pepper : Option Secret.Bytes
  cost : Argon2id
  config : Config

/-- The secrets `rookery` starts with, by what its store does with what it holds. -/
inductive Secrets where
  /-- A store that keeps what it holds has the key its sessions are signed with and the pepper its
  password hashes are made under: with either made at start, a restart would end every session or
  every password. -/
  | kept (key : Hmac.Key) (pepper : Secret.Bytes)
  /-- The store in memory ends with the process, as a secret made at its start does. -/
  | lost (key : Option Hmac.Key) (pepper : Option Secret.Bytes)

/-- The secrets for the store chosen, or each one a store that keeps what it holds lacks. -/
def Setup.secrets (s : Setup) (choice : Db.Choice) : Except (List Environment.Problem) Secrets :=
  match choice, s.key, s.pepper with
  | .memory, key, pepper | .none, key, pepper => .ok (.lost key pepper)
  | .sqlite _, some key, some pepper | .postgres, some key, some pepper => .ok (.kept key pepper)
  | .sqlite _, key, pepper | .postgres, key, pepper =>
    let lacks (name : String) (given : Bool) : List Environment.Problem :=
      if given then [] else [{ name, why := .refused "not set, and a store that keeps what it holds needs it" }]
    .error (lacks "ROOKERY_KEY" key.isSome ++ lacks "ROOKERY_PEPPER" pepper.isSome)

/-- The Argon2id cost of `kib` KiB of memory, at two passes; `setup`'s rule keeps `kib` from 8 to
`Argon2id.maxMem_kib`, and a value outside, which it never reads, is the default's. -/
def costOf (kib : Nat) : Argon2id :=
  if h : 8 ≤ kib.toUInt32 ∧ kib.toUInt32 ≤ Argon2id.maxMem_kib ∧ kib < 2 ^ 32 then
    { ops := 2, mem_kib := kib.toUInt32, mem_min := h.1, mem_max := h.2.1 }
  else { ops := 2, mem_kib := 19456 }

open Environment in
/-- The reader of `Setup`: `describe setup` lists the variables. -/
def setup : Reader Setup := do
  let base ← App.envReader RookeryDb.schema
  let origin ← opt "ROOKERY_ORIGIN" (doc := "The origin pages are served from (else LANES_ORIGIN).")
  let key ← key? "ROOKERY_KEY" (doc := "Signing key for sessions, API tokens and forms: at least 32 \
    bytes of text, required on SQLite and PostgreSQL. Changing it signs everyone out.")
  let pepper ← secretBytes? "ROOKERY_PEPPER" (doc := "Secret mixed into every password hash: at \
    least 32 bytes of text, required on SQLite and PostgreSQL. Changing it invalidates every \
    password, so it is not the signing key and is never rotated with it.")
  let mem_kib ← get "ROOKERY_ARGON2_MEM_KIB" 19456 (rules := [.within 8 Argon2id.maxMem_kib.toNat])
    (doc := "Argon2id memory for a password hash, in KiB.")
  -- A count of posts fits the column.
  let maxPerWindow ← get "ROOKERY_POSTS_PER_WINDOW" 10 (rules := [.atMost (2 ^ 63 - 1)])
    (doc := "Posts an account may make in each minute.")
  let lockout_s ← get "ROOKERY_LOCKOUT_S" 300 (rules := [.atLeast 1])
    (doc := "Seconds an account is locked after too many wrong passwords.")
  distinct [("ROOKERY_KEY", key.map (·.bytes)), ("ROOKERY_PEPPER", pepper.map (·.val))]
  return { env := { base with origin := origin.orElse fun _ => base.origin }
           key, pepper
           cost := costOf mem_kib
           config := { maxPerWindow := Int64.ofNat maxPerWindow, lockout_s } }

def routerOptions (config : Config) (s : Web.Settings) (base : Http.RouterOptions := {}) :
    Http.RouterOptions :=
  { base with
    live :=
      { base.live with
        keys := if base.live.keys.isEmpty then s.keys.current :: s.keys.previous else base.live.keys
        origin := base.live.origin.orElse fun _ => some s.origin
        cookieSecure := base.live.cookieSecure || s.secure
        sessionOf := fun req =>
          ((Web.browserAuth config s).extract req).bind (·.sessionKey?) } }

end Rookery.Serve
