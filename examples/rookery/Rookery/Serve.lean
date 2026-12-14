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

/-- The Argon2id cost of `text` KiB of memory, at two passes. -/
def costOfText (text : String) : Except String Argon2id :=
  match text.toNat? with
  | some n =>
    if h : 8 ≤ n.toUInt32 ∧ n.toUInt32 ≤ Argon2id.maxMem_kib ∧ n < 2 ^ 32 then
      .ok { ops := 2, mem_kib := n.toUInt32, mem_min := h.1, mem_max := h.2.1 }
    else .error s!"not from 8 to {Argon2id.maxMem_kib}"
  | none => .error "not a whole number"

/-- A count of posts: a whole number that fits the column. -/
def postsOfText (text : String) : Except String Int64 :=
  match text.toNat? with
  | some n => if n < 2 ^ 63 then .ok (Int64.ofNat n) else .error "not below 2^63"
  | none => .error "not a whole number"

/-- The fewest seconds a lockout may last: a lockout shorter than this would barely slow a guesser,
and one of `0` would switch it off. -/
def lockout_min_s : Nat := 60

/-- Seconds an account is locked: a whole number, at least `lockout_min_s`. -/
def lockoutOfText (text : String) : Except String Nat :=
  match text.toNat? with
  | some n => if lockout_min_s ≤ n then .ok n else .error s!"below {lockout_min_s}"
  | none => .error "not a whole number"

open Environment in
/-- The reader of `Setup`: `describe setup` lists the variables. -/
def setup : Reader Setup := do
  let base ← App.envReader
  let origin ← opt "ROOKERY_ORIGIN" (doc := "The origin pages are served from (else LANES_ORIGIN).")
  let key ← key? "ROOKERY_KEY" (doc := "Signing key for sessions, API tokens and forms: at least 32 \
    bytes of text, required on SQLite and PostgreSQL. Changing it signs everyone out.")
  let pepper ← secretBytes? "ROOKERY_PEPPER" (doc := "Secret mixed into every password hash: at \
    least 32 bytes of text, required on SQLite and PostgreSQL. Changing it invalidates every \
    password, so it is not the signing key and is never rotated with it.")
  check (match key, pepper with
      | some key, some pepper => key.bytes.data != pepper.val.data
      | _, _ => true)
    "ROOKERY_PEPPER" "the same as ROOKERY_KEY: each needs its own secret"
  let cost ← field { name := "ROOKERY_ARGON2_MEM_KIB", default := some "19456"
                     doc := "Argon2id memory for a password hash, in KiB." } costOfText
  let maxPerWindow ← field { name := "ROOKERY_POSTS_PER_WINDOW", default := some "10"
                             doc := "Posts an account may make in each minute." } postsOfText
  let lockout_s ← field { name := "ROOKERY_LOCKOUT_S", default := some "300"
                          doc := s!"Seconds an account is locked after too many wrong passwords, \
                            at least {lockout_min_s}." } lockoutOfText
  return { env := { base with origin := origin.orElse fun _ => base.origin }
           key, pepper
           cost := cost.getD { ops := 2, mem_kib := 19456 }
           config := { maxPerWindow := maxPerWindow.getD 10, lockout_s := lockout_s.getD 300 } }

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
