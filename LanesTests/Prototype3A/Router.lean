/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std
public import Std.Data.String.ToNat
public import LanesTests.Prototype3A.Db

/-!
Prototype Track 3A unified web router:
- `Request` with `peerAddr` and trusted-proxy CIDR resolution (`X-Forwarded-For`/`Proto`/`Host`),
- Expressive `Path` (`int64`, `nat`, `slug`, `seg`), terminal catch-all `RoutePath.catchAll`
  cleanly separated from `Path.sound`'s append law, typed `QuerySpec` extractors, and
  `TrailingSlashPolicy`,
- Unified `RouteEff Db Cmd α` effect algebra (`pure`, `query`, `liveQuery`, `txn`,
  `hashPassword`, `verifyPassword`, `randomBytes`, `httpCall`, `stream`, `ws`) absorbing
  `EdgeRoute` and first-class WebSockets,
- Mounted sub-routers preserving `Route.link` prefixes and owning their own `AuthScheme`
  (including optional DB-backed session revocation), plus `405 Method Not Allowed`,
- `Router.forall_routes` proof combinator eliminating positional `rcases`, and
- Pure deterministic `Loopback` executing the entire effect algebra with zero sockets.
-/

@[expose] public section

namespace Lanes.Prototype3A.Http

open Lanes.Prototype3A.Db

/-! ## Peer addresses, CIDRs, and trusted-proxy client resolution -/

inductive IpAddr where
  | v4 (a b c d : UInt8)
  | v6 (raw : String)
  deriving DecidableEq, Repr, Hashable, Inhabited

namespace IpAddr

def localhost : IpAddr := .v4 127 0 0 1

def toUInt32? : IpAddr → Option UInt32
  | .v4 a b c d =>
    some ((a.toUInt32 <<< 24) ||| (b.toUInt32 <<< 16) ||| (c.toUInt32 <<< 8) ||| d.toUInt32)
  | .v6 _ => none

def toString : IpAddr → String
  | .v4 a b c d => s!"{a}.{b}.{c}.{d}"
  | .v6 s => s

def parseV4? (s : String) : Option IpAddr :=
  match s.trimAscii.toString.splitOn "." with
  | [a, b, c, d] => do
    let na ← a.toNat?
    let nb ← b.toNat?
    let nc ← c.toNat?
    let nd ← d.toNat?
    if na ≤ 255 && nb ≤ 255 && nc ≤ 255 && nd ≤ 255 then
      some (.v4 (UInt8.ofNat na) (UInt8.ofNat nb) (UInt8.ofNat nc) (UInt8.ofNat nd))
    else none
  | _ => none

def parse? (s : String) : Option IpAddr :=
  let t := s.trimAscii.toString
  if t.isEmpty then none
  else
    match parseV4? t with
    | some ip => some ip
    | none => if t.toList.contains ':' then some (.v6 t) else none

end IpAddr

structure Cidr where
  net : IpAddr
  prefixLen : Nat
  deriving DecidableEq, Repr

def Cidr.contains (c : Cidr) (ip : IpAddr) : Bool :=
  match c.net.toUInt32?, ip.toUInt32? with
  | some n, some x =>
    if c.prefixLen == 0 then true
    else if c.prefixLen ≥ 32 then n == x
    else
      let shift := UInt32.ofNat (32 - c.prefixLen)
      (n >>> shift) == (x >>> shift)
  | _, _ => c.net == ip

structure ProxyConfig where
  trustedProxies : List Cidr := []
  trustForwardedProto : Bool := true
  trustForwardedHost : Bool := false
  deriving DecidableEq, Repr

structure ResolvedClient where
  clientIp : IpAddr
  proto : String
  host : Option String
  deriving DecidableEq, Repr

/-! ## HTTP method, request, and response -/

inductive Method where
  | get | post | put | patch | delete | options
  deriving DecidableEq, Repr, Hashable

def Method.isMutating : Method → Bool
  | .get | .options => false
  | .post | .put | .patch | .delete => true

def Method.wireName : Method → String
  | .get => "GET"
  | .post => "POST"
  | .put => "PUT"
  | .patch => "PATCH"
  | .delete => "DELETE"
  | .options => "OPTIONS"

instance (priority := low) reprBody : Repr ByteArray where
  reprPrec b _ :=
    match String.fromUTF8? b with
    | some s => repr s
    | none => s!"<{b.size} bytes>"

structure Request where
  method : Method
  path : List String
  query : List (String × String) := []
  headers : List (String × String) := []
  body : ByteArray := .empty
  arrived_ms : Nat := 0
  peerAddr : IpAddr := IpAddr.localhost
  deriving DecidableEq, Repr

structure Response where
  status : Nat := 200
  headers : List (String × String) := []
  body : ByteArray := .empty
  deriving DecidableEq, Repr, Inhabited

namespace Response

def text (body : String) (status : Nat := 200) (headers : List (String × String) := []) : Response :=
  { status, headers := ("content-type", "text/plain; charset=utf-8") :: headers, body := body.toUTF8 }

def json (body : String) (status : Nat := 200) (headers : List (String × String) := []) : Response :=
  { status, headers := ("content-type", "application/json") :: headers, body := body.toUTF8 }

def html (body : String) (status : Nat := 200) (headers : List (String × String) := []) : Response :=
  { status, headers := ("content-type", "text/html; charset=utf-8") :: headers, body := body.toUTF8 }

def header? (r : Response) (name : String) : Option String :=
  let low := name.toLower
  (r.headers.find? (·.1.toLower == low)).map (·.2)

def bodyText (r : Response) : String :=
  String.fromUTF8? r.body |>.getD ""

end Response

namespace Request

def header? (r : Request) (name : String) : Option String :=
  let low := name.toLower
  (r.headers.find? (·.1.toLower == low)).map (·.2)

def param? (r : Request) (key : String) : Option String :=
  (r.query.find? (·.1 == key)).map (·.2)

def isTrustedProxy (cfg : ProxyConfig) (ip : IpAddr) : Bool :=
  cfg.trustedProxies.any (·.contains ip)

/-- Resolve client IP, scheme, and host from `peerAddr` and `X-Forwarded-*` headers.
When `peerAddr` is not in `cfg.trustedProxies`, forwarded headers are ignored completely. -/
def resolveClient (cfg : ProxyConfig) (req : Request) : ResolvedClient :=
  if !isTrustedProxy cfg req.peerAddr then
    { clientIp := req.peerAddr, proto := "http", host := req.header? "host" }
  else
    let clientIp :=
      match req.header? "x-forwarded-for" with
      | none => req.peerAddr
      | some raw =>
        let hops := (raw.splitOn ",").filterMap IpAddr.parse?
        match hops.reverse.find? (fun ip => !isTrustedProxy cfg ip) with
        | some ip => ip
        | none => hops.head?.getD req.peerAddr
    let proto :=
      if cfg.trustForwardedProto then
        match req.header? "x-forwarded-proto" with
        | some "https" => "https"
        | some "http" => "http"
        | _ => "http"
      else "http"
    let host :=
      if cfg.trustForwardedHost then
        (req.header? "x-forwarded-host").orElse (fun _ => req.header? "host")
      else req.header? "host"
    { clientIp, proto, host }

/-- **Untrusted peers cannot spoof their client IP via `X-Forwarded-For`.** -/
theorem resolveClient_untrusted_ignores_xff (cfg : ProxyConfig) (req : Request)
    (h : isTrustedProxy cfg req.peerAddr = false) :
    (req.resolveClient cfg).clientIp = req.peerAddr := by
  simp [resolveClient, h]

end Request

/-! ## Expressive `Path` (`int64`), terminal `RoutePath.catchAll`, and typed `QuerySpec` -/

def Segment.Clean (s : String) : Prop :=
  s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." ∧ '/' ∉ s.toList ∧ '\\' ∉ s.toList

instance (s : String) : Decidable (Segment.Clean s) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

structure Slug where
  text : String
  clean : Segment.Clean text

namespace Slug

def ofString? (s : String) : Option Slug :=
  if h : Segment.Clean s then some ⟨s, h⟩ else none

instance : DecidableEq Slug := fun a b =>
  if h : a.text = b.text then isTrue (by cases a; cases b; simp_all)
  else isFalse (fun heq => h (heq ▸ rfl))

instance : Repr Slug where
  reprPrec s p := reprPrec s.text p

end Slug

/-- A composable path pattern obeying `sound` under arbitrary trailing segments (`++ rest`). -/
structure Path (α : Type) where
  print : α → List String
  parse : List String → Option (α × List String)
  sound : ∀ a rest, parse (print a ++ rest) = some (a, rest)
  clean : ∀ a, ∀ s ∈ print a, Segment.Clean s

namespace Path

def root : Path Unit where
  print _ := []
  parse rest := some ((), rest)
  sound _ _ := rfl
  clean _ _ hs := nomatch hs

def seg (name : String) (h : Segment.Clean name := by decide) : Path Unit where
  print _ := [name]
  parse
    | s :: rest => if s = name then some ((), rest) else none
    | [] => none
  sound _ rest := by simp
  clean _ s hs := by simp only [List.mem_singleton] at hs; exact hs ▸ h

def slug : Path Slug where
  print s := [s.text]
  parse
    | s :: rest => (Slug.ofString? s).map (·, rest)
    | [] => none
  sound s rest := by simp [Slug.ofString?, s.clean]
  clean a s hs := by simp only [List.mem_singleton] at hs; exact hs ▸ a.clean

private theorem toString_nat_clean (n : Nat) : Segment.Clean (toString n) := by
  have hdigit : ∀ c ∈ (toString n).toList, c.isDigit = true := fun c hc => by
    rw [show toString n = n.repr from rfl, Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  refine ⟨Nat.repr_ne_empty, ?_, ?_, ?_, ?_⟩
  · intro heq; rw [heq] at hdigit; exact absurd (hdigit '.' (by simp)) (by decide)
  · intro heq; rw [heq] at hdigit; exact absurd (hdigit '.' (by simp)) (by decide)
  · intro hc; exact absurd (hdigit '/' hc) (by decide)
  · intro hc; exact absurd (hdigit '\\' hc) (by decide)

def nat : Path Nat where
  print n := [toString n]
  parse
    | s :: rest => (s.toNat?.filter fun n => toString n = s).map (·, rest)
    | [] => none
  sound n rest := by simp
  clean n s hs := by simp only [List.mem_singleton] at hs; exact hs ▸ toString_nat_clean n

/-- Canonical decimal spelling of an `Int64` (`0`, `42`, `-7`). -/
def printInt64 (n : Int64) : String :=
  if 0 ≤ n.toInt then toString n.toInt.toNat
  else "-" ++ toString (-n.toInt).toNat

/-- Parse a canonical decimal `Int64` segment. -/
def parseInt64? (s : String) : Option Int64 :=
  match s.toList with
  | '-' :: rest =>
    match (String.ofList rest).toNat? with
    | some k =>
      let candidate := Int64.ofInt (-Int.ofNat k)
      if printInt64 candidate = s then some candidate else none
    | none => none
  | _ =>
    match s.toNat? with
    | some k =>
      let candidate := Int64.ofInt (Int.ofNat k)
      if printInt64 candidate = s then some candidate else none
    | none => none

private theorem toString_nat_toList_head_ne_dash (n : Nat) :
    ∀ cs, (toString n).toList = '-' :: cs → False := by
  intro cs h
  have hdigit : ∀ c ∈ (toString n).toList, c.isDigit = true := fun c hc => by
    rw [show toString n = n.repr from rfl, Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have hd := hdigit '-' (by rw [h]; exact List.mem_cons_self)
  exact absurd hd (by decide)

private theorem parseInt64?_printInt64 (n : Int64) : parseInt64? (printInt64 n) = some n := by
  unfold parseInt64? printInt64
  by_cases h : 0 ≤ n.toInt
  · simp only [h, ↓reduceIte]
    have hnat : Int.ofNat n.toInt.toNat = n.toInt := Int.toNat_of_nonneg h
    have hn : Int64.ofInt (Int.ofNat n.toInt.toNat) = n := by
      rw [hnat, Int64.ofInt_toInt]
    have hparse : (toString n.toInt.toNat).toNat? = some n.toInt.toNat := by simp
    split
    · next cs heq => exact absurd heq (toString_nat_toList_head_ne_dash n.toInt.toNat cs)
    · rw [hparse]
      dsimp only
      rw [hn]
      simp [h]
  · simp only [h, ↓reduceIte]
    have hneg : n.toInt < 0 := Int.not_le.mp h
    have hstr : ("-" ++ toString (-n.toInt).toNat).toList =
        '-' :: (toString (-n.toInt).toNat).toList := by
      simp [String.toList_append]
    rw [hstr]
    have hof : String.ofList (toString (-n.toInt).toNat).toList = toString (-n.toInt).toNat :=
      String.ofList_toList
    have hnat : ((-n.toInt).toNat : Int) = -n.toInt := Int.toNat_of_nonneg (by omega)
    have hn : Int64.ofInt (-Int.ofNat (-n.toInt).toNat) = n := by
      have heq : (-Int.ofNat (-n.toInt).toNat) = n.toInt := by
        change -((-n.toInt).toNat : Int) = n.toInt
        omega
      rw [heq, Int64.ofInt_toInt]
    have hparse : (toString (-n.toInt).toNat).toNat? = some (-n.toInt).toNat := by simp
    simp only [hof, hparse, hn, h, ↓reduceIte]

private theorem printInt64_clean (n : Int64) : Segment.Clean (printInt64 n) := by
  unfold printInt64
  by_cases h : 0 ≤ n.toInt
  · simp only [h, ↓reduceIte]
    exact toString_nat_clean n.toInt.toNat
  · simp only [h, ↓reduceIte]
    have hdigit : ∀ c ∈ (toString (-n.toInt).toNat).toList, c.isDigit = true := fun c hm => by
      rw [show toString (-n.toInt).toNat = (-n.toInt).toNat.repr from rfl, Nat.toList_repr] at hm
      exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hm
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro heq; have := congrArg String.toList heq; simp [String.toList_append] at this
    · intro heq; have := congrArg String.toList heq; simp [String.toList_append] at this
    · intro heq; have := congrArg String.toList heq; simp [String.toList_append] at this
    · intro hmem
      simp only [String.toList_append, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · rw [show "-".toList = ['-'] from rfl] at h1; simp at h1
      · exact absurd (hdigit '/' h2) (by decide)
    · intro hmem
      simp only [String.toList_append, List.mem_append] at hmem
      rcases hmem with h1 | h2
      · rw [show "-".toList = ['-'] from rfl] at h1; simp at h1
      · exact absurd (hdigit '\\' h2) (by decide)

def int64 : Path Int64 where
  print n := [printInt64 n]
  parse
    | s :: rest => (parseInt64? s).map (·, rest)
    | [] => none
  sound n rest := by simp [parseInt64?_printInt64]
  clean n s hs := by simp only [List.mem_singleton] at hs; exact hs ▸ printInt64_clean n

def append {α β : Type} (p : Path α) (q : Path β) : Path (α × β) where
  print x := p.print x.1 ++ q.print x.2
  parse segments := do
    let (a, rest) ← p.parse segments
    let (b, rest) ← q.parse rest
    return ((a, b), rest)
  sound x rest := by simp [List.append_assoc, p.sound, q.sound]
  clean x s hs := (List.mem_append.mp hs).elim (p.clean x.1 s) (q.clean x.2 s)

def pre {α : Type} (name : String) (p : Path α) (h : Segment.Clean name := by decide) :
    Path α where
  print a := name :: p.print a
  parse
    | s :: rest => if s = name then p.parse rest else none
    | [] => none
  sound a rest := by simp [p.sound]
  clean a s hs := by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h
    · exact p.clean a s hs

infixr:60 " /> " => pre

def post {α : Type} (p : Path α) (name : String) (h : Segment.Clean name := by decide) :
    Path α where
  print a := p.print a ++ [name]
  parse segments := do
    let (a, rest) ← p.parse segments
    match rest with
    | s :: tail => if s = name then some (a, tail) else none
    | [] => none
  sound a rest := by rw [List.append_assoc, p.sound]; simp
  clean a s hs := by
    rcases List.mem_append.mp hs with hs | hs
    · exact p.clean a s hs
    · simp only [List.mem_singleton] at hs; exact hs ▸ h

infixl:65 " </ " => post

def prefixList {α : Type} : (segs : List String) → (∀ s ∈ segs, Segment.Clean s) → Path α → Path α
  | [], _, p => p
  | s :: rest, hc, p =>
    pre s (prefixList rest (fun x hx => hc x (List.mem_cons_of_mem s hx)) p)
      (hc s List.mem_cons_self)

end Path

/-- Complete route path: either an exact composable `Path α` or a terminal catch-all
`/prefix/*rest` returning `α × List Slug`. Separating `catchAll` here keeps `Path.sound`'s
append law completely intact while preserving `Route.match?_link` for catch-all routes. -/
structure RoutePath (α : Type) where
  print : α → List String
  parseExact : List String → Option α
  sound : ∀ a, parseExact (print a) = some a
  clean : ∀ a, ∀ s ∈ print a, Segment.Clean s

namespace RoutePath

private theorem mapM_slug_ofString? (slugs : List Slug) :
    (slugs.map (·.text)).mapM Slug.ofString? = some slugs := by
  induction slugs with
  | nil => rfl
  | cons s rest ih =>
    simp [Slug.ofString?, s.clean, ih]

def exact {α : Type} (p : Path α) : RoutePath α where
  print := p.print
  parseExact segs :=
    match p.parse segs with
    | some (a, []) => some a
    | _ => none
  sound a := by
    have h := p.sound a []
    simp only [List.append_nil] at h
    simp [h]
  clean := p.clean

def catchAll {α : Type} (p : Path α) : RoutePath (α × List Slug) where
  print x := p.print x.1 ++ x.2.map (·.text)
  parseExact segs := do
    let (a, rest) ← p.parse segs
    let slugs ← rest.mapM Slug.ofString?
    return (a, slugs)
  sound x := by
    rcases x with ⟨a, tail⟩
    dsimp only [Bind.bind, Option.bind, Pure.pure]
    rw [p.sound]
    dsimp only
    rw [mapM_slug_ofString?]
  clean x s hs := by
    rcases List.mem_append.mp hs with h1 | h2
    · exact p.clean x.1 s h1
    · rcases List.mem_map.mp h2 with ⟨sl, _, rfl⟩
      exact sl.clean

def pre {α : Type} (name : String) (rp : RoutePath α) (h : Segment.Clean name := by decide) :
    RoutePath α where
  print a := name :: rp.print a
  parseExact
    | s :: rest => if s = name then rp.parseExact rest else none
    | [] => none
  sound a := by simp [rp.sound]
  clean a s hs := by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h
    · exact rp.clean a s hs

def prefixList {α : Type} :
    (segs : List String) → (∀ s ∈ segs, Segment.Clean s) → RoutePath α → RoutePath α
  | [], _, rp => rp
  | s :: rest, hc, rp =>
    pre s (prefixList rest (fun x hx => hc x (List.mem_cons_of_mem s hx)) rp)
      (hc s List.mem_cons_self)

theorem parseExact_print {α : Type} (rp : RoutePath α) (a : α) :
    rp.parseExact (rp.print a) = some a :=
  rp.sound a

end RoutePath

/-- Typed query parameter extractor & printer. -/
structure QuerySpec (β : Type) where
  parse : List (String × String) → Except String β
  print : β → List (String × String)

namespace QuerySpec

def unit : QuerySpec Unit where
  parse _ := .ok ()
  print _ := []

def optString (key : String) : QuerySpec (Option String) where
  parse qs := .ok ((qs.find? (·.1 == key)).map (·.2))
  print
    | none => []
    | some v => [(key, v)]

def reqString (key : String) : QuerySpec String where
  parse qs :=
    match qs.find? (·.1 == key) with
    | some (_, v) => .ok v
    | none => .error s!"missing query parameter `{key}`"
  print v := [(key, v)]

def optNat (key : String) : QuerySpec (Option Nat) where
  parse qs :=
    match qs.find? (·.1 == key) with
    | none => .ok none
    | some (_, v) =>
      match v.toNat? with
      | some n => .ok (some n)
      | none => .error s!"invalid nat query parameter `{key}`"
  print
    | none => []
    | some n => [(key, toString n)]

def optInt64 (key : String) : QuerySpec (Option Int64) where
  parse qs :=
    match qs.find? (·.1 == key) with
    | none => .ok none
    | some (_, v) =>
      match Path.parseInt64? v with
      | some n => .ok (some n)
      | none => .error s!"invalid int64 query parameter `{key}`"
  print
    | none => []
    | some n => [(key, Path.printInt64 n)]

def both {α β : Type} (a : QuerySpec α) (b : QuerySpec β) : QuerySpec (α × β) where
  parse qs := do
    let va ← a.parse qs
    let vb ← b.parse qs
    return (va, vb)
  print x := a.print x.1 ++ b.print x.2

end QuerySpec

inductive TrailingSlashPolicy where
  | strict
  | strip
  deriving DecidableEq, Repr

def normalizePath (policy : TrailingSlashPolicy) (segs : List String) : List String :=
  match policy with
  | .strict => segs
  | .strip =>
    match segs.reverse with
    | "" :: rest => rest.reverse
    | _ => segs

/-- A typed HTTP route combining method, path (exact or catch-all), and typed query parameters. -/
structure Route (α : Type) (β : Type := Unit) where
  method : Method
  path : RoutePath α
  query : QuerySpec β

namespace Route

def get {α : Type} (p : Path α) : Route α Unit := ⟨.get, .exact p, .unit⟩
def post {α : Type} (p : Path α) : Route α Unit := ⟨.post, .exact p, .unit⟩
def put {α : Type} (p : Path α) : Route α Unit := ⟨.put, .exact p, .unit⟩
def patch {α : Type} (p : Path α) : Route α Unit := ⟨.patch, .exact p, .unit⟩
def delete {α : Type} (p : Path α) : Route α Unit := ⟨.delete, .exact p, .unit⟩
def catchAllGet {α : Type} (p : Path α) : Route (α × List Slug) Unit :=
  ⟨.get, .catchAll p, .unit⟩

def withQuery {α β : Type} (r : Route α Unit) (q : QuerySpec β) : Route α β :=
  { method := r.method, path := r.path, query := q }

/-- Prefix a route under a mounted sub-router's clean path segments (preserving `Route.link`). -/
def under {α β : Type} (segs : List String) (hc : ∀ s ∈ segs, Segment.Clean s)
    (r : Route α β) : Route α β :=
  { r with path := r.path.prefixList segs hc }

def matchPath? {α β : Type} (r : Route α β) (segs : List String) : Option α :=
  r.path.parseExact segs

def match? {α β : Type} (r : Route α β) (req : Request) : Option (α × Except String β) :=
  if req.method = r.method then
    (r.path.parseExact req.path).map fun a => (a, r.query.parse req.query)
  else none

def link {α β : Type} (r : Route α β) (a : α) : String :=
  "/" ++ "/".intercalate (r.path.print a)

def linkWithQuery {α β : Type} (r : Route α β) (a : α) (b : β) : String :=
  let base := r.link a
  let qs := r.query.print b
  if qs.isEmpty then base
  else base ++ "?" ++ "&".intercalate (qs.map fun (k, v) => k ++ "=" ++ v)

/-- **Any link printed by a `Route` (including `.catchAll` and mounted `.under` routes)
matches back to the exact value it was printed from.** -/
theorem match?_link {α β : Type} (r : Route α β) (a : α) (req : Request)
    (hm : req.method = r.method) (hp : req.path = r.path.print a) :
    r.match? req = some (a, r.query.parse req.query) := by
  simp [match?, hm, hp, RoutePath.parseExact_print]

end Route

/-! ## Unified `Router` effect algebra (`RouteEff Db Cmd α`) -/

structure LiveToken where
  topic : String
  version : Nat
  deriving DecidableEq, Repr

structure OutboundHttpReq where
  method : Method := .get
  url : String
  headers : List (String × String) := []
  body : ByteArray := .empty
  deriving DecidableEq, Repr

structure OutboundHttpResp where
  status : Nat
  headers : List (String × String) := []
  body : ByteArray := .empty
  deriving DecidableEq, Repr

/-- First-class typed WebSocket handler descriptor executed inside `Router`. -/
structure WsHandler (Db : Type) (Cmd : Type → Type) where
  subprotocol : Option String := none
  maxFrameBytes : Nat := 65536
  onConnect : Query Db (Option String)

/-- Unified effect algebra for all HTTP routes (reads, live queries, typed write commands,
password hashing/verification, CSPRNG bytes, outbound HTTP, streaming, and WebSockets).
Absorbs `EdgeRoute` and `App.routerWebsocket` into one pure, loopback-testable algebra. -/
inductive RouteEff (Db : Type) (Cmd : Type → Type) : Type → Type 1 where
  | pure {α : Type} (a : α) : RouteEff Db Cmd α
  | query {α β : Type} (q : Query Db β) (k : Except String β → RouteEff Db Cmd α) :
      RouteEff Db Cmd α
  | liveQuery {α β : Type} (q : Query Db β) (topic : String)
      (k : Except String β → Option LiveToken → RouteEff Db Cmd α) : RouteEff Db Cmd α
  | txn {α R : Type} (c : Cmd R) (k : Except String R → RouteEff Db Cmd α) :
      RouteEff Db Cmd α
  | hashPassword {α : Type} (password : String) (k : String → RouteEff Db Cmd α) :
      RouteEff Db Cmd α
  | verifyPassword {α : Type} (password storedHash : String) (k : Bool → RouteEff Db Cmd α) :
      RouteEff Db Cmd α
  | randomBytes {α : Type} (n : Nat) (k : ByteArray → RouteEff Db Cmd α) :
      RouteEff Db Cmd α
  | httpCall {α : Type} (req : OutboundHttpReq)
      (k : Except String OutboundHttpResp → RouteEff Db Cmd α) : RouteEff Db Cmd α
  | stream {α : Type} (status : Nat) (headers : List (String × String)) (chunks : List ByteArray)
      (k : Response → RouteEff Db Cmd α) : RouteEff Db Cmd α
  | ws {α : Type} (handler : WsHandler Db Cmd) (k : Response → RouteEff Db Cmd α) :
      RouteEff Db Cmd α

namespace RouteEff

def bind {Db : Type} {Cmd : Type → Type} {α β : Type} :
    RouteEff Db Cmd α → (α → RouteEff Db Cmd β) → RouteEff Db Cmd β
  | .pure a, f => f a
  | .query q k, f => .query q fun r => bind (k r) f
  | .liveQuery q t k, f => .liveQuery q t fun r tok => bind (k r tok) f
  | .txn c k, f => .txn c fun r => bind (k r) f
  | .hashPassword pw k, f => .hashPassword pw fun h => bind (k h) f
  | .verifyPassword pw h k, f => .verifyPassword pw h fun ok => bind (k ok) f
  | .randomBytes n k, f => .randomBytes n fun b => bind (k b) f
  | .httpCall req k, f => .httpCall req fun r => bind (k r) f
  | .stream s hs cs k, f => .stream s hs cs fun r => bind (k r) f
  | .ws h k, f => .ws h fun r => bind (k r) f

instance {Db : Type} {Cmd : Type → Type} : Monad (RouteEff Db Cmd) where
  pure := RouteEff.pure
  bind := RouteEff.bind

def respond {Db : Type} {Cmd : Type → Type} (resp : Response) : RouteEff Db Cmd Response :=
  .pure resp

def runQuery {Db : Type} {Cmd : Type → Type} {β : Type} (q : Query Db β) :
    RouteEff Db Cmd (Except String β) :=
  .query q .pure

def runLiveQuery {Db : Type} {Cmd : Type → Type} {β : Type} (q : Query Db β) (topic : String) :
    RouteEff Db Cmd (Except String β × Option LiveToken) :=
  .liveQuery q topic fun r tok => .pure (r, tok)

def runTxn {Db : Type} {Cmd : Type → Type} {R : Type} (c : Cmd R) :
    RouteEff Db Cmd (Except String R) :=
  .txn c .pure

def hashPw {Db : Type} {Cmd : Type → Type} (password : String) : RouteEff Db Cmd String :=
  .hashPassword password .pure

def verifyPw {Db : Type} {Cmd : Type → Type} (password storedHash : String) :
    RouteEff Db Cmd Bool :=
  .verifyPassword password storedHash .pure

def randBytes {Db : Type} {Cmd : Type → Type} (n : Nat) : RouteEff Db Cmd ByteArray :=
  .randomBytes n .pure

def fetch {Db : Type} {Cmd : Type → Type} (req : OutboundHttpReq) :
    RouteEff Db Cmd (Except String OutboundHttpResp) :=
  .httpCall req .pure

def streamResp {Db : Type} {Cmd : Type → Type} (status : Nat)
    (headers : List (String × String)) (chunks : List ByteArray) : RouteEff Db Cmd Response :=
  .stream status headers chunks .pure

def wsUpgrade {Db : Type} {Cmd : Type → Type} (handler : WsHandler Db Cmd) :
    RouteEff Db Cmd Response :=
  .ws handler .pure

/-- `true` iff the route produced an immediate response without touching DB, crypto, HTTP, or WS. -/
def isPure {Db : Type} {Cmd : Type → Type} {α : Type} : RouteEff Db Cmd α → Bool
  | .pure _ => true
  | _ => false

end RouteEff

/-! ## Authentication, DB-backed session revocation, and policy enforcement -/

structure AuthenticatedAs (U : Type) where
  user : U
  sessionKey : String
  viaCookie : Bool := true
  deriving DecidableEq, Repr

structure Ctx (U : Type) where
  request : Request
  client : ResolvedClient
  arrived_ms : Nat
  auth : Option (AuthenticatedAs U)

/-- Per-sub-router authentication scheme supporting both fast pure verification and optional
DB-backed session revocation (`checkDb`). -/
structure AuthScheme (Db U : Type) where
  verify : (now_s : Nat) → Request → Option (U × String × Bool) := fun _ _ => none
  /-- Optional DB lookup run after pure `verify` to reject revoked sessions or deleted users. -/
  checkDb : Option (U → String → Query Db (Option U)) := none
  checkCsrf : Request → Option (AuthenticatedAs U) → Bool := fun _ _ => true
  onUnauthenticated : Request → Response := fun _ => Response.text "unauthorized\n" 401
  onForbidden : Request → Response := fun _ => Response.text "forbidden\n" 403

def AuthScheme.authenticate {Db U : Type} (scheme : AuthScheme Db U) (req : Request) :
    Option (AuthenticatedAs U) :=
  (scheme.verify (req.arrived_ms / 1000) req).map fun (u, sk, vc) => ⟨u, sk, vc⟩

inductive AuthMode where
  | any
  | required
  deriving DecidableEq, Repr

structure RoutePolicy where
  auth : AuthMode := .any
  csrf : Bool := true
  maxBodyBytes : Option Nat := none
  deriving DecidableEq, Repr

def RoutePolicy.api (auth : AuthMode := .any) (maxBodyBytes : Option Nat := none) : RoutePolicy :=
  { auth, csrf := false, maxBodyBytes }

/-- Enforce `maxBodyBytes`, pure `AuthScheme.verify`, CSRF, and optional DB-backed `checkDb`. -/
def guard {Db U : Type} {Cmd : Type → Type} (scheme : AuthScheme Db U)
    (policy : RoutePolicy) (ctx : Ctx U)
    (run : Option (AuthenticatedAs U) → RouteEff Db Cmd Response) :
    RouteEff Db Cmd Response :=
  match policy.maxBodyBytes with
  | some limit =>
    if limit < ctx.request.body.size then
      .pure (Response.text "request body too large\n" 413)
    else checkAuth
  | none => checkAuth
where
  checkAuth : RouteEff Db Cmd Response :=
    match policy.auth, ctx.auth with
    | .required, none => .pure (scheme.onUnauthenticated ctx.request)
    | _, auth =>
      if policy.csrf && ctx.request.method.isMutating && !scheme.checkCsrf ctx.request auth then
        .pure (scheme.onForbidden ctx.request)
      else
        match scheme.checkDb, auth with
        | some q, some a =>
          .query (q a.user a.sessionKey) fun
            | .ok (some verifiedUser) => run (some { a with user := verifiedUser })
            | _ =>
              match policy.auth with
              | .required => .pure (scheme.onUnauthenticated ctx.request)
              | .any => run none
        | _, _ => run auth

theorem guard_requires_auth {Db U : Type} {Cmd : Type → Type} (scheme : AuthScheme Db U)
    (policy : RoutePolicy) (ctx : Ctx U)
    (run : Option (AuthenticatedAs U) → RouteEff Db Cmd Response)
    (hauth : policy.auth = .required) (hnone : ctx.auth = none)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit) :
    guard scheme policy ctx run = .pure (scheme.onUnauthenticated ctx.request) := by
  unfold guard
  cases hm : policy.maxBodyBytes with
  | none => simp [guard.checkAuth, hauth, hnone]
  | some limit =>
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
    simp [hnot, guard.checkAuth, hauth, hnone]

theorem guard_enforces_csrf {Db U : Type} {Cmd : Type → Type} (scheme : AuthScheme Db U)
    (policy : RoutePolicy) (ctx : Ctx U)
    (run : Option (AuthenticatedAs U) → RouteEff Db Cmd Response)
    (hcsrf : policy.csrf = true) (hmut : ctx.request.method.isMutating = true)
    (hfail : scheme.checkCsrf ctx.request ctx.auth = false)
    (hbody : ∀ limit, policy.maxBodyBytes = some limit → ctx.request.body.size ≤ limit)
    (hauth : policy.auth = .required → ctx.auth.isSome = true) :
    guard scheme policy ctx run = .pure (scheme.onForbidden ctx.request) := by
  have hc : guard.checkAuth scheme policy ctx run = .pure (scheme.onForbidden ctx.request) := by
    unfold guard.checkAuth
    cases hp : policy.auth with
    | any => simp [hcsrf, hmut, hfail]
    | required =>
      have hs := hauth hp
      cases ha : ctx.auth with
      | none => simp [ha] at hs
      | some a => simp [hcsrf, hmut, ha] at hfail ⊢; simp [hfail]
  unfold guard
  cases hm : policy.maxBodyBytes with
  | none => exact hc
  | some limit =>
    have hnot : ¬ (limit < ctx.request.body.size) := Nat.not_lt.mpr (hbody limit hm)
    simp [hnot, hc]

/-! ## Typed endpoints, mounted sub-routers, and unified `Router` -/

structure Endpoint (Db : Type) (Cmd : Type → Type) (U : Type) : Type 1 where
  name : String
  method : Method
  policy : RoutePolicy := {}
  matchPath : List String → Bool
  match? : Request → Option (Ctx U → Option (AuthenticatedAs U) → RouteEff Db Cmd Response)

namespace Endpoint

def eff {Db : Type} {Cmd : Type → Type} {U α β : Type} (name : String) (route : Route α β)
    (policy : RoutePolicy := {})
    (handle : α → β → Ctx U → RouteEff Db Cmd Response) : Endpoint Db Cmd U where
  name := name
  method := route.method
  policy := policy
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx _ =>
    match eb with
    | .ok b => handle a b ctx
    | .error msg => .pure (Response.text (msg ++ "\n") 400)

def effAuth {Db : Type} {Cmd : Type → Type} {U α β : Type} (name : String) (route : Route α β)
    (policy : RoutePolicy := { auth := .required })
    (handle : α → β → Ctx U → AuthenticatedAs U → RouteEff Db Cmd Response) : Endpoint Db Cmd U where
  name := name
  method := route.method
  policy := { policy with auth := .required }
  matchPath segs := (route.matchPath? segs).isSome
  match? req := (route.match? req).map fun (a, eb) ctx auth =>
    match auth, eb with
    | some me, .ok b => handle a b ctx me
    | some _, .error msg => .pure (Response.text (msg ++ "\n") 400)
    | none, _ => .pure (Response.text "unauthorized\n" 401)

def wsAuth {Db : Type} {Cmd : Type → Type} {U α β : Type} (name : String) (route : Route α β)
    (policy : RoutePolicy := { auth := .required, csrf := false })
    (handle : α → β → Ctx U → AuthenticatedAs U → WsHandler Db Cmd) : Endpoint Db Cmd U :=
  effAuth name route { policy with auth := .required, csrf := false } fun a b ctx me =>
    RouteEff.wsUpgrade (handle a b ctx me)

end Endpoint

/-- A mounted sub-router with its own prefix, `AuthScheme`, and typed user `U`. -/
structure SubRouter (Db : Type) (Cmd : Type → Type) (U : Type) : Type 1 where
  prefixSegs : List String := []
  prefixClean : ∀ s ∈ prefixSegs, Segment.Clean s := by decide
  auth : AuthScheme Db U := {}
  endpoints : List (Endpoint Db Cmd U)

def stripPrefix : List String → List String → Option (List String)
  | [], segs => some segs
  | p :: ps, s :: ss => if p == s then stripPrefix ps ss else none
  | _ :: _, [] => none

/-- User-type-erased mounted endpoint carrying its mount's auth/CSRF guarantees as theorems,
allowing one `Router` to mount sub-routers with distinct user types (`BrowserUser`, `BotUser`). -/
structure MountedEndpoint (Db : Type) (Cmd : Type → Type) : Type 1 where
  name : String
  prefixSegs : List String
  method : Method
  policy : RoutePolicy
  matchPath : List String → Bool
  matchesReq : Request → Bool
  verifyOk : Request → Bool
  csrfOk : Request → Bool
  onUnauthenticated : Request → Response
  onForbidden : Request → Response
  run : ProxyConfig → Request → Option (RouteEff Db Cmd Response)
  run_some_iff : ∀ cfg req, (run cfg req).isSome = matchesReq req
  run_requires_auth :
    ∀ cfg req, matchesReq req = true → policy.auth = .required → verifyOk req = false →
      (∀ limit, policy.maxBodyBytes = some limit → req.body.size ≤ limit) →
      run cfg req = some (.pure (onUnauthenticated req))
  run_enforces_csrf :
    ∀ cfg req, matchesReq req = true → policy.csrf = true → req.method.isMutating = true →
      csrfOk req = false →
      (∀ limit, policy.maxBodyBytes = some limit → req.body.size ≤ limit) →
      (policy.auth = .required → verifyOk req = true) →
      run cfg req = some (.pure (onForbidden req))

/-- Erase `U` from a `SubRouter`, proving auth and CSRF enforcement once for all mounted routes. -/
def SubRouter.mount {Db : Type} {Cmd : Type → Type} {U : Type}
    (sub : SubRouter Db Cmd U) : List (MountedEndpoint Db Cmd) :=
  sub.endpoints.map fun ep =>
    let subReq (req : Request) : Option Request :=
      (stripPrefix sub.prefixSegs req.path).map fun rest => { req with path := rest }
    let matchSub (req : Request) :=
      (subReq req).bind ep.match?
    { name := ep.name
      prefixSegs := sub.prefixSegs
      method := ep.method
      policy := ep.policy
      matchPath := fun segs =>
        match stripPrefix sub.prefixSegs segs with
        | some rest => ep.matchPath rest
        | none => false
      matchesReq := fun req => (matchSub req).isSome
      verifyOk := fun req => (sub.auth.authenticate req).isSome
      csrfOk := fun req => sub.auth.checkCsrf req (sub.auth.authenticate req)
      onUnauthenticated := sub.auth.onUnauthenticated
      onForbidden := sub.auth.onForbidden
      run := fun cfg req =>
        (matchSub req).map fun fn =>
          let ctx : Ctx U := {
            request := req
            client := req.resolveClient cfg
            arrived_ms := req.arrived_ms
            auth := sub.auth.authenticate req }
          guard sub.auth ep.policy ctx (fn ctx)
      run_some_iff := fun cfg req => by
        cases h : matchSub req <;> simp
      run_requires_auth := fun cfg req hm hauth hv hbody => by
        cases h : matchSub req with
        | none => simp [h] at hm
        | some fn =>
          have hnone : sub.auth.authenticate req = none := by
            cases ha : sub.auth.authenticate req with
            | none => rfl
            | some _ => simp [ha] at hv
          simp only [Option.map_some, Option.some.injEq]
          exact guard_requires_auth sub.auth ep.policy _ (fn _) hauth hnone hbody
      run_enforces_csrf := fun cfg req hm hcsrf hmut hfail hbody hauth => by
        cases h : matchSub req with
        | none => simp [h] at hm
        | some fn =>
          simp only [Option.map_some, Option.some.injEq]
          exact guard_enforces_csrf sub.auth ep.policy _ (fn _) hcsrf hmut hfail hbody hauth }

/-- Unified application router composed from mounted sub-routers, with trusted-proxy config,
trailing-slash policy, and automatic `405 Method Not Allowed` (`Allow` header). -/
structure Router (Db : Type) (Cmd : Type → Type) : Type 1 where
  endpoints : List (MountedEndpoint Db Cmd)
  proxy : ProxyConfig := {}
  trailingSlash : TrailingSlashPolicy := .strict
  notFound : Request → Response := fun _ => Response.text "not found\n" 404
  onMethodNotAllowed : List Method → Request → Response := fun allowed _ =>
    let allow := ", ".intercalate (allowed.map Method.wireName)
    Response.text "method not allowed\n" 405 [("allow", allow)]

namespace Router

def empty {Db : Type} {Cmd : Type → Type} (proxy : ProxyConfig := {})
    (trailingSlash : TrailingSlashPolicy := .strict) : Router Db Cmd :=
  { endpoints := [], proxy, trailingSlash }

def mount {Db : Type} {Cmd : Type → Type} {U : Type}
    (router : Router Db Cmd) (sub : SubRouter Db Cmd U) : Router Db Cmd :=
  { router with endpoints := router.endpoints ++ sub.mount }

def findEndpoint {Db : Type} {Cmd : Type → Type} (router : Router Db Cmd) (req : Request) :
    Option (MountedEndpoint Db Cmd × RouteEff Db Cmd Response) :=
  let normReq := { req with path := normalizePath router.trailingSlash req.path }
  router.endpoints.findSome? fun ep => (ep.run router.proxy normReq).map (ep, ·)

def allowedMethods {Db : Type} {Cmd : Type → Type} (router : Router Db Cmd)
    (segs : List String) : List Method :=
  let normSegs := normalizePath router.trailingSlash segs
  (router.endpoints.filter (·.matchPath normSegs)).map (·.method)

def decide {Db : Type} {Cmd : Type → Type} (router : Router Db Cmd) (req : Request) :
    RouteEff Db Cmd Response :=
  match router.findEndpoint req with
  | some (_, eff) => eff
  | none =>
    let allowed := router.allowedMethods req.path
    if allowed.isEmpty then .pure (router.notFound req)
    else .pure (router.onMethodNotAllowed allowed req)

/-! ### `Router.forall_routes`: eliminates positional `rcases` in router proofs -/

theorem findEndpoint_mem {Db : Type} {Cmd : Type → Type} (router : Router Db Cmd) (req : Request)
    {ep : MountedEndpoint Db Cmd} {eff : RouteEff Db Cmd Response}
    (h : router.findEndpoint req = some (ep, eff)) :
    ep ∈ router.endpoints ∧
      ep.run router.proxy { req with path := normalizePath router.trailingSlash req.path } = some eff := by
  unfold findEndpoint at h
  rw [List.findSome?_eq_some_iff] at h
  obtain ⟨_, ep', _, hsplit, hmap, _⟩ := h
  simp only [Option.map_eq_some_iff] at hmap
  obtain ⟨eff', hrun, heq⟩ := hmap
  cases heq
  exact ⟨hsplit ▸ List.mem_append_right _ List.mem_cons_self, hrun⟩

/-- **Universal route-property combinator (`Router.forall_routes`)**: if `P` holds on every
immediate (`.pure`) response and holds on every matched endpoint's effect across all mounted
sub-routers for `req`, then `P (router.decide req)` holds. -/
theorem forall_routes {Db : Type} {Cmd : Type → Type} (router : Router Db Cmd) (req : Request)
    (P : RouteEff Db Cmd Response → Prop)
    (hpure : ∀ resp, P (.pure resp))
    (hroutes : ∀ ep ∈ router.endpoints, ∀ eff,
      ep.run router.proxy { req with path := normalizePath router.trailingSlash req.path } = some eff →
      P eff) :
    P (router.decide req) := by
  unfold decide
  cases hf : router.findEndpoint req with
  | none =>
    dsimp only
    split <;> exact hpure _
  | some p =>
    rcases p with ⟨ep, eff⟩
    obtain ⟨hmem, hrun⟩ := findEndpoint_mem router req hf
    exact hroutes ep hmem eff hrun

/-- **Auth-guard theorem over all mounted sub-routers**: whenever `req` matches any endpoint whose
`policy.auth = .required` and whose owning mount's `verifyOk` returns `false` (within `maxBodyBytes`),
`router.decide req` returns `.pure (ep.onUnauthenticated _)` without touching DB, crypto, HTTP, or WS. -/
theorem decide_requires_auth {Db : Type} {Cmd : Type → Type} (router : Router Db Cmd)
    (req : Request) {ep : MountedEndpoint Db Cmd} {eff : RouteEff Db Cmd Response}
    (hf : router.findEndpoint req = some (ep, eff))
    (hauth : ep.policy.auth = .required)
    (hv : ep.verifyOk { req with path := normalizePath router.trailingSlash req.path } = false)
    (hbody : ∀ limit, ep.policy.maxBodyBytes = some limit → req.body.size ≤ limit) :
    router.decide req =
      .pure (ep.onUnauthenticated { req with path := normalizePath router.trailingSlash req.path }) := by
  obtain ⟨_, hrun⟩ := findEndpoint_mem router req hf
  have hmatch : ep.matchesReq { req with path := normalizePath router.trailingSlash req.path } = true := by
    rw [← ep.run_some_iff router.proxy, hrun]; rfl
  have hreq := ep.run_requires_auth router.proxy _ hmatch hauth hv hbody
  rw [hrun] at hreq
  cases hreq
  simp [decide, hf]

/-- **Derived `forall_routes` combinator for anonymous-request isolation**: if every endpoint
capable of matching `req` requires auth, rejects `req`'s credentials, and accepts `req`'s body size,
then `(router.decide req).isPure = true` (zero DB/crypto/HTTP/WS effects). -/
theorem forall_routes_auth_pure {Db : Type} {Cmd : Type → Type} (router : Router Db Cmd)
    (req : Request)
    (hroutes : ∀ ep ∈ router.endpoints,
      ep.matchesReq { req with path := normalizePath router.trailingSlash req.path } = true →
      ep.policy.auth = .required ∧
      ep.verifyOk { req with path := normalizePath router.trailingSlash req.path } = false ∧
      (∀ limit, ep.policy.maxBodyBytes = some limit → req.body.size ≤ limit)) :
    (router.decide req).isPure = true := by
  refine forall_routes router req (fun e => e.isPure = true) (fun _ => rfl) ?_
  intro ep hmem eff hrun
  have hm : ep.matchesReq { req with path := normalizePath router.trailingSlash req.path } = true := by
    rw [← ep.run_some_iff router.proxy, hrun]; rfl
  obtain ⟨hauth, hv, hbody⟩ := hroutes ep hmem hm
  have hreq := ep.run_requires_auth router.proxy _ hm hauth hv hbody
  rw [hrun] at hreq
  cases hreq
  rfl

end Router

/-! ## Pure deterministic `Loopback` executing the full `RouteEff` algebra (zero sockets) -/

/-- Pure deterministic interpreter for `RouteEff`, running DB queries/transactions, password
hashing/verification, random bytes, outbound HTTP mocks, streaming, and WS connect hooks with
zero sockets. -/
structure Loopback (Db : Type) (Cmd : Type → Type) : Type 1 where
  router : Router Db Cmd
  runCmd : ∀ {R}, Cmd R → Txn Db R
  db : Db
  now_ms : Nat := 1_700_000_000_000
  nextId : Int64 := 1
  rngCounter : Nat := 1
  liveVersion : Nat := 1
  hashFn : String → String := fun pw => "argon2id$mock$" ++ pw
  verifyFn : String → String → Bool := fun pw stored => stored == "argon2id$mock$" ++ pw
  httpMock : OutboundHttpReq → Except String OutboundHttpResp :=
    fun _ => .error "no outbound http mock configured"

namespace Loopback

def moment {Db : Type} {Cmd : Type → Type} (lb : Loopback Db Cmd) : Moment :=
  { now_ms := lb.now_ms, seed := UInt64.ofNat lb.rngCounter }

def execEff {Db : Type} {Cmd : Type → Type} :
    Loopback Db Cmd → RouteEff Db Cmd Response → Loopback Db Cmd × Response
  | lb, .pure resp => (lb, resp)
  | lb, .query q k =>
    let res := q.runQuery lb.moment lb.db
    execEff lb (k res)
  | lb, .liveQuery q topic k =>
    let res := q.runQuery lb.moment lb.db
    let tok : LiveToken := { topic, version := lb.liveVersion }
    execEff { lb with liveVersion := lb.liveVersion + 1 } (k res (some tok))
  | lb, .txn c k =>
    let ids : Nat → Int64 := fun n => lb.nextId + Int64.ofNat n
    match (lb.runCmd c).run lb.moment ids 0 lb.db with
    | .ok (r, db', used) =>
      execEff { lb with db := db', nextId := lb.nextId + Int64.ofNat used } (k (.ok r))
    | .error e =>
      execEff lb (k (.error e))
  | lb, .hashPassword pw k =>
    execEff lb (k (lb.hashFn pw))
  | lb, .verifyPassword pw stored k =>
    execEff lb (k (lb.verifyFn pw stored))
  | lb, .randomBytes n k =>
    let bytes := ByteArray.mk (Array.ofFn fun (i : Fin n) => UInt8.ofNat ((lb.rngCounter + i.val) % 256))
    execEff { lb with rngCounter := lb.rngCounter + n + 1 } (k bytes)
  | lb, .httpCall req k =>
    execEff lb (k (lb.httpMock req))
  | lb, .stream status headers chunks k =>
    let body := chunks.foldl (· ++ ·) ByteArray.empty
    execEff lb (k { status, headers, body })
  | lb, .ws handler k =>
    match handler.onConnect.runQuery lb.moment lb.db with
    | .ok (some msg) => execEff lb (k (Response.text msg 101 [("upgrade", "websocket")]))
    | .ok none => execEff lb (k (Response.text "ws rejected\n" 403))
    | .error e => execEff lb (k (Response.text e 500))

def send {Db : Type} {Cmd : Type → Type} (lb : Loopback Db Cmd) (req : Request) :
    Loopback Db Cmd × Response :=
  let req := { req with
    headers := req.headers.map fun (k, v) => (k.toLower, v)
    arrived_ms := if req.arrived_ms == 0 then lb.now_ms else req.arrived_ms }
  lb.execEff (lb.router.decide req)

end Loopback

end Lanes.Prototype3A.Http
