/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Lib.Net.Url
public import Lanes.Web.Http.Grammar

/-!
Media types as RFC 9110 §8.3.1 writes them: `type/subtype`, then parameters, each a name and a
value that is a token or a quoted string (§5.6.2, §5.6.4, §5.6.6). The type, the subtype and the
parameters' names are case-insensitive and kept in lowercase; values keep their case. A name
may occur once (RFC 6838 §4.3). `format` writes a value back (`parse_format`), and
`parse_format_eq` is case-insensitivity: two media types that differ only in the case of their
type, subtype and names read the same.

The text is a field value, which has no whitespace at either end (RFC 9110 §5.5).
-/

@[expose] public section

namespace Lanes

structure MediaType where
  type : String
  subtype : String
  params : List (String × String) := []
  deriving DecidableEq, Repr

namespace MediaType

open Http (tokenChar ows isQdtext isQuotable quoted)

private def tokenGo (acc : List Char) : List Char → List Char × List Char
  | c :: rest => if tokenChar c then tokenGo (c :: acc) rest else (acc.reverse, c :: rest)
  | [] => (acc.reverse, [])

@[no_expose] def token (cs : List Char) : List Char × List Char := tokenGo [] cs

private theorem tokenGo_acc (acc : List Char) (cs : List Char) :
    tokenGo acc cs = (acc.reverse ++ (tokenGo [] cs).1, (tokenGo [] cs).2) := by
  induction cs generalizing acc with
  | nil => simp [tokenGo]
  | cons c rest ih =>
    simp only [tokenGo]
    split
    · rw [ih (c :: acc), ih [c]]
      simp [List.append_assoc]
    · simp

theorem token_nil : token [] = ([], []) := by rfl

theorem token_cons (c : Char) (rest : List Char) :
    token (c :: rest) = if tokenChar c then (c :: (token rest).1, (token rest).2) else ([], c :: rest) := by
  simp only [token, tokenGo]
  split
  · rw [tokenGo_acc]; simp
  · rfl

def skipWs : List Char → List Char
  | c :: rest => if ows c then skipWs rest else c :: rest
  | [] => []

def value : List Char → Option (List Char × List Char)
  | '"' :: rest => quoted rest
  | cs => if (token cs).1 = [] then none else some (token cs)

theorem length_skipWs_le (cs : List Char) : (skipWs cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [skipWs]
  | cons c rest ih =>
    simp only [skipWs]
    split
    · simp; omega
    · simp

theorem length_token_le (cs : List Char) : (token cs).2.length ≤ cs.length := by
  induction cs with
  | nil => simp [token_nil]
  | cons c rest ih =>
    rw [token_cons]
    split
    · simp; omega
    · simp

theorem length_quotedGo_le (acc cs : List Char) : ∀ {v r : List Char}, Http.quotedGo acc cs = some (v, r) →
    r.length < cs.length := by
  fun_induction Http.quotedGo acc cs <;> intro v r h
  · simp at h; simp [← h.2]
  · have := (by assumption : ∀ {v r : List Char}, Http.quotedGo _ _ = some (v, r) → r.length < _) h
    simp only [List.length_cons]; omega
  · simp at h
  · have := (by assumption : ∀ {v r : List Char}, Http.quotedGo _ _ = some (v, r) → r.length < _) h
    simp only [List.length_cons]; omega
  · simp at h
  · simp at h

theorem length_quoted_le (cs : List Char) : ∀ {v r : List Char}, quoted cs = some (v, r) →
    r.length < cs.length :=
  length_quotedGo_le [] cs

theorem length_value_le {cs v r : List Char} (h : value cs = some (v, r)) : r.length ≤ cs.length := by
  unfold value at h
  split at h
  · have := length_quoted_le _ h; simp; omega
  · split at h
    · cases h
    · simp only [Option.some.injEq] at h
      have := length_token_le cs
      rw [h] at this
      exact this

/-- Tail-recursive parameter parser after `;` and optional whitespace. -/
def parseParamsGo (acc : List (List Char × List Char)) (cs : List Char) :
    Option (List (List Char × List Char)) :=
  if cs = [] then some acc.reverse
  else
    match _h : skipWs cs with
    | ';' :: r =>
      match _ht : token (skipWs r) with
      | ([], _) => parseParamsGo acc (skipWs r)
      | (name, '=' :: r') =>
        match _hv : value r' with
        | some (v, r'') => parseParamsGo ((name, v) :: acc) r''
        | none => none
      | _ => none
    | _ => none
termination_by cs.length
decreasing_by
  all_goals
    have h1 := length_skipWs_le cs
    have h2 := length_skipWs_le r
    rw [_h] at h1
    simp only [List.length_cons] at h1
  · omega
  · have h3 := length_token_le (skipWs r)
    rw [_ht] at h3
    have h4 := length_value_le _hv
    simp only [List.length_cons] at h3
    omega

/-- Parameters, each after `;` and optional whitespace; an empty one is skipped (`a/b;;c=d`). -/
def parseParams (cs : List Char) : Option (List (List Char × List Char)) :=
  parseParamsGo [] cs

def parseRaw (cs : List Char) : Option MediaType :=
  match token cs with
  | (t, '/' :: r) =>
    (parseParams (token r).2).map fun ps =>
      { type := String.ofList (Url.lower t), subtype := String.ofList (Url.lower (token r).1),
        params := ps.map fun (n, v) => (String.ofList (Url.lower n), String.ofList v) }
  | _ => none

def isToken (s : String) : Bool := !s.isEmpty && s.toList.all tokenChar

def names (m : MediaType) : List String := m.params.map fun (n, _) => String.ofList (Url.lower n.toList)

/-- What `format` writes so that `parse` reads it: tokens, values a quoted string can hold, and
each name once in whatever case. -/
def valid (m : MediaType) : Bool :=
  isToken m.type && isToken m.subtype
    && m.params.all (fun (n, v) => isToken n && v.toList.all isQuotable) && m.names.Nodup

/-- The type, the subtype and the names in lowercase, which is how `parse` keeps them. -/
def lower (m : MediaType) : MediaType where
  type := String.ofList (Url.lower m.type.toList)
  subtype := String.ofList (Url.lower m.subtype.toList)
  params := m.params.map fun (n, v) => (String.ofList (Url.lower n.toList), v)

def parse (s : String) : Option MediaType :=
  (parseRaw s.toList).filter fun m => m.valid && m.lower == m

def quote (v : List Char) : List Char :=
  '"' :: v.flatMap (fun c => if c == '"' || c == '\\' then ['\\', c] else [c]) ++ ['"']

/-- A value as a token if it is one, else as a quoted string. -/
def valueChars (v : String) : List Char := if isToken v then v.toList else quote v.toList

def chars (m : MediaType) : List Char :=
  m.type.toList ++ '/' :: m.subtype.toList
    ++ m.params.flatMap fun (n, v) => ';' :: ' ' :: n.toList ++ '=' :: valueChars v

def format (m : MediaType) : String := String.ofList m.chars

end MediaType

end Lanes
