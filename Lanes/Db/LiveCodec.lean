/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Db.Version
public import Lanes.Db.Live
public import Lanes.Lib.Encoding.Base64

/-! # Pure wire text codecs for live DB values, changes, spans, and snapshot versions -/

@[expose] public section

namespace Lanes.Db.Live

open Lanes.Db.Sql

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

private def value? (s : String) : Option Value := do (← cell? s)

def splitChar (s : String) (c : Char) : List String :=
  (s.toList.splitOn c).map String.ofList

def change (c : Change) : String := "|".intercalate (c.table :: c.cells.map cell)

def change? (s : String) : Option Change :=
  match splitChar s '|' with
  | table :: cells => do some { table, cells := ← cells.mapM cell? }
  | [] => none

def cond : Sql.Cond → String
  | .eq v => "e" ++ value v
  | .ne v => "N" ++ value v
  | .gt v => "g" ++ value v
  | .ge v => "G" ++ value v
  | .lt v => "l" ++ value v
  | .le v => "L" ++ value v
  | .isNull => "Z"
  | .isNotNull => "z"
  | .like p => "k" ++ b64 p.toUTF8
  | .ilike p => "K" ++ b64 p.toUTF8
  | .anyOf vs => "m" ++ ",".intercalate (vs.map value)

@[no_expose] def cond? (s : String) : Option Sql.Cond :=
  match s.toList with
  | 'e' :: v => .eq <$> value? (String.ofList v)
  | 'N' :: v => .ne <$> value? (String.ofList v)
  | 'g' :: v => .gt <$> value? (String.ofList v)
  | 'G' :: v => .ge <$> value? (String.ofList v)
  | 'l' :: v => .lt <$> value? (String.ofList v)
  | 'L' :: v => .le <$> value? (String.ofList v)
  | ['Z'] => some .isNull
  | ['z'] => some .isNotNull
  | 'k' :: rest => do some (.like (← String.fromUTF8? (← Base64.decode .rawUrl (String.ofList rest))))
  | 'K' :: rest => do some (.ilike (← String.fromUTF8? (← Base64.decode .rawUrl (String.ofList rest))))
  | 'm' :: rest =>
    if rest.isEmpty then some (.anyOf [])
    else .anyOf <$> (splitChar (String.ofList rest) ',').mapM value?
  | _ => none

def span : Span → String
  | .key t k => "|".intercalate ("k" :: t :: k.map value)
  | .range t conds => "|".intercalate ("r" :: t :: conds.map fun (n, c) => s!"{n}:{cond c}")
  | .wholeTable t => "t|" ++ t

@[no_expose] def span? (s : String) : Option Span :=
  match splitChar s '|' with
  | "k" :: t :: k => do some (.key t (← k.mapM value?))
  | "r" :: t :: conds => do
    some (.range t (← conds.mapM fun c => match splitChar c ':' with
      | [n, c] => do some (← n.toNat?, ← cond? c)
      | _ => none))
  | ["t", t] => some (.wholeTable t)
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

end Lanes.Db.Live
