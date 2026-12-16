/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Data.Enum
public import Lanes.Data.Sample

/-!
`lanes_data structure …` and `lanes_data inductive …` declare a type and derive from the same
text what Lean's own deriving handlers cannot give an application that imports only `Std`:

- `ToJson` and `FromJson`, together, with `LawfulJson` and `NonNullJson`: a `Json.Codec` built
  from the pieces of `Lanes/Lib/Encoding/Fields.lean` and `Lanes/Lib/Encoding/Json/Derive.lean`,
  whose laws give the round trip; and `PlainJson`, when every field's type has it;
- `Enum`;
- `Sample`, the small values a search tries (`Lanes/Data/Sample.lean`);
- `LawfulBEq`: a `BEq` field by field, with its law, for a structure holding a function on an
  `Enum` type;
- a `TableCodec` (with `ColOf` column handles and `Index` secondary indexes), for a structure,
  from a `[unlogged] [live] table` line after `deriving`: the columns of `Lanes/Db/Columns.lean`,
  whose laws give the round trip.

Every other class in the `deriving` clause goes to Lean. The code a command writes names
`Lanes.Json` and `Lanes.Db`, which this file does not import: a file that derives them imports
them, as `import Lanes` does.

A deriving handler needs `Lean.Elab`, which an application must not link, and a macro sees only
syntax: so the declaration is written inside the command, which reads the fields from it.

Use it for every type an application stores, sends as JSON or names in a route: a row type with its
`table` line (`docs/SCHEMA.md`), a sum type of commands or errors, a request or reply body. Instead
of: `ToJson`/`FromJson` instances, a row codec or a `BEq` written by hand, or `Json.mkObj` in a
handler.
-/

@[expose] public section

namespace Lanes

/-- Metric/wire constructor tag name for a sum type (derived by `lanes_data`). -/
class TagName (α : Type) where
  tagName : α → String

/-- Metric label for an indexed command constructor (derived by `lanes_data`). -/
class CmdKind (Cmd : Type → Type v) where
  cmdKind : {R : Type} → Cmd R → String

/-- A type written as another that holds the same values: listed by listing the other. -/
@[instance_reducible] def Enum.ofEquiv {α β : Type} [Enum α] (f : α → β) (g : β → α)
    (h : ∀ b, f (g b) = b) : Enum β where
  all := (Enum.all (α := α)).map f
  complete b := h b ▸ List.mem_map_of_mem (Enum.complete (g b))

syntax lanesDataField :=
  ppLine (docComment)? atomic(ident " : ") term (" := " term)?
syntax lanesDataArgs := " (" ident+ " : " term (" := " term)? ")"
syntax lanesDataCtor := ppLine (docComment)? "| " rawIdent lanesDataArgs*
syntax lanesDataCmdCtor := ppLine (docComment)? "| " rawIdent lanesDataArgs* " : " term
syntax lanesDataDeriving := ppLine "deriving " ident,+
/-- A secondary index of a table, on some of its fields. -/
declare_syntax_cat lanesDataIndex (behavior := symbol)
/-- `index byOwner on owner, title`. -/
syntax ppLine &"index" ident (str)? &"on" ident,+ : lanesDataIndex
/-- `unique index byEmail on email`: no two rows have the same values in these fields. -/
syntax ppLine &"unique" &"index" ident (str)? &"on" ident,+ : lanesDataIndex
/-- `[unlogged] [live] table todos key id`: the table `todos`, whose primary key is these fields. -/
declare_syntax_cat lanesDataTable (behavior := symbol)
syntax ppLine &"table" ident (str)? &"key" ident,+ lanesDataIndex* : lanesDataTable
syntax ppLine &"live" &"table" ident (str)? &"key" ident,+ lanesDataIndex* : lanesDataTable
syntax ppLine &"unlogged" &"table" ident (str)? &"key" ident,+ lanesDataIndex* : lanesDataTable
syntax ppLine &"unlogged" &"live" &"table" ident (str)? &"key" ident,+ lanesDataIndex* : lanesDataTable
syntax ppLine &"live" &"unlogged" &"table" ident (str)? &"key" ident,+ lanesDataIndex* : lanesDataTable

syntax (name := lanesDataStructure) (docComment)? "lanes_data " "structure " ident
  bracketedBinder* " where" manyIndent(lanesDataField) (lanesDataDeriving)? (lanesDataTable)? :
  command

syntax (name := lanesDataInductive) (docComment)? "lanes_data " "inductive " ident
  bracketedBinder* " where" lanesDataCtor* (lanesDataDeriving)? : command

syntax (name := lanesDataCmd) (docComment)? "lanes_data " "inductive " ident
  " : " "Type" " → " "Type" " where" lanesDataCmdCtor* (lanesDataDeriving)? : command

syntax lanesDataSchemaTable :=
  ppLine (docComment)? ident (" : " term)?

syntax (name := lanesDataSchema) (docComment)? "lanes_data " &"schema " ident
  " where" manyIndent(lanesDataSchemaTable) : command

namespace Declare

open Lean

/-- The parameters of a declared type: binders for an instance, the arguments to apply it to,
and those that are types. -/
structure Params where
  binders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  args : Array Ident := #[]
  types : Array Ident := #[]
  implicits : Array Ident := #[]

meta def Params.apply (T : Ident) (p : Params) : MacroM (TSyntax `term) :=
  p.args.foldlM (init := (T : TSyntax `term)) fun acc x =>
    if p.implicits.any (·.getId == x.getId) then `($acc ($x:ident := $x))
    else `($acc $x)

meta def params (bs : Array (TSyntax `Lean.Parser.Term.bracketedBinder)) : MacroM Params :=
  bs.foldlM (init := {}) fun p b => do
    match b with
    | `(bracketedBinder| ($xs:ident* : Type)) =>
      return { p with binders := p.binders.push (← `(bracketedBinder| {$xs* : Type})),
                      args := p.args ++ xs, types := p.types ++ xs }
    | `(bracketedBinder| {$xs:ident* : Type}) =>
      return { p with binders := p.binders.push (← `(bracketedBinder| {$xs* : Type})),
                      args := p.args ++ xs, types := p.types ++ xs, implicits := p.implicits ++ xs }
    | `(bracketedBinder| ($xs:ident* : Type $u)) =>
      return { p with binders := p.binders.push (← `(bracketedBinder| {$xs* : Type $u})),
                      args := p.args ++ xs, types := p.types ++ xs }
    | `(bracketedBinder| {$xs:ident* : Type $u}) =>
      return { p with binders := p.binders.push (← `(bracketedBinder| {$xs* : Type $u})),
                      args := p.args ++ xs, types := p.types ++ xs, implicits := p.implicits ++ xs }
    | `(bracketedBinder| ($xs:ident* : $t)) =>
      return { p with binders := p.binders.push (← `(bracketedBinder| {$xs* : $t})),
                      args := p.args ++ xs }
    | `(bracketedBinder| {$xs:ident* : $t}) =>
      return { p with binders := p.binders.push (← `(bracketedBinder| {$xs* : $t})),
                      args := p.args ++ xs, implicits := p.implicits ++ xs }
    | _ => return { p with binders := p.binders.push ⟨b⟩ }

meta def classBinders (cls : Name) (xs : Array Ident) :
    MacroM (Array (TSyntax `Lean.Parser.Term.bracketedBinder)) :=
  xs.mapM fun x => `(bracketedBinder| [$(mkIdent cls) $x])

/-- Variables for the values of `xs`, named apart from every constant: a value bound to a name
that is also a constructor's would be read as the constructor in a pattern. -/
meta def fresh (xs : Array Ident) : MacroM (Array (TSyntax `term)) :=
  xs.mapM fun x => return mkIdent (← Macro.addMacroScope x.getId)

/-- `(a, b, c)` as nested pairs, as a term or a pattern; `()` when empty. -/
meta def tuple (xs : Array (TSyntax `term)) : MacroM (TSyntax `term) :=
  match xs.toList.reverse with
  | [] => `(())
  | last :: rest => rest.foldlM (fun acc x => `(($x, $acc))) last

/-- The parts of a nested pair `x` of `n` parts: `x.1`, `x.2.1`, …, `x.2.….2`. -/
meta def parts (x : TSyntax `term) : Nat → MacroM (Array (TSyntax `term))
  | 0 => pure #[]
  | 1 => pure #[x]
  | n + 2 => do return #[← `($x.1)] ++ (← parts (← `($x.2)) (n + 1))

/-- `f a (f b c)`, or `unit` when empty. -/
meta def nest (f : TSyntax `term → TSyntax `term → MacroM (TSyntax `term)) (unit : TSyntax `term)
    (xs : Array (TSyntax `term)) : MacroM (TSyntax `term) :=
  match xs.toList.reverse with
  | [] => pure unit
  | last :: rest => rest.foldlM (fun acc x => f x acc) last

meta def productType (ts : Array (TSyntax `term)) : MacroM (TSyntax `term) := do
  nest (fun t acc => `($t × $acc)) (← `(Unit)) ts

meta def sumType (ts : Array (TSyntax `term)) : MacroM (TSyntax `term) := do
  nest (fun t acc => `($t ⊕ $acc)) (← `(Empty)) ts

/-- The `k`th of `n` alternatives as nested `Sum.inl`/`Sum.inr` around `x`. -/
meta def inject (k n : Nat) (x : TSyntax `term) : MacroM (TSyntax `term) := do
  let inner ← if k + 1 == n then pure x else `(Sum.inl $x)
  (List.range k).foldlM (fun acc _ => `(Sum.inr $acc)) inner

meta def nameString (x : Ident) : String :=
  x.getId.eraseMacroScopes.toString (escape := false)

/-- `createdAt` as `created_at` and `userID` as `user_id`: the name PostgreSQL takes as it is. -/
meta def snake (s : String) : String :=
  let rec go (prev : Option Char) : List Char → List Char
    | [] => []
    | c :: rest =>
      let sep := match prev with
        | some p =>
          c.isUpper && p != '_' && (p.isLower || p.isDigit || (p.isUpper && rest.head?.any Char.isLower))
        | none => false
      let lower := c.toLower
      if sep then '_' :: lower :: go (some c) rest else lower :: go (some c) rest
  String.ofList (go none s.toList)

meta def stripRoot : Name → Name
  | .str .anonymous "_root_" => .anonymous
  | .str p s => .str (stripRoot p) s
  | .num p k => .num (stripRoot p) k
  | .anonymous => .anonymous

meta def classifyDeriving (n : Name) : Option Name :=
  match stripRoot n.eraseMacroScopes with
  | `ToJson | `Lanes.ToJson | `Json.ToJson | `Lanes.Json.ToJson => some `ToJson
  | `FromJson | `Lanes.FromJson | `Json.FromJson | `Lanes.Json.FromJson => some `FromJson
  | `Enum | `Lanes.Enum => some `Enum
  | `Sample | `Lanes.Sample => some `Sample
  | `LawfulBEq => some `LawfulBEq
  | `Scalar | `Db.Scalar | `Lanes.Db.Scalar => some `Scalar
  | `TableOf | `Db.TableOf | `Lanes.Db.TableOf => some `TableOf
  | `TagName | `Lanes.TagName => some `TagName
  | `CmdKind | `Lanes.CmdKind => some `CmdKind
  | _ => none

meta def splitDeriving (classes : Array Ident) : MacroM (Array Ident × Array Name) :=
  classes.foldlM (init := (#[], #[])) fun (lean, ours) (c : Ident) => do
    match classifyDeriving c.getId with
    | some `TableOf => Macro.throwErrorAt c "lanes_data: a table is declared by a line after \
        `deriving`: `table todos key id`, then `index byOwner on owner` lines"
    | some n => return (lean, ours.push n)
    | none => return (lean.push c, ours)

meta def leanDeriving (T : Ident) (classes : Array Ident) : MacroM (Array (TSyntax `command)) :=
  if classes.isEmpty then pure #[] else do
    let classes : Array (TSyntax `Lean.Parser.Command.derivingClass) := classes.map fun c =>
      ⟨mkNode `Lean.Parser.Command.derivingClass #[mkNullNode, c]⟩
    return #[← `(deriving instance $[$classes],* for $T:ident)]

/-- Whether to derive JSON: both `ToJson` and `FromJson`, or neither. -/
meta def wantsJson (ours : Array Name) : MacroM Bool := do
  match ours.contains `ToJson, ours.contains `FromJson with
  | true, true => return true
  | false, false => return false
  | _, _ => Macro.throwError "lanes_data: `ToJson` and `FromJson` are derived \
      together, with the law that one reads back what the other writes"

meta def strings (xs : Array String) : MacroM (TSyntax `term) := do
  let lits := xs.map Syntax.mkStrLit
  `(([$[$lits],*] : List String))

/-- That the names are distinct, by `decide` on the list, which holds no variable. -/
meta def distinct (xs : Array String) : MacroM (TSyntax `term) := do
  -- `id` gives the proof the type its place asks, which instance resolution matches unfolded.
  `((id (show List.Nodup $(← strings xs) by decide)))

/-- That no name of `xs` is one of `ys`. -/
meta def apart (xs ys : Array String) : MacroM (TSyntax `term) := do
  `((id (show (List.all $(← strings xs) fun t => !List.contains $(← strings ys) t) = true by decide)))

/-- Unwrap parentheses around a term syntax node. -/
meta def unwrapParen : Nat → Syntax → Syntax
  | 0, s => s
  | fuel + 1, s =>
    if s.getKind == `Lean.Parser.Term.paren then
      match s.getArgs[1]? with
      | some inner => unwrapParen fuel inner
      | none => s
    else s

/-- Whether `Option` is applied directly to type parameter `target` anywhere in `s`. -/
meta def directOptionArg (target : Name) (s : Syntax) : Bool :=
  go 1024 s
where
  go : Nat → Syntax → Bool
  | 0, _ => false
  | _, .missing | _, .atom .. | _, .ident .. => false
  | fuel + 1, .node _ kind args =>
    let hit :=
      if kind == `Lean.Parser.Term.app then
        let fnIsOption := match args[0]?.map (unwrapParen 64) with
          | some (.ident _ _ v _) =>
            let v := v.eraseMacroScopes
            v == `Option || v == `_root_.Option
          | _ => false
        if fnIsOption then
          let appArgs := args[1]?.map (·.getArgs) |>.getD #[]
          match appArgs[0]?.map (unwrapParen 64) with
          | some (.ident _ _ v _) => v.eraseMacroScopes == target
          | _ => false
        else false
      else false
    hit || args.any (go fuel)

set_option hygiene false in
/-- An object of the fields `(name, type)`, as `Lanes.Json.Fields`. -/
meta def fieldsOf (fields : Array (Ident × TSyntax `term)) :
    MacroM (TSyntax `term) := do
  let field := mkIdent `_root_.Lanes.Json.Fields.field
  let each ← fields.mapM fun (x, t) =>
    `(($field $(Syntax.mkStrLit (nameString x)) (β := $t)))
  nest (fun f acc => `(_root_.Lanes.Fields.pair $f $acc)) (← `(_root_.Lanes.Fields.unit)) each

set_option hygiene false in
/-- `T.jsonCodec`, and the instances made from it. A type parameter needs the JSON classes,
and `NonNullJson` when a field applies `Option` directly to it. `PlainJson` holds where the
codec's pieces are plain, which instance resolution finds at each use. -/
meta def jsonInstances (T : Ident) (p : Params) (types : Array (TSyntax `term))
    (codec : TSyntax `term) : MacroM (Array (TSyntax `command)) := do
  let applied ← p.apply T
  let name := mkIdentFrom T (T.getId ++ `jsonCodec)
  let cls (n : Name) := mkIdent (`_root_.Lanes ++ n)
  let optional := p.types.filter fun x =>
    types.any fun t => directOptionArg x.getId.eraseMacroScopes t.raw
  let ctx := p.binders ++ (← classBinders `_root_.Lanes.ToJson p.types)
    ++ (← classBinders `_root_.Lanes.FromJson p.types) ++ (← p.types.mapM fun x =>
      `(bracketedBinder| [$(cls `LawfulJson) $x]))
    ++ (← optional.mapM fun x => `(bracketedBinder| [$(cls `NonNullJson) $x]))
  let codecType := mkIdent `_root_.Lanes.Json.Codec
  return #[← `(def $name $ctx:bracketedBinder* : $codecType $applied := $codec),
    ← `(instance $ctx:bracketedBinder* : $(cls `ToJson) $applied := ⟨($name).1⟩),
    ← `(instance $ctx:bracketedBinder* : $(cls `FromJson) $applied := ⟨($name).2⟩),
    ← `(instance $ctx:bracketedBinder* : $(cls `LawfulJson) $applied := ⟨($name).3⟩),
    ← `(instance $ctx:bracketedBinder* : $(cls `NonNullJson) $applied := ⟨($name).4⟩),
    ← `(instance $ctx:bracketedBinder* [inst : _root_.Lanes.Json.Codec.Plain ($codec : $codecType $applied)] :
        $(cls `PlainJson) $applied := ⟨inst.plain⟩)]

set_option hygiene false in
meta def structCodec (fields : Array (Ident × TSyntax `term)) :
    MacroM (TSyntax `term) := do
  let names := fields.map (·.1)
  let r := mkIdent (← Macro.addMacroScope `r)
  let x := mkIdent (← Macro.addMacroScope `x)
  let projections ← names.mapM fun f => `($r.$f:ident)
  let values ← parts x names.size
  `($(mkIdent `_root_.Lanes.Json.Codec.object)
      (_root_.Lanes.Fields.map $(← fieldsOf fields) (fun $r => $(← tuple projections))
        (fun $x => { $[$names:ident := $values],* }) (fun _ => rfl))
      $(← distinct (names.map nameString)))

set_option hygiene false in
meta def sumCodec (T : Ident) (ctors : Array Ident)
    (fieldss : Array (Array (Ident × TSyntax `term))) : MacroM (TSyntax `term) := do
  let n := ctors.size
  if n == 0 then Macro.throwError "lanes_data: JSON needs at least one constructor"
  let alts ← (ctors.zip fieldss).mapM fun (ctor, fields) => do
    `($(mkIdent `_root_.Lanes.Json.Alts.ctor) $(Syntax.mkStrLit (nameString ctor)) $(← fieldsOf fields)
        $(← distinct (fields.map (nameString ·.1))))
  let tags := ctors.map nameString
  let mut sum := alts[n - 1]!
  for k in (List.range (n - 1)).reverse do
    sum ← `(_root_.Lanes.Alts.sum $(alts[k]!) $sum $(← apart #[tags[k]!] (tags.extract (k + 1) n)))
  let mut cases : Array (TSyntax `term) := #[]
  let mut backs : Array (TSyntax `term) := #[]
  let t := mkIdent (← Macro.addMacroScope `t)
  for k in [0:n] do
    let ctor := mkIdent (T.getId ++ ctors[k]!.getId)
    let vars ← fresh (fieldss[k]!.map (·.1))
    let injected ← inject k n (← tuple vars)
    cases := cases.push (← if vars.isEmpty then pure injected else `(fun $vars* => $injected))
    let values ← parts t vars.size
    backs := backs.push (← `(fun $t => $ctor $values*))
  let x0 := mkIdent (← Macro.addMacroScope `x)
  let x1 := mkIdent (← Macro.addMacroScope `x)
  let x2 := mkIdent (← Macro.addMacroScope `x)
  let back ← nest (fun f acc => `(Sum.elim $f $acc)) (← `(fun $x0 => nomatch $x0)) backs
  let casesOn := mkIdent (T.getId ++ `casesOn)
  `($(mkIdent `_root_.Lanes.Json.Codec.ofAlts)
      (_root_.Lanes.Alts.map $sum (fun $x1 => $casesOn:ident (motive := fun _ => _) $x1 $cases*) $back
        (by intro $x2:ident; cases $x2:ident <;> rfl)))

meta def conjunction (cs : Array (TSyntax `term)) : MacroM (TSyntax `term) :=
  match cs.toList with
  | [] => `(true)
  | c :: cs => cs.foldlM (fun acc c => `($acc && $c)) c

meta def fieldwise (fields : Array Ident) (a b : Ident) : MacroM (TSyntax `term) := do
  conjunction (← fields.mapM fun f => `($a.$f:ident == $b.$f:ident))

/-- The type parameters that `fieldwise` needs only `BEq` of: each is the whole type of a field
and inside no other. The rest need `DecidableEq`, which is what derived types compare with. -/
meta def comparedByBEq (p : Params) (types : Array (TSyntax `term)) : Array Ident :=
  p.types.filter fun x =>
    types.any (fun t => t.raw.isIdent && t.raw.getId == x.getId)
      && !types.any fun t => !t.raw.isIdent && (t.raw.find? (·.getId == x.getId)).isSome

/-- Binder names introduced by a binder syntax node. -/
meta def binderNames (s : Syntax) : Array Name :=
  if s.isIdent then #[s.getId.eraseMacroScopes]
  else match s.getKind with
    | `Lean.Parser.Term.explicitBinder
    | `Lean.Parser.Term.implicitBinder
    | `Lean.Parser.Term.strictImplicitBinder =>
      (s.getArgs[1]?.map (·.getArgs) |>.getD #[]).filterMap fun a =>
        if a.isIdent then some a.getId.eraseMacroScopes else none
    | `Lean.Parser.Term.binderIdent =>
      match s.getArgs[0]? with
      | some a => if a.isIdent then #[a.getId.eraseMacroScopes] else #[]
      | none => #[]
    | _ => #[]

/-- Whether `target` appears free (unshadowed by subtype, lambda, or forall binders) in `s`. -/
meta def hasFreeIdent (target : Name) (s : Syntax) : Bool :=
  go 1024 #[] s
where
  go : Nat → Array Name → Syntax → Bool
  | 0, _, _ => false
  | _, _, .missing | _, _, .atom .. => false
  | _, bound, .ident _ _ val _ =>
    let root := val.eraseMacroScopes.getRoot
    root == target && !bound.contains root
  | fuel + 1, bound, .node _ kind args =>
    let anyIn (b : Array Name) (xs : List Syntax) : Bool := xs.any (go fuel b)
    if kind == `«term{_:_//_}» || kind == `Lean.Parser.Term.subtype then
      let bound' := bound ++ (args[1]?.map binderNames |>.getD #[])
      anyIn bound (args[2]?.toList) || anyIn bound' (args[4]?.toList)
    else if kind == `«term{_//_}» then
      let bound' := bound ++ (args[1]?.map binderNames |>.getD #[])
      anyIn bound' (args[3]?.toList)
    else if kind == `Lean.Parser.Term.basicFun then
      let bs := args[0]?.map (·.getArgs) |>.getD #[]
      let bound' := bs.foldl (fun acc b => acc ++ binderNames b) bound
      let binderTypes := bs.toList.filterMap fun b =>
        match b.getKind with
        | `Lean.Parser.Term.explicitBinder
        | `Lean.Parser.Term.implicitBinder
        | `Lean.Parser.Term.strictImplicitBinder => b.getArgs[2]?
        | _ => none
      anyIn bound binderTypes || anyIn bound' (args[1]?.toList ++ args[3]?.toList)
    else if kind == `Lean.Parser.Term.depArrow then
      let bound' := bound ++ (args[0]?.map binderNames |>.getD #[])
      let ty := args[0]?.bind (·.getArgs[2]?)
      anyIn bound ty.toList || anyIn bound' (args[2]?.toList)
    else if kind == `Lean.Parser.Term.forall then
      let bs := args[1]?.map (·.getArgs) |>.getD #[]
      let bound' := bs.foldl (fun acc b => acc ++ binderNames b) bound
      let tys := bs.toList.filterMap (·.getArgs[2]?)
      anyIn bound tys || anyIn bound' (args[4]?.toList)
    else
      anyIn bound args.toList

/-- What `lanes_data` derives takes each field by its type alone, so it refuses a field whose
type names an earlier one, such as a proof about it. -/
meta def independent (ours : Array Name) (names : Array Ident) (types : Array (TSyntax `term)) :
    MacroM Unit := do
  if ours.isEmpty then return
  for h : k in [0:types.size] do
    let named? := names.extract 0 k |>.find? fun n =>
      hasFreeIdent n.getId.eraseMacroScopes types[k].raw
    if let some named := named? then
      let classes := ", ".intercalate (ours.toList.map fun c => s!"`{c}`")
      Macro.throwErrorAt types[k] s!"lanes_data: this type names `{named.getId}`, and \
        {classes} takes each field by its type alone. Put the property in the type of \
        `{named.getId}` instead, as a subtype `\{x : α // p x}`, or both in a sigma type."

meta def enum (p : Params) (applied : TSyntax `term) (code : TSyntax `term)
    (to back : TSyntax `term) : MacroM (TSyntax `command) := do
  let instBinders := p.binders ++ (← classBinders ``Lanes.Enum p.types)
  `(instance $instBinders:bracketedBinder* : Lanes.Enum $applied :=
      Lanes.Enum.ofEquiv (α := $code) $back $to (by intro x; cases x <;> rfl))

meta def sample (p : Params) (applied code back : TSyntax `term) (kinds : Array (TSyntax `term)) :
    MacroM (TSyntax `command) := do
  let instBinders := p.binders ++ (← classBinders ``Lanes.Sample p.types)
  `(instance $instBinders:bracketedBinder* : Lanes.Sample $applied :=
      Lanes.Sample.ofEquiv (α := $code) $back $kinds*)

/-- A constructor's arguments, one by one: the name and the type. -/
meta def ctorArgs (groups : Array (TSyntax `Lanes.lanesDataArgs)) :
    MacroM (Array (Ident × TSyntax `term)) :=
  groups.foldlM (init := #[]) fun acc g => do
    match g with
    | `(lanesDataArgs| ($xs* : $t $[:= $_d]?)) => return acc ++ xs.map fun x => (x, t)
    | _ => Macro.throwUnsupported

/-- A group of arguments as a binder of `inductive`. -/
meta def ctorBinder (g : TSyntax `Lanes.lanesDataArgs) :
    MacroM (TSyntax `Lean.Parser.Term.bracketedBinder) := do
  match g with
  | `(lanesDataArgs| ($xs* : $t)) => `(bracketedBinder| ($xs* : $t))
  | `(lanesDataArgs| ($xs* : $t := $d)) => `(bracketedBinder| ($xs* : $t := $d))
  | _ => Macro.throwUnsupported

/-- The position of field `x` among the columns. -/
meta def position (columns : Array Ident) (x : Ident) : MacroM Nat :=
  match columns.findIdx? (·.getId == x.getId) with
  | some k => pure k
  | none => Macro.throwErrorAt x s!"lanes_data: the structure has no field `{x.getId}`"

/-- Reject duplicate identifiers in a key or index column list. -/
meta def checkNoDupIdents (fmt : Ident → String) (xs : Array Ident) : MacroM Unit := do
  let mut seen : Array Name := #[]
  for x in xs do
    let n := x.getId.eraseMacroScopes
    if seen.contains n then
      Macro.throwErrorAt x (fmt x)
    seen := seen.push n

meta def mkDoc (s : String) : TSyntax `Lean.Parser.Command.docComment :=
  ⟨Lean.mkNode `Lean.Parser.Command.docComment #[
    mkAtom "/--",
    Lean.mkNode `Lean.Parser.Command.commentBody #[mkAtom (" " ++ s ++ " "), mkAtom "-/"]
  ]⟩

set_option hygiene false in
/-- Build a nested `Lanes.Db.RowCodec` expression for `(name, type)` pairs. -/
meta def columnsOf (cols : Array (Ident × TSyntax `term)) : MacroM (TSyntax `term) := do
  let each ← cols.mapM fun (x, t) =>
    `((_root_.Lanes.Db.RowCodec.column $(Syntax.mkStrLit (snake (nameString x))) (β := $t)))
  nest (fun c acc => `(_root_.Lanes.Db.RowCodec.pair $c $acc)) (← `(_root_.Lanes.Db.RowCodec.unit)) each

set_option hygiene false in
/-- The table codec a `table` line declares, its secondary indexes, and its typed column handles
(`table.col.<field>`). The columns are the key's fields, then the others in their order. A name in
PostgreSQL is the Lean name in `snake_case`; a string after the Lean name gives another. -/
meta def table (T : Ident) (p : Params) (fields : Array (Ident × TSyntax `term))
    (clause : TSyntax `lanesDataTable) : MacroM (Array (TSyntax `command)) := do
  let (unlogged, live, name, sql, keys, indexes) ← match clause with
    | `(lanesDataTable| table $name $[$sql]? key $keys,* $indexes*) =>
      pure (false, false, name, sql, keys, indexes)
    | `(lanesDataTable| live table $name $[$sql]? key $keys,* $indexes*) =>
      pure (false, true, name, sql, keys, indexes)
    | `(lanesDataTable| unlogged table $name $[$sql]? key $keys,* $indexes*) =>
      pure (true, false, name, sql, keys, indexes)
    | `(lanesDataTable| unlogged live table $name $[$sql]? key $keys,* $indexes*) =>
      pure (true, true, name, sql, keys, indexes)
    | `(lanesDataTable| live unlogged table $name $[$sql]? key $keys,* $indexes*) =>
      pure (true, true, name, sql, keys, indexes)
    | _ => Macro.throwUnsupported
  let unloggedExpr ← if unlogged then `(true) else `(false)
  let liveExpr ← if live then `(true) else `(false)
  unless p.args.isEmpty do
    Macro.throwErrorAt clause "lanes_data: a table's type has no parameters"
  let keys := keys.getElems
  checkNoDupIdents (fun k => s!"lanes_data: duplicate key column `{k.getId}`") keys
  for k in keys do discard <| position (fields.map (·.1)) k
  let keyCols := keys.filterMap (fun k => fields.find? (·.1.getId == k.getId))
  let others := fields.filter fun (x, _) => !keys.any (·.getId == x.getId)
  let columns := keyCols ++ others
  let names := columns.map (·.1)
  let mut seenColSql : Array String := #[]
  for f in names do
    let colSql := snake (nameString f)
    if seenColSql.contains colSql then
      Macro.throwErrorAt f s!"lanes_data: duplicate SQL column name `{colSql}`"
    seenColSql := seenColSql.push colSql
  let sqlName := sql.map (·.getString) |>.getD (snake (nameString name))
  let mut cmds := #[]
  let mut idents := #[]
  let mut seenLeanDefs : Array Name := #[`col, `table_name, `table_keyOf_toRow, `keyOf_eq, `encodeKey_eq]
  let mut seenIdxSql : Array String := #[]
  for i in indexes do
    let (u, idx, isql, on) ← match i with
      | `(lanesDataIndex| index $idx $[$isql]? on $on,*) => pure (false, idx, isql, on)
      | `(lanesDataIndex| unique index $idx $[$isql]? on $on,*) => pure (true, idx, isql, on)
      | _ => Macro.throwUnsupported
    let idxName := idx.getId.eraseMacroScopes
    if idxName == `col then
      Macro.throwErrorAt idx s!"lanes_data: index name `{idx.getId}` is reserved"
    if seenLeanDefs.contains idxName then
      Macro.throwErrorAt idx s!"lanes_data: duplicate or colliding index name `{idx.getId}`"
    seenLeanDefs := seenLeanDefs.push idxName
    let onElems := on.getElems
    checkNoDupIdents (fun x => s!"lanes_data: duplicate column `{x.getId}` in index `{idx.getId}`") onElems
    let positions ← onElems.mapM fun x => return Syntax.mkNumLit (toString (← position names x))
    let ident := mkIdentFrom idx (name.getId ++ idx.getId)
    let isql := isql.map (·.getString) |>.getD (snake (nameString idx))
    if seenIdxSql.contains isql then
      Macro.throwErrorAt idx s!"lanes_data: duplicate SQL index name `{isql}`"
    seenIdxSql := seenIdxSql.push isql
    let unique ← if u then `(true) else `(false)
    let idxDoc := mkDoc s!"Secondary index `{isql}` on table `{sqlName}` (generated by `lanes_data`)."
    cmds := cmds.push (← `($idxDoc:docComment def $ident : _root_.Lanes.Db.Sql.Index :=
      { name := $(Syntax.mkStrLit isql), columns := [$[$positions],*], unique := $unique }))
    let idxNameIdent := mkIdentFrom idx (name.getId ++ idx.getId ++ `name_eq)
    cmds := cmds.push (← `(@[simp, grind =] theorem $idxNameIdent :
      ($ident).name = $(Syntax.mkStrLit isql) := rfl))
    idents := idents.push ident
  let product ← columnsOf columns
  let r := mkIdent (← Macro.addMacroScope `r)
  let x := mkIdent (← Macro.addMacroScope `x)
  let projections ← names.mapM fun f => `($r.$f:ident)
  let values ← parts x names.size
  let indexTerms : Array (TSyntax `term) := idents.map (⟨·.raw⟩)
  let keyType ← productType (keyCols.map (·.2))
  let rk := mkIdent (← Macro.addMacroScope `r)
  let keyProjs ← (keyCols.map (·.1)).mapM fun f => `($rk.$f:ident)
  let tblDoc := mkDoc s!"Table codec for `{nameString T}` in SQL table `{sqlName}` (generated by `lanes_data`)."
  cmds := cmds.push (← `($tblDoc:docComment def $name : _root_.Lanes.Db.TableCodec $keyType $T :=
    _root_.Lanes.Db.RowCodec.tableCodec
      (_root_.Lanes.Db.RowCodec.map $product (fun $r => $(← tuple projections))
        (fun $x => { $[$names:ident := $values],* }) (fun _ => rfl) (fun _ => rfl))
      $(Syntax.mkStrLit sqlName) $(Syntax.mkNumLit (toString keys.size)) [$[$indexTerms],*]
      $unloggedExpr $(← columnsOf keyCols) (fun $rk => $(← tuple keyProjs)) (fun _ => rfl)
      (live := $liveExpr)))
  let tableNameIdent := mkIdentFrom name (name.getId ++ `table_name)
  cmds := cmds.push (← `(@[simp, grind =] theorem $tableNameIdent :
    ($name).table.name = $(Syntax.mkStrLit sqlName) := rfl))
  let rt := mkIdent (← Macro.addMacroScope `r)
  let keyRowVals ← (keyCols.map (·.1)).mapM fun f => `(_root_.Lanes.Db.ColumnValue.toValue $rt.$f:ident)
  let tableKeyOfIdent := mkIdentFrom name (name.getId ++ `table_keyOf_toRow)
  cmds := cmds.push (← `(@[simp, grind =] theorem $tableKeyOfIdent ($rt : $T) :
    ($name).table.keyOf (($name).toRow $rt) = [$[$keyRowVals],*] := rfl))
  let rk2 := mkIdent (← Macro.addMacroScope `r)
  let keyProjs2 ← (keyCols.map (·.1)).mapM fun f => `($rk2.$f:ident)
  let keyKeyOfIdent := mkIdentFrom name (name.getId ++ `keyOf_eq)
  cmds := cmds.push (← `(@[simp, grind =] theorem $keyKeyOfIdent ($rk2 : $T) :
    ($name).keyOf $rk2 = $(← tuple keyProjs2) := rfl))
  let kv := mkIdent (← Macro.addMacroScope `k)
  let kvParts ← parts kv keyCols.size
  let keyEncVals ← kvParts.mapM fun p => `(_root_.Lanes.Db.ColumnValue.toValue $p)
  let keyEncodeIdent := mkIdentFrom name (name.getId ++ `encodeKey_eq)
  cmds := cmds.push (← `(@[simp, grind =] theorem $keyEncodeIdent ($kv : $keyType) :
    ($name).encodeKey $kv = [$[$keyEncVals],*] := rfl))
  let allFieldNames := fields.map (·.1)
  for h : k in [0:columns.size] do
    let (f, ty) := columns[k]
    let colIdent := mkIdentFrom f (name.getId ++ `col ++ f.getId)
    let colIndexIdent := mkIdentFrom f (name.getId ++ `col ++ f.getId ++ `index_eq)
    let colSql := snake (nameString f)
    let rCol := mkIdent (← Macro.addMacroScope `r)
    let vCol := mkIdent (← Macro.addMacroScope `v)
    let setFieldVals ← allFieldNames.mapM fun g =>
      if g.getId == f.getId then pure (vCol : TSyntax `term) else `($rCol.$g:ident)
    let colDoc := mkDoc s!"Typed column `{colSql}` of table `{sqlName}` for `WHERE`, `ORDER BY`, `SET`, and aggregates (generated by `lanes_data`)."
    cmds := cmds.push (← `($colDoc:docComment def $colIdent : _root_.Lanes.Db.Column $name $ty :=
      _root_.Lanes.Db.Column.of $name $(Syntax.mkNumLit (toString k)) $(Syntax.mkStrLit colSql)
        (fun $rCol => $rCol.$f:ident)
        (fun $rCol $vCol => { $[$allFieldNames:ident := $setFieldVals],* })
        (fun _ => rfl) (fun _ _ => rfl) (by decide)))
    cmds := cmds.push (← `(@[simp, grind =] theorem $colIndexIdent :
      ($colIdent).index = $(Syntax.mkNumLit (toString k)) := rfl))
  return cmds

set_option hygiene false in
/-- Derive `Lanes.Db.Scalar` for a finite nullary enum, stored as its constructor name in `TEXT`. -/
meta def enumScalar (T : Ident) (p : Params) (ctors : Array Ident)
    (fieldss : Array (Array (Ident × TSyntax `term))) : MacroM (TSyntax `command) := do
  unless p.args.isEmpty do
    Macro.throwErrorAt T "lanes_data: `Scalar` is derived only for a type with no parameters"
  if ctors.isEmpty then
    Macro.throwErrorAt T "lanes_data: `Scalar` needs at least one constructor"
  for k in [0:ctors.size] do
    unless fieldss[k]!.isEmpty do
      Macro.throwErrorAt ctors[k]!
        "lanes_data: `Scalar` is derived only for finite enums whose constructors take no arguments"
  let tags := ctors.map nameString
  let toVals ← tags.mapM fun tag => `(_root_.Lanes.Db.Sql.Value.text $(Syntax.mkStrLit tag))
  let s := mkIdent (← Macro.addMacroScope `s)
  let x := mkIdent (← Macro.addMacroScope `x)
  let a := mkIdent (← Macro.addMacroScope `a)
  let v := mkIdent (← Macro.addMacroScope `v)
  let h := mkIdent (← Macro.addMacroScope `h)
  let s2 := mkIdent (← Macro.addMacroScope `s)
  let mut ofExpr ← `(none)
  for k in (List.range ctors.size).reverse do
    let ctor := mkIdent (T.getId ++ ctors[k]!.getId)
    let tag := Syntax.mkStrLit tags[k]!
    ofExpr ← `(if $s == $tag then some $ctor else $ofExpr)
  let casesOn := mkIdent (T.getId ++ `casesOn)
  `(instance : _root_.Lanes.Db.Scalar $T where
      ty := .text
      toValue := fun $x => $casesOn:ident (motive := fun _ => _root_.Lanes.Db.Sql.Value) $x $toVals*
      ofValue
        | .text $s => $ofExpr
        | _ => none
      ofValue_toValue := fun $a => by cases $a:ident <;> rfl
      toValue_ofValue := fun {$v $a} $h => by
        cases $v:ident with
        | text $s2 =>
          simp only at $h:ident
          repeat (split at $h:ident <;> try (cases $h:ident; simp_all))
          cases $h:ident
        | _ => cases $h:ident
      ofValue_null := rfl)

end Declare

open Lean Declare in
macro_rules
  | `(lanesDataStructure|
      $[$doc:docComment]? lanes_data structure $T $bs:bracketedBinder* where
        $[$[$fdocs:docComment]? $fields : $types $[:= $defaults]?]*
        $[deriving $classes,*]? $[$tableClause:lanesDataTable]?) => do
    let p ← params bs
    let (lean, ours) ← splitDeriving (classes.map (·.getElems) |>.getD #[])
    if ours.contains `Scalar then
      Macro.throwError "lanes_data: `Scalar` is derived for finite nullary inductives only; \
        use `Db.Scalar.ofIso` for a single-field wrapper structure"
    independent (if tableClause.isSome then ours.push `TableOf else ours) fields types
    let applied ← p.apply T
    let decl ← `(command| $[$doc:docComment]? structure $T:ident $bs:bracketedBinder* where
      $[$[$fdocs:docComment]? $fields:ident : $types $[:= $defaults]?]*)
    let mut cmds := #[decl] ++ (← leanDeriving T lean)
    if ← wantsJson ours then
      cmds := cmds ++ (← jsonInstances T p types (← structCodec (fields.zip types)))
    if ours.contains `Enum then
      let r := mkIdent (← Macro.addMacroScope `r)
      let projections ← fields.mapM fun f => `($r.$f:ident)
      let values ← fresh fields
      cmds := cmds.push (← enum p applied (← productType types)
        (← `(fun $r => $(← tuple projections)))
        (← `(fun $(← tuple values) => { $[$fields:ident := $values],* })))
    if ours.contains `Sample then
      let values ← fresh fields
      cmds := cmds.push (← sample p applied (← productType types)
        (← `(fun $(← tuple values) => { $[$fields:ident := $values],* })) #[])
    if ours.contains `LawfulBEq then
      let a := mkIdent (← Macro.addMacroScope `a)
      let b := mkIdent (← Macro.addMacroScope `b)
      let same ← fieldwise fields a b
      let sameSelf ← fieldwise fields a a
      let beqTypes := comparedByBEq p types
      let eqTypes := p.types.filter fun x => !beqTypes.contains x
      let ctx := p.binders ++ (← classBinders ``DecidableEq eqTypes)
        ++ (← classBinders ``BEq beqTypes)
      let lawCtx := ctx ++ (← classBinders ``LawfulBEq beqTypes)
      cmds := cmds ++ #[
        ← `(instance $ctx:bracketedBinder* : BEq $applied := ⟨fun $a $b => $same⟩),
        ← `(instance $lawCtx:bracketedBinder* : LawfulBEq $applied where
              rfl := by intro $a:ident; change $sameSelf = true; simp
              eq_of_beq := by
                intro $a:ident $b:ident h
                change $same = true at h
                cases $a:ident; cases $b:ident; simpa [and_assoc, Subtype.ext_iff] using h)]
    if let some clause := tableClause then
      cmds := cmds ++ (← table T p (fields.zip types) clause)
    return mkNullNode (cmds.map (·.raw))

open Lean Declare in
macro_rules
  | `(lanesDataInductive|
      $[$doc:docComment]? lanes_data inductive $T $bs:bracketedBinder* where
        $[$[$cdocs:docComment]? | $ctors $argss*]* $[deriving $classes,*]?) => do
    let p ← params bs
    let (lean, ours) ← splitDeriving (classes.map (·.getElems) |>.getD #[])
    let applied ← p.apply T
    let binders ← argss.mapM (·.mapM ctorBinder)
    let decl ← `(command| $[$doc:docComment]? inductive $T $bs:bracketedBinder* where
      $[$[$cdocs:docComment]? | $ctors:ident $binders*]*)
    let mut cmds := #[decl] ++ (← leanDeriving T lean)
    let fieldss ← argss.mapM ctorArgs
    let args : Array (Array Ident) := fieldss.map (·.map (·.1))
    let argTypes : Array (Array (TSyntax `term)) := fieldss.map (·.map (·.2))
    for fields in fieldss do
      independent ours (fields.map (·.1)) (fields.map (·.2))
    if ← wantsJson ours then
      cmds := cmds ++ (← jsonInstances T p argTypes.flatten (← sumCodec T ctors fieldss))
    if ours.contains `Enum || ours.contains `Sample then
      let n := ctors.size
      let mut cases : Array (TSyntax `term) := #[]
      let mut names : Array (TSyntax `term) := #[]
      let mut backs : Array (TSyntax `term) := #[]
      for k in [0:n] do
        let ctor := mkIdent (T.getId ++ ctors[k]!.getId)
        let vars ← fresh args[k]!
        let injected ← inject k n (← tuple vars)
        cases := cases.push (← if vars.isEmpty then pure injected
          else `(fun $vars* => $injected))
        backs := backs.push (← `(fun $(← tuple vars) => $ctor $vars*))
        let name := Syntax.mkStrLit (nameString ctors[k]!)
        names := names.push (← if vars.isEmpty then pure ⟨name.raw⟩ else `(fun $vars* => $name))
      let back ← nest (fun f acc => `(Sum.elim $f $acc)) (← `(fun x => nomatch x)) backs
      let casesOn := mkIdent (T.getId ++ `casesOn)
      let code ← sumType (← argTypes.mapM productType)
      if ours.contains `Enum then
        cmds := cmds.push (← enum p applied code
          (← `(fun x => $casesOn:ident (motive := fun _ => _) x $cases*)) back)
      if ours.contains `Sample then
        cmds := cmds.push (← sample p applied code back
          #[← strings (ctors.map nameString),
            ← `(fun x => $casesOn:ident (motive := fun _ => String) x $names*)])
    if ours.contains `TagName then
      let n := ctors.size
      let mut names : Array (TSyntax `term) := #[]
      for k in [0:n] do
        let vars ← fresh args[k]!
        let name := Syntax.mkStrLit (nameString ctors[k]!)
        names := names.push (← if vars.isEmpty then pure ⟨name.raw⟩ else `(fun $vars* => $name))
      let casesOn := mkIdent (T.getId ++ `casesOn)
      let x := mkIdent (← Macro.addMacroScope `x)
      cmds := cmds.push (← `(instance $p.binders:bracketedBinder* : _root_.Lanes.TagName $applied where
        tagName := fun $x => $casesOn:ident (motive := fun _ => String) $x $names*))
    if ours.contains `Scalar then
      cmds := cmds.push (← enumScalar T p ctors fieldss)
    if ours.contains `LawfulBEq then
      Macro.throwError "lanes_data: `LawfulBEq` is derived for a structure only"
    if ours.contains `CmdKind then
      Macro.throwError "lanes_data: `CmdKind` is derived for indexed `: Type → Type` inductives; use `TagName` for plain sum types"
    return mkNullNode (cmds.map (·.raw))

open Lean Declare in
macro_rules
  | `(lanesDataCmd|
      $[$doc:docComment]? lanes_data inductive $T : Type → Type where
        $[$[$cdocs:docComment]? | $ctors $argss* : $rets]* $[deriving $classes,*]?) => do
    let (lean, ours) ← splitDeriving (classes.map (·.getElems) |>.getD #[])
    let binders ← argss.mapM (·.mapM ctorBinder)
    let decl ← `(command| $[$doc:docComment]? inductive $T : Type → Type where
      $[$[$cdocs:docComment]? | $ctors:ident $binders* : $rets]*)
    let mut cmds := #[decl] ++ (← leanDeriving T lean)
    if ours.contains `CmdKind then
      let fieldss ← argss.mapM ctorArgs
      let args : Array (Array Ident) := fieldss.map (·.map (·.1))
      let mut names : Array (TSyntax `term) := #[]
      for k in [0:ctors.size] do
        let vars ← fresh args[k]!
        let name := Syntax.mkStrLit (nameString ctors[k]!)
        names := names.push (← if vars.isEmpty then pure ⟨name.raw⟩ else `(fun $vars* => $name))
      let casesOn := mkIdent (T.getId ++ `casesOn)
      let x := mkIdent (← Macro.addMacroScope `x)
      cmds := cmds.push (← `(instance : _root_.Lanes.CmdKind $T where
        cmdKind := fun {_} $x => $casesOn:ident (motive := fun _ _ => String) $x $names*))
    return mkNullNode (cmds.map (·.raw))

namespace Declare

open Lean

meta inductive SchemaEntryKind where
  | table (codec : TSyntax `term)
  | queue (work : TSyntax `term) (sqlName : String)
  | idempotencyKeys (answer : TSyntax `term) (sqlName : String)
  deriving Inhabited

meta def classifySchemaWrapper (n : Name) : Option Name :=
  match stripRoot n.eraseMacroScopes with
  | `Queue | `Jobs.Queue | `Db.Jobs.Queue | `Lanes.Db.Jobs.Queue => some `Queue
  | `IdempotencyKeys | `Db.IdempotencyKeys | `Lanes.Db.IdempotencyKeys => some `IdempotencyKeys
  | _ => none

meta def parseSchemaEntry (f : Ident) (desc : TSyntax `term) : MacroM SchemaEntryKind := do
  let inner : TSyntax `term := ⟨unwrapParen 64 desc.raw⟩
  match inner with
  | `($fn:ident $arg:term) =>
    match classifySchemaWrapper fn.getId with
    | some `Queue => return .queue arg (snake (nameString f))
    | some `IdempotencyKeys => return .idempotencyKeys arg (snake (nameString f))
    | _ => return .table desc
  | `($fn:ident $arg:term $sql:str) =>
    match classifySchemaWrapper fn.getId with
    | some `Queue => return .queue arg sql.getString
    | some `IdempotencyKeys => return .idempotencyKeys arg sql.getString
    | _ => return .table desc
  | _ => return .table desc

set_option hygiene false in
meta def schemaCmd (doc : Option (TSyntax `Lean.Parser.Command.docComment)) (T : Ident)
    (tdocs : Array (Option (TSyntax `Lean.Parser.Command.docComment)))
    (fields : Array Ident) (tblDescs : Array (TSyntax `term)) : MacroM (TSyntax `command) := do
  checkNoDupIdents (fun f => s!"lanes_data schema: duplicate table field `{f.getId}`") fields
  let entries ← (fields.zip tblDescs).mapM fun (f, desc) => parseSchemaEntry f desc
  let mut seenCodecIds : Array Name := #[]
  for tbl in tblDescs do
    if tbl.raw.isIdent then
      let id := tbl.raw.getId.eraseMacroScopes
      if seenCodecIds.contains id then
        Macro.throwErrorAt tbl s!"lanes_data schema: duplicate table `{tbl.raw.getId}`"
      seenCodecIds := seenCodecIds.push id
  let emptyVal ← `(∅)
  let defaults := fields.map fun _ => emptyVal
  let mut preCmds : Array (TSyntax `command) := #[]
  let mut codecIdents : Array Ident := #[]
  let mut fieldTypes : Array (TSyntax `term) := #[]
  let mut hashBinders : Array (TSyntax `Lean.Parser.Term.bracketedBinder) := #[]
  for h : i in [0:fields.size] do
    let f := fields[i]
    let tbl : TSyntax `term ← match entries[i]! with
      | .table codec => pure codec
      | .queue _ sqlName => `(_root_.Lanes.Db.Jobs.JobRow.tableCodec $(Syntax.mkStrLit sqlName))
      | .idempotencyKeys _ sqlName => `(_root_.Lanes.Db.IdempotencyKeys.Entry.tableCodec $(Syntax.mkStrLit sqlName))
    let cid := mkIdentFrom f (T.getId ++ Name.mkSimple (nameString f ++ "Codec"))
    let cdoc := mkDoc s!"Table codec for `{nameString T}.{nameString f}` (generated by `lanes_data schema`)."
    preCmds := preCmds.push (← `($cdoc:docComment abbrev $cid := $tbl))
    codecIdents := codecIdents.push cid
    fieldTypes := fieldTypes.push (← `(_root_.Lanes.Db.TableMap (_root_.Lanes.Db.TableCodec.KeyType $cid) (_root_.Lanes.Db.TableCodec.RowType $cid)))
    let k ← `(_root_.Lanes.Db.TableCodec.KeyType $cid)
    let v ← `(_root_.Lanes.Db.TableCodec.RowType $cid)
    hashBinders := hashBinders.push (← `(bracketedBinder| [Hashable $k]))
    hashBinders := hashBinders.push (← `(bracketedBinder| [Hashable $v]))
  let structDecl ← `(command| $[$doc:docComment]? structure $T:ident where
    $[$[$tdocs:docComment]? $fields:ident : $fieldTypes := $defaults]*
    deriving DecidableEq, Repr)
  let emptyName := mkIdentFrom T (T.getId ++ `empty)
  let emptyDoc := mkDoc s!"Empty `{nameString T}` database with all tables empty (generated by `lanes_data schema`)."
  let hashDbVar := mkIdent (← Macro.addMacroScope `db)
  let mut hashBody ← `((0 : UInt64))
  for f in fields do
    hashBody ← `(mixHash $hashBody (hash ($hashDbVar.$f:ident)))
  let mut cmds : Array (TSyntax `command) := preCmds ++ #[
    structDecl,
    ← `($emptyDoc:docComment def $emptyName : $T := {}),
    ← `(instance : EmptyCollection $T := ⟨$emptyName⟩),
    ← `(instance : Inhabited $T := ⟨$emptyName⟩),
    ← `(instance $hashBinders:bracketedBinder* : Hashable $T := ⟨fun $hashDbVar => $hashBody⟩)
  ]
  let schemaName := mkIdentFrom T (T.getId ++ `schema)
  let toSqlStateName := mkIdentFrom T (T.getId ++ `toSqlState)
  let clearUnloggedName := mkIdentFrom T (T.getId ++ `clearUnlogged)
  let pgDdlName := mkIdentFrom T (T.getId ++ `postgresDdl)
  let sqDdlName := mkIdentFrom T (T.getId ++ `sqliteDdl)
  let schemaDoc := mkDoc s!"SQL `Schema` (list of tables) declared by `{nameString T}` (generated by `lanes_data schema`)."
  let toSqlDoc := mkDoc s!"Encode a typed `{nameString T}` snapshot into a raw `Sql.State` (generated by `lanes_data schema`)."
  let clearDoc := mkDoc s!"Reset every `unlogged` table in `{nameString T}` to empty (generated by `lanes_data schema`)."
  let pgDdlDoc := mkDoc s!"Generate PostgreSQL DDL (`CREATE TABLE` / `CREATE INDEX`) for `{nameString T}` (generated by `lanes_data schema`)."
  let sqDdlDoc := mkDoc s!"Generate SQLite DDL (`CREATE TABLE` / `CREATE INDEX`) for `{nameString T}` (generated by `lanes_data schema`)."
  let tableExprs ← codecIdents.mapM fun cid => `(($cid).table)
  let rawEntries ← (fields.zip codecIdents).mapM fun (f, cid) =>
    `((($cid).table.name, (db.$f:ident).entries.map fun kv => ($cid).toRow kv.2))
  let clearVar := mkIdent (← Macro.addMacroScope `db)
  let clearExprs ← (fields.zip codecIdents).mapM fun (f, cid) =>
    `(if ($cid).table.unlogged then _root_.Lanes.Db.TableMap.empty else $clearVar.$f:ident)
  let clearBody ← `({ $[$fields:ident := $clearExprs],* })
  cmds := cmds ++ #[
    ← `($schemaDoc:docComment def $schemaName : _root_.Lanes.Db.Sql.Schema := [$[$tableExprs],*]),
    ← `($toSqlDoc:docComment def $toSqlStateName (db : $T) : _root_.Lanes.Db.Sql.State := { tables := [$[$rawEntries],*] }),
    ← `($clearDoc:docComment def $clearUnloggedName ($clearVar : $T) : $T := $clearBody),
    ← `($pgDdlDoc:docComment def $pgDdlName (sequences : List (String × Nat) := [])
        (includeAnnounced : Bool := false) (ifAbsent : Bool := false) : String :=
      _root_.Lanes.Db.Ddl.postgresSchemaDdl $schemaName sequences includeAnnounced ifAbsent),
    ← `($sqDdlDoc:docComment def $sqDdlName (ifAbsent : Bool := false) : String :=
      _root_.Lanes.Db.Ddl.sqliteSchemaDdl $schemaName ifAbsent)
  ]
  let storesName := mkIdentFrom T (T.getId ++ `Stores)
  let storesDoc := mkDoc s!"Representation predicate tying a raw `Sql.State` to typed `{nameString T}` (generated by `lanes_data schema`)."
  let storesMk := mkIdentFrom T (T.getId ++ `Stores ++ `mk)
  let rawVar := mkIdent (← Macro.addMacroScope `raw)
  let sVar := mkIdent (← Macro.addMacroScope `s)
  let storesTypes ← (fields.zip codecIdents).mapM fun (f, cid) =>
    `(_root_.Lanes.Db.TableCodec.Represents $cid ($sVar.$f:ident) $rawVar)
  let hClearVar := mkIdent (← Macro.addMacroScope `h)
  let clearStoresProofs ← (fields.zip codecIdents).mapM fun (f, cid) =>
    `((_root_.Lanes.Db.TableCodec.Represents.clearUnlogged (c := $cid) $schemaName (by decide) ($hClearVar).$f:ident))
  cmds := cmds ++ #[
    ← `(command| $storesDoc:docComment structure $storesName ($rawVar : _root_.Lanes.Db.Sql.State) ($sVar : $T) : Prop where
      $[$fields:ident : $storesTypes]*),
    ← `(instance : _root_.Lanes.Db.DbState $T where
          Stores := $storesName
          schema := $schemaName
          clearUnlogged := $clearUnloggedName
          stores_clearUnlogged := fun ($hClearVar : $storesName _ _) =>
            $storesMk $(clearStoresProofs)*)
  ]
  for h : i in [0:fields.size] do
    let f := fields[i]
    let cid := codecIdents[i]!
    let k ← `(_root_.Lanes.Db.TableCodec.KeyType $cid)
    let v ← `(_root_.Lanes.Db.TableCodec.RowType $cid)
    let refIdent := mkIdentFrom f (T.getId ++ Name.mkSimple (nameString f ++ "Ref"))
    let refDoc := mkDoc s!"Typed `TableRef` lens into `{nameString T}.{nameString f}` for `DbM` reads and writes (generated by `lanes_data schema`)."
    let dbVar := mkIdent (← Macro.addMacroScope `db)
    let mVar := mkIdent (← Macro.addMacroScope `m)
    let hVar := mkIdent (← Macro.addMacroScope `h)
    let hmVar := mkIdent (← Macro.addMacroScope `hm)
    let hholdsVar := mkIdent (← Macro.addMacroScope `hholds)
    let hrowsVar := mkIdent (← Macro.addMacroScope `hrows)
    let setVals ← fields.mapM fun g =>
      if g.getId == f.getId then pure (mVar : TSyntax `term) else `($dbVar.$g:ident)
    let setBody ← `({ $[$fields:ident := $setVals],* })
    let frameVals ← fields.mapM fun g =>
      if g.getId == f.getId then pure (hmVar : TSyntax `term)
      else `(_root_.Lanes.Db.TableCodec.Represents.frame ($hVar).$g:ident (by decide) $hholdsVar $hrowsVar)
    cmds := cmds.push (← `($refDoc:docComment @[implicit_reducible] def $refIdent : _root_.Lanes.Db.TableRef $T $k $v where
      codec := $cid
      getMap := fun $dbVar => $dbVar.$f:ident
      setMap := fun $dbVar $mVar => $setBody
      get_set := fun _ _ => rfl
      set_get := fun _ => rfl
      set_set := fun _ _ _ => rfl
      stores_get := fun _ _ ($hVar : $storesName _ _) => ($hVar).$f:ident
      stores_set := fun _ _ _ _ ($hVar : $storesName _ _) $hmVar $hholdsVar $hrowsVar =>
        $storesMk $frameVals*))
    let codecThm := mkIdentFrom f (T.getId ++ Name.mkSimple (nameString f ++ "Ref_codec"))
    let getMapThm := mkIdentFrom f (T.getId ++ Name.mkSimple (nameString f ++ "Ref_getMap"))
    let setMapThm := mkIdentFrom f (T.getId ++ Name.mkSimple (nameString f ++ "Ref_setMap"))
    let setVals2 ← fields.mapM fun g =>
      if g.getId == f.getId then `((m : _root_.Lanes.Db.TableMap $k $v)) else `(db.$g:ident)
    let setBody2 ← `({ $[$fields:ident := $setVals2],* })
    cmds := cmds.push (← `(@[simp] theorem $codecThm :
      ($refIdent).codec = $cid := rfl))
    cmds := cmds.push (← `(@[simp] theorem $getMapThm (db : $T) :
      ($refIdent).getMap db = db.$f:ident := rfl))
    cmds := cmds.push (← `(@[simp] theorem $setMapThm (db : $T) (m : _root_.Lanes.Db.TableMap $k $v) :
      ($refIdent).setMap db m = $setBody2 := rfl))
    match entries[i]! with
    | .table _ => pure ()
    | .queue work sqlName =>
      let queueIdent := mkIdentFrom f (T.getId ++ Name.mkSimple (nameString f ++ "Queue"))
      let queueDoc := mkDoc s!"Typed `Jobs.Queue` wrapper for `{nameString T}.{nameString f}` (SQL table `{sqlName}`, JSON payload) (generated by `lanes_data schema`)."
      let queueRefThm := mkIdentFrom f (T.getId ++ Name.mkSimple (nameString f ++ "Queue_ref"))
      let queuePayloadThm := mkIdentFrom f (T.getId ++ Name.mkSimple (nameString f ++ "Queue_payload"))
      cmds := cmds.push (← `($queueDoc:docComment def $queueIdent : _root_.Lanes.Db.Jobs.Queue $T $work :=
        _root_.Lanes.Db.Jobs.Queue.json $refIdent))
      cmds := cmds.push (← `(@[simp] theorem $queueRefThm : ($queueIdent).ref = $refIdent := rfl))
      cmds := cmds.push (← `(@[simp] theorem $queuePayloadThm :
        ($queueIdent).payload = _root_.Lanes.Db.Jobs.Payload.json := rfl))
      cmds := cmds.push (← `(instance [inst : (_root_.Lanes.Db.Jobs.Payload.json (W := $work)).Lawful] :
        ($queueIdent).payload.Lawful := inst))
    | .idempotencyKeys answer sqlName =>
      let keysIdent := mkIdentFrom f (T.getId ++ Name.mkSimple (nameString f ++ "Keys"))
      let keysDoc := mkDoc s!"Typed `IdempotencyKeys` wrapper for `{nameString T}.{nameString f}` (SQL table `{sqlName}`, JSON payload) (generated by `lanes_data schema`)."
      let keysRefThm := mkIdentFrom f (T.getId ++ Name.mkSimple (nameString f ++ "Keys_ref"))
      let keysPayloadThm := mkIdentFrom f (T.getId ++ Name.mkSimple (nameString f ++ "Keys_payload"))
      cmds := cmds.push (← `($keysDoc:docComment def $keysIdent : _root_.Lanes.Db.IdempotencyKeys $T $answer :=
        _root_.Lanes.Db.IdempotencyKeys.json $refIdent))
      cmds := cmds.push (← `(@[simp] theorem $keysRefThm : ($keysIdent).ref = $refIdent := rfl))
      cmds := cmds.push (← `(@[simp] theorem $keysPayloadThm :
        ($keysIdent).payload = _root_.Lanes.Db.Jobs.Payload.json := rfl))
      cmds := cmds.push (← `(instance [inst : (_root_.Lanes.Db.Jobs.Payload.json (W := $answer)).Lawful] :
        ($keysIdent).payload.Lawful := inst))
  for h₁ : i in [0:fields.size] do
    let f := fields[i]
    let cid := codecIdents[i]!
    let kf ← `(_root_.Lanes.Db.TableCodec.KeyType $cid)
    let vf ← `(_root_.Lanes.Db.TableCodec.RowType $cid)
    let fRef := mkIdentFrom f (T.getId ++ Name.mkSimple (nameString f ++ "Ref"))
    for h₂ : j in [0:fields.size] do
      if i != j then
        let g := fields[j]
        let gRef := mkIdentFrom g (T.getId ++ Name.mkSimple (nameString g ++ "Ref"))
        let indepThm := mkIdentFrom g (T.getId ++ Name.mkSimple (nameString g ++ "Ref_getMap_" ++ nameString f ++ "Ref_setMap"))
        cmds := cmds.push (← `(@[simp] theorem $indepThm (db : $T) (m : _root_.Lanes.Db.TableMap $kf $vf) :
          ($gRef).getMap (($fRef).setMap db m) = ($gRef).getMap db := rfl))
        cmds := cmds.push (← `(instance : _root_.Lanes.Db.TableRef.Disjoint $fRef $gRef :=
          ⟨fun _ _ => rfl, fun _ _ => rfl⟩))
  let storesEmptyName := mkIdentFrom T (T.getId ++ `stores_empty)
  let storesEmptyDoc := mkDoc s!"Proof that `Db.Sql.State.empty {nameString T}.schema` stores `{nameString T}.empty` (generated by `lanes_data schema`)."
  let emptyReps ← codecIdents.mapM fun cid =>
    `((_root_.Lanes.Db.TableCodec.Represents.empty $cid $schemaName (by decide)))
  cmds := cmds.push (← `($storesEmptyDoc:docComment theorem $storesEmptyName :
      $storesName (_root_.Lanes.Db.Sql.State.empty $schemaName) $emptyName := $storesMk $emptyReps*))
  return ⟨mkNullNode (cmds.map (·.raw))⟩

end Declare

open Lean Declare in
macro_rules
  | `(lanesDataSchema|
      $[$doc:docComment]? lanes_data schema $T where
        $[$[$tdocs:docComment]? $fields $[: $tblDescs?]?]*) => do
    let descs : Array (TSyntax `term) := (fields.zip tblDescs?).map fun (f, t?) =>
      match t? with
      | some t => t
      | none => (f : TSyntax `term)
    Declare.schemaCmd doc T tdocs fields descs

end Lanes
