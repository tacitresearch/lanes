/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Services.Anthropic.Messages

/-!
# A streamed reply of the Messages API, folded into a reply

With `"stream": true` the reply is a stream of server-sent events: `message_start` with the
message and no content, then for each block a `content_block_start`, its deltas and a
`content_block_stop`, then `message_delta` with the stop reason and the counts of tokens, which
are totals, and `message_stop`. `ping` may come at any point, and so may `error`, which ends the
stream. An event of a type this file does not name is passed over, as the API's versioning asks.

`fold` reads the events in order into an `Outcome`: the reply, once `message_stop` came; the
error the stream ended with; or the stream cut short, with what had come of the reply. A stream
whose events are out of order, or whose JSON does not read, is malformed (`.error`).
-/

@[expose] public section

namespace Lanes.Anthropic

open Lanes.Json

inductive Delta where
  | text (text : String)
  | input_json (partial_json : String)
  | thinking (thinking : String)
  | signature (signature : String)
  | citations (citation : Json)
  /-- A delta of a type this file does not name: passed over. -/
  | other (type : String)
  deriving DecidableEq, Repr

/-- The counts of a `message_delta`: totals, each replacing the one before when it is given. -/
structure DeltaUsage where
  output_tokens : Nat
  input_tokens : Option Nat := none
  cache_creation_input_tokens : Option Nat := none
  cache_read_input_tokens : Option Nat := none
  deriving DecidableEq, Repr

inductive StreamEvent where
  | message_start (message : Reply)
  | content_block_start (index : Nat) (block : Block)
  | content_block_delta (index : Nat) (delta : Delta)
  | content_block_stop (index : Nat)
  | message_delta (stop_reason stop_sequence : Option String) (usage : Option DeltaUsage)
  | message_stop
  | ping
  | error (type message : String)
  | other (type : String)
  deriving DecidableEq, Repr

namespace StreamEvent

def str (j : Json) (key : String) : Except String String := (j.getObjValD key).getStr?

def nat (j : Json) (key : String) : Except String Nat := (j.getObjValD key).getNat?

def optStr (j : Json) (key : String) : Except String (Option String) := fromJson? (j.getObjValD key)

def optNat (j : Json) (key : String) : Except String (Option Nat) := fromJson? (j.getObjValD key)

def delta (j : Json) : Except String Delta := do
  match ← str j "type" with
  | "text_delta" => return .text (← str j "text")
  | "input_json_delta" => return .input_json (← str j "partial_json")
  | "thinking_delta" => return .thinking (← str j "thinking")
  | "signature_delta" => return .signature (← str j "signature")
  | "citations_delta" => return .citations (j.getObjValD "citation")
  | t => return .other t

def usage (j : Json) : Except String DeltaUsage := do
  return { output_tokens := ← nat j "output_tokens", input_tokens := ← optNat j "input_tokens"
           cache_creation_input_tokens := ← optNat j "cache_creation_input_tokens"
           cache_read_input_tokens := ← optNat j "cache_read_input_tokens" }

/-- The event a `data` field's JSON is, by its `type`. -/
def read (j : Json) : Except String StreamEvent := do
  match ← str j "type" with
  | "message_start" => return .message_start (← fromJson? (j.getObjValD "message"))
  | "content_block_start" =>
    return .content_block_start (← nat j "index") (← fromJson? (j.getObjValD "content_block"))
  | "content_block_delta" => return .content_block_delta (← nat j "index") (← delta (j.getObjValD "delta"))
  | "content_block_stop" => return .content_block_stop (← nat j "index")
  | "message_delta" =>
    let d := j.getObjValD "delta"
    let u := j.getObjValD "usage"
    return .message_delta (← optStr d "stop_reason") (← optStr d "stop_sequence")
      (← if u == .null then pure none else some <$> usage u)
  | "message_stop" => return .message_stop
  | "ping" => return .ping
  | "error" =>
    let e := j.getObjValD "error"
    return .error (← str e "type") ((str e "message").toOption.getD "")
  | t => return .other t

end StreamEvent

/-- The events of a stream's body. CRLF and CR end a line as LF does, and an event named `ping`
is one whatever its data. -/
def events (body : String) : Except String (List StreamEvent) :=
  (Http.Sse.parse (Http.Sse.Event.lf body.toList)).mapM fun e =>
    if e.event == some "ping" then .ok .ping else Json.parse e.data >>= StreamEvent.read

/-- A block as it is being read: started, its input coming in pieces of JSON, or stopped. -/
inductive Building where
  | reading (block : Block)
  | input (start : Block) (json : String)
  | done (block : Block)
  deriving DecidableEq, Repr

/-- What a block is, cut where it is: an input not yet whole is the start's. -/
def Building.sofar : Building → Block
  | .reading b => b
  | .input b _ => b
  | .done b => b

def setField (j : Json) (key : String) (v : Json) : Json :=
  match j with
  | .obj fields => Json.mkObj (fields.toList.filter (·.1 != key) ++ [(key, v)])
  | j => j

/-- A block whose input is `input`: a tool's use, or a block of another type that has one. -/
def withInput (b : Block) (input : Json) : Except String Block :=
  match b with
  | .tool_use id name _ => .ok (.tool_use id name input)
  | .other raw _ => fromJson? (setField raw "input" input)
  | _ => .error "an input for a block that takes none"

/-- Whether a block's input comes as `input_json_delta`: a tool's use or a server tool's. -/
def takesInput : Block → Bool
  | .tool_use .. => true
  | .other raw _ => ["tool_use", "server_tool_use"].contains ((raw.getObjValD "type").getStr?.toOption.getD "")
  | _ => false

/-- A delta to a block kept whole, by its type: text, a citation or thinking added to it. -/
def applyRaw (raw : Json) (d : Delta) : Except String Block :=
  let field (k : String) := (raw.getObjValD k).getStr?.toOption.getD ""
  match (raw.getObjValD "type").getStr?.toOption.getD "", d with
  | "text", .text more => fromJson? (setField raw "text" (.str (field "text" ++ more)))
  | "text", .citations c =>
    let cs := match raw.getObjValD "citations" with
      | .arr cs => cs
      | _ => #[]
    fromJson? (setField raw "citations" (.arr (cs.push c)))
  | "thinking", .thinking more => fromJson? (setField raw "thinking" (.str (field "thinking" ++ more)))
  | "thinking", .signature sig => fromJson? (setField raw "signature" (.str sig))
  | t, _ => .error s!"a delta a block of type {t.quote} does not take"

def Building.apply (b : Building) (d : Delta) : Except String Building :=
  match b, d with
  | .done _, _ => .error "a delta after its block's stop"
  | b, .other _ => .ok b
  | .reading (.text t), .text more => .ok (.reading (.text (t ++ more)))
  | .reading (.text t), .citations c =>
    .reading <$> fromJson? (Json.mkObj [("type", "text"), ("text", .str t), ("citations", .arr #[c])])
  | .reading (.thinking t s), .thinking more => .ok (.reading (.thinking (t ++ more) s))
  | .reading (.thinking t _), .signature s => .ok (.reading (.thinking t s))
  | .reading start, .input_json piece =>
    if takesInput start then .ok (.input start piece) else .error "an input for a block that takes none"
  | .reading (.other raw _), d => .reading <$> applyRaw raw d
  | .input start json, .input_json piece => .ok (.input start (json ++ piece))
  | _, _ => .error "a delta its block does not take"

/-- The block at its stop. An input whose JSON does not read, as one cut at `max_tokens`, is
kept as the string that came. -/
def Building.stop : Building → Except String Building
  | .done _ => .error "a block stopped twice"
  | .reading b => .ok (.done b)
  | .input start json =>
    if json.isEmpty then .ok (.done start)
    else .done <$> match Json.parse json with
      | .ok j => withInput start j
      | .error _ => withInput start (.str json)

def Building.stopped : Building → Except String Block
  | .done b => .ok b
  | _ => .error "a block not stopped at message_stop"

inductive Outcome where
  | stopped (reply : Reply)
  /-- The stream's `error` event: its type, such as `overloaded_error`, and its message. -/
  | failed (type message : String)
  /-- The stream ended before `message_stop`, with what had come of the reply, if anything. -/
  | cut (sofar : Option Reply)
  deriving DecidableEq, Repr

structure Fold where
  reply : Reply
  blocks : Array Building := #[]
  deriving Repr

def Fold.sofar (f : Fold) : Reply := { f.reply with content := f.blocks.toList.map Building.sofar }

def Fold.at (f : Fold) (index : Nat) (change : Building → Except String Building) : Except String Fold :=
  if h : index < f.blocks.size then do
    return { f with blocks := f.blocks.set index (← change f.blocks[index]) h }
  else .error s!"no block {index}"

/-- One event after `message_start`: the fold so far, or how the stream ended. -/
def Fold.step (f : Fold) : StreamEvent → Except String (Fold ⊕ Outcome)
  | .message_start _ => .error "a second message_start"
  | .content_block_start index block =>
    if index = f.blocks.size ∧ f.blocks.all (fun | .done _ => true | _ => false) then
      .ok (.inl { f with blocks := f.blocks.push (.reading block) })
    else .error s!"block {index} started where block {f.blocks.size} was due, the others stopped"
  | .content_block_delta index d => .inl <$> f.at index fun b => b.apply d
  | .content_block_stop index => .inl <$> f.at index Building.stop
  | .message_delta stop_reason stop_sequence u =>
    let usage := f.reply.usage
    let usage := match u with
      | some u => { usage with
          output_tokens := u.output_tokens
          input_tokens := u.input_tokens.getD usage.input_tokens
          cache_creation_input_tokens := u.cache_creation_input_tokens.or usage.cache_creation_input_tokens
          cache_read_input_tokens := u.cache_read_input_tokens.or usage.cache_read_input_tokens }
      | none => usage
    .ok (.inl { f with reply := { f.reply with stop_reason, stop_sequence, usage } })
  | .message_stop => do
    let content ← f.blocks.toList.mapM Building.stopped
    return .inr (.stopped { f.reply with content })
  | .ping => .ok (.inl f)
  | .error type message => .ok (.inr (.failed type message))
  | .other _ => .ok (.inl f)

def Fold.run (f : Fold) : List StreamEvent → Except String Outcome
  | [] => .ok (.cut (some f.sofar))
  | e :: rest => do
    match ← f.step e with
    | .inl f => f.run rest
    | .inr outcome => return outcome

/-- The events of a stream, in order, as the reply they make or how the stream ended. -/
def fold : List StreamEvent → Except String Outcome
  | [] => .ok (.cut none)
  | .message_start reply :: rest => Fold.run { reply := { reply with content := [] } } rest
  | .ping :: rest => fold rest
  | .other _ :: rest => fold rest
  | .error type message :: _ => .ok (.failed type message)
  | e :: _ => .error s!"{repr e} before message_start"

theorem Fold.step_stopped {f : Fold} {e : StreamEvent} {r : Reply} (h : f.step e = .ok (.inr (.stopped r))) :
    e = .message_stop := by
  cases e with
  | message_stop => rfl
  | content_block_start i b =>
    simp only [Fold.step] at h; split at h <;> cases h
  | content_block_delta i d =>
    simp only [Fold.step] at h
    cases hx : f.at i (fun b => b.apply d) <;> rw [hx] at h <;> cases h
  | content_block_stop i =>
    simp only [Fold.step] at h
    cases hx : f.at i Building.stop <;> rw [hx] at h <;> cases h
  | _ => simp [Fold.step] at h

theorem Fold.run_stopped {r : Reply} : ∀ {f : Fold} {evs : List StreamEvent},
    f.run evs = .ok (.stopped r) → .message_stop ∈ evs
  | _, [], h => by simp [Fold.run] at h
  | f, e :: rest, h => by
    simp only [Fold.run, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i x hx
      cases x with
      | inl f' => exact List.mem_cons_of_mem _ (run_stopped h)
      | inr o =>
        cases h
        rw [step_stopped hx]
        exact List.mem_cons_self ..

/-- A stream is read as a whole reply only when `message_stop` came. -/
theorem fold_stopped {evs : List StreamEvent} {r : Reply} (h : fold evs = .ok (.stopped r)) :
    .message_stop ∈ evs := by
  induction evs with
  | nil => simp [fold] at h
  | cons e rest ih =>
    cases e with
    | message_start m => exact List.mem_cons_of_mem _ (Fold.run_stopped h)
    | ping => exact List.mem_cons_of_mem _ (ih h)
    | other t => exact List.mem_cons_of_mem _ (ih h)
    | _ => simp [fold] at h

/-- A stream's body, as the reply it makes or how it ended. -/
def Outcome.ofBody (body : String) : Except String Outcome := events body >>= fold

end Lanes.Anthropic
