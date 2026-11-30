import Chat.Store

/-! The room's fan-out over its feed in the store, and what the room's outputs that answer no
socket do: write a line, read the feed's head, or start or stop handing a member the lines. -/

namespace Chat.Serve

open Lanes Lanes.Db Std.Async

structure Wired where
  onOutput : Out → BaseIO Unit
  fanout : Fanout ReqId String

/-- `give` again until it is taken, at most `live.tries_max` times. -/
def soon (live : Live) (what : String) (give : BaseIO Bool) : Async Bool := do
  for k in [0:max 1 live.tries_max] do
    if ← give then return true
    Std.Async.sleep (.ofNat (live.retry_ms * (k + 1)))
  IO.eprintln s!"chat: {what} was refused {max 1 live.tries_max} times, and is dropped"
  return false

def later (x : Async Unit) : BaseIO Unit := do
  match ← (background x).block.toBaseIO with
  | .ok () | .error _ => pure ()

/-- `wait` says when the store may have written (`Database.written` in memory, `Postgres.Listen`);
`offer` gives the room an input from outside a request, and answers whether it was taken. -/
def wire (config : Config) (live : Live) (calls : Calls program) (wait : Nat → Async Bool)
    (offer : Request → BaseIO Bool) : IO Wired := do
  let read := Fanout.reads feed calls rfl (fun _ => rfl)
  let fanout ← IO.mkRef (none : Option (Fanout ReqId String))
  let tell (x : Request) : Async Unit := discard <| soon live s!"{repr x}" (offer x)
  let hub (what : String) (f : Fanout ReqId String → BaseIO Bool) : Async Bool :=
    soon live what do
      match ← fanout.get with
      | some fo => f fo
      | none => pure false
  let delivery : Delivery ReqId String := {
    -- The hub sends a member nothing more until it is pulled for, so lines keep their order.
    send := fun socket item => later do
      if ← soon live s!"a line for {socket}" (offer (.heard socket item.body)) then
        discard <| hub s!"the pull of {socket}" (·.pull socket)
    close := fun socket => later (tell (.drop socket))
    resync := fun socket => later (tell (.drop socket)) }
  let fo ← Fanout.start { live.hub with conns_max := config.members_max } live.inbox_max read
    (Fanout.sequencer feed calls rfl (fun _ => rfl) live.batch_max) delivery wait live.wake_ms
  fanout.set (some fo)
  let onOutput : Out → BaseIO Unit
    | .reply .. => pure ()
    | .publish socket line => later do
      let result ← try calls.call (.inl line) catch _ => pure .unknown
      if let some x := written socket result then tell x
    | .readHead socket => later do
      let answer ← try read .head catch _ => pure none
      tell (headed socket answer)
    | .follow socket seq => do
      unless ← fo.connect socket seq do later (tell (.drop socket))
    | .unfollow socket => do
      unless ← fo.gone socket do later (discard <| hub s!"the end of {socket}" (·.gone socket))
  return { onOutput, fanout := fo }

end Chat.Serve
