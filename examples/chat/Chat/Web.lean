import Chat.Chat

/-! The room's front: its page, which shows the last lines on a live route (`/lanes/live.js`), the route itself, and the form a line is said with -/

namespace Chat.Web

open Lanes Lanes.Db Lanes.Http

def page : String := "<!doctype html>
<meta charset=\"utf-8\"><title>Chat</title>
<ul id=\"lines\"></ul>
<form id=\"say\"><input id=\"line\" autocomplete=\"off\" autofocus> <button>Say</button></form>
<script src=\"/_lanes/live.js\"></script>
<script>
const list = document.getElementById('lines');
lanesLive.watch('/lines', body => {
  list.replaceChildren(...body.split('\\n').filter(l => l).map(l => Object.assign(document.createElement('li'), { textContent: l })));
});
document.getElementById('say').onsubmit = e => {
  e.preventDefault();
  const input = document.getElementById('line');
  if (input.value) fetch('/say', { method: 'POST', body: input.value });
  input.value = '';
};
</script>
"

/-- A line from a request's body: text of at most `line_max` bytes with no line break. -/
def line? (body : ByteArray) : Except Http.Response Line :=
  match String.fromUTF8? body with
  | none => .error (.text "a line is text\n" 400)
  | some s =>
    if h : s.utf8ByteSize ≤ line_max ∧ '\n' ∉ s.toList then
      if s.isEmpty then .error (.text "a line is not empty\n" 400) else .ok ⟨s, h⟩
    else .error (.text s!"a line is at most {line_max} bytes, on one line\n" 413)

def decode (id : Nat) (r : Http.Request) : Except Http.Response (Relay.In Request Answer) :=
  match r.method, r.path with
  | .get, [] => .error (.html page)
  | .get, ["lines"] => .ok (.request id .recent)
  | .post, ["say"] => (line? r.body).map fun l => .request id (.say l)
  | _, _ => .error (.text "not found\n" 404)

def shown (ns : List (Numbered (Int64 × String))) : String :=
  String.join (ns.map fun n => n.row.2 ++ "\n")

def encode : Relay.Out Request Answer → Option (Nat × Http.Response)
  | .answered id .taken => some (id, .taken)
  | .answered id (.lines ns) => some (id, .text (shown ns))
  | .answered id (.numbered k) => some (id, .text s!"{k}\n")
  | .failed id => some (id, .text "Nothing was said. Try again.\n" 503)
  | .unknown id => some (id, .text "The line may or may not have been said.\n" 504)
  | .call _ => none

def bridge : Bridge (Relay.sig Request Answer) := { decode, encode }

end Chat.Web
