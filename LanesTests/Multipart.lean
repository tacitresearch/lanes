/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Check
import Lanes.Services.S3
import Lanes.Services.S3.MultipartModel

/-!
The multipart upload's model (`Lanes/Services/S3/MultipartModel.lean`) on runs written out, and two
model checks against it.

- The server's flow (`S3.Multipart.Flow`), the code `S3.upload` runs, as a machine: the store
  answers each call once, or never, `unknown`, refused for a moment, refused because the upload is
  gone or because a part is wrong. A call with no answer may take effect at any time after. A part's content is its range of the body and its tag the range, so a part sent twice
  is the same part, as a retry is. Whatever happens, every Complete sent lists exactly the parts
  of the plan, in order, each with the tag its upload was answered; the flow is done only when
  the store may hold that object, and failed only when no Complete may take effect: none was
  sent, or the store refused the only one for good (`rejected`).
- A browser that puts every part at once, so answers come in any order, puts again a part whose
  answer was lost, and completes, again when that answer is lost: what a read sees is the parts in
  order, and no Complete is answered for another listing.
-/

namespace LanesTests.MultipartModel

open Lanes Lanes.S3.Multipart

/-- A part's content in the model: its range of the body. -/
abbrev Range := Nat × Nat

def digest (r : Range) : ByteArray := Md5.hash s!"{r.1}-{r.2}".toUTF8

def tag (r : Range) : String := "\"" ++ Bytes.hex (digest r) ++ "\""

def objectTag (o : List Range) : String :=
  "\"" ++ Bytes.hex (Md5.hash (o.foldl (· ++ digest ·) .empty)) ++ s!"-{o.length}\""

abbrev Store := Multipart.State Unit Range String

abbrev Request := Multipart.Request Unit Range String

abbrev Reply := Rpc.Reply (Multipart.Answer Range String)

def runs (port : Rpc.Port In Out Request (Multipart.Answer Range String) Empty) (events : List (Out ⊕ In)) :
    Bool :=
  (Rpc.outside port (Multipart.server tag)).allows events

/-! ## Runs written out -/

inductive In where
  | reply (call : Nat) (r : Reply)
  deriving DecidableEq, Repr, Hashable

abbrev TraceItem := Rpc.Call Request ⊕ In

def runPort : Rpc.Port In (Rpc.Call Request) Request (Multipart.Answer Range String) Empty where
  called c := some c
  replied | .reply call r => some (call, r)

def call (id : Nat) (r : Request) : TraceItem := .inl ⟨id, 1000, r⟩

def ans (id : Nat) (a : Multipart.Answer Range String) : TraceItem := .inr (.reply id (.answer a))

def lost (id : Nat) : TraceItem := .inr (.reply id .unknown)

def begun : List TraceItem := [call 0 (.create ()), ans 0 (.created 7)]

def p1 : Range := (0, 5)
def p2 : Range := (5, 8)

def listing : List (Nat × String) := [(1, tag p1), (2, tag p2)]

def modelTests : List (String × Bool) :=
  let run := runs runPort
  let parts := begun ++ [call 1 (.part 7 2 p2), call 2 (.part 7 1 p1), ans 2 (.stored (tag p1)),
    ans 1 (.stored (tag p2))]
  [ ("multipart model: parts out of order, completed in order, read back in order",
      run (parts ++ [call 3 (.complete () 7 listing), ans 3 .completed, call 4 (.get ()),
          ans 4 (.found [p1, p2])])
        && !run (parts ++ [call 3 (.complete () 7 listing), ans 3 .completed, call 4 (.get ()),
          ans 4 (.found [p2, p1])])),
    ("multipart model: a Complete answered for a part never sent, or out of order, is not allowed",
      !run (begun ++ [call 1 (.part 7 1 p1), call 2 (.complete () 7 listing), ans 2 .completed])
        && !run (parts ++ [call 3 (.complete () 7 listing.reverse), ans 3 .completed])
        && !run (parts ++ [call 3 (.complete () 7 [(1, tag p2)]), ans 3 .completed])
        && !run (parts ++ [call 3 (.complete () 7 [(1, tag p1), (1, tag p1)]), ans 3 .completed])),
    ("multipart model: a call answered is no longer open",
      let s := Multipart.server tag
      (s.answer (s.receive s.init ⟨0, 1000, .create ()⟩) 0 (.created 7)).any (·.open_.isEmpty)),
    ("multipart: a 500, a 429, an error in a 200, a credential expired or an operation aborted may pass; a 404 or a 403 does not",
      [S3.Answer.refused 500 "InternalError", .refused 503 "SlowDown", .refused 429 "",
          .refused 200 "InternalError", .refused 400 "RequestTimeout", .refused 400 "ExpiredToken",
          .refused 409 "OperationAborted", .unreadable].all Lanes.S3.Multipart.Flow.transient
        && ![S3.Answer.refused 404 "NoSuchUpload", .refused 403 "AccessDenied",
          .refused 400 "InvalidPart", .missing].any Lanes.S3.Multipart.Flow.transient),
    ("multipart model: a part whose answer was lost may be there, and a Complete lost may have taken effect",
      run (begun ++ [call 1 (.part 7 1 p1), lost 1, call 2 (.part 7 2 p2), lost 2,
          call 3 (.complete () 7 listing), lost 3, call 4 (.get ()), ans 4 (.found [p1, p2])])
        && run (begun ++ [call 1 (.part 7 1 p1), lost 1, call 2 (.part 7 2 p2), lost 2,
          call 3 (.complete () 7 listing), lost 3, call 4 (.get ()), ans 4 .missing])),
    ("multipart model: complete twice with one listing is answered twice, with another refused",
      run (parts ++ [call 3 (.complete () 7 listing), ans 3 .completed,
          call 4 (.complete () 7 listing), ans 4 .completed])
        && !run (parts ++ [call 3 (.complete () 7 listing), ans 3 .completed,
          call 4 (.complete () 7 [(1, tag p1)]), ans 4 .completed])),
    ("multipart model: once completed a read finds the object, and once an abort is answered no Complete sent after takes effect",
      !run (parts ++ [call 3 (.complete () 7 listing), ans 3 .completed, call 4 (.get ()),
          ans 4 .missing])
        && !run (parts ++ [call 3 (.abort 7), ans 3 .aborted, call 4 (.complete () 7 listing),
          ans 4 .completed])
        && !run (parts ++ [call 3 (.abort 7), ans 3 .aborted, call 4 (.complete () 7 listing),
          lost 4, call 5 (.get ()), ans 5 (.found [p1, p2])])),
    ("multipart model: an abort answered leaves a Complete sent before it, which may take effect before or after",
      run (parts ++ [call 3 (.complete () 7 listing), ans 3 .completed, call 4 (.abort 7),
          ans 4 .aborted, call 5 (.get ()), ans 5 (.found [p1, p2])])
        && run (parts ++ [call 3 (.complete () 7 listing), lost 3, call 4 (.abort 7), ans 4 .aborted,
          call 5 (.get ()), ans 5 .missing, call 6 (.get ()), ans 6 (.found [p1, p2])])),
    ("multipart model: an object there before the run is read, and no other that no Complete lists",
      (Rpc.outside runPort (Multipart.server tag [((), [p2])])).allows
          [call 0 (.get ()), ans 0 (.found [p2])]
        && !run [call 0 (.get ()), ans 0 (.found [p2])]),
    ("multipart model: gone only after another call's Complete or abort, and a read of nothing then settles nothing",
      !run (begun ++ [call 1 (.abort 7), ans 1 .gone])
        && run (begun ++ [call 1 (.abort 7), lost 1, call 2 (.abort 7), ans 2 .gone])
        && run (parts ++ [call 3 (.complete () 7 listing), lost 3, call 4 (.abort 7), ans 4 .gone,
          call 5 (.get ()), ans 5 (.found [p1, p2])])
        && run (parts ++ [call 3 (.abort 7), ans 3 .aborted, call 4 (.complete () 7 listing),
          ans 4 .gone])
        && run (parts ++ [call 3 (.complete () 7 listing), lost 3, call 4 (.abort 7), ans 4 .gone,
          call 5 (.get ()), ans 5 .missing, call 6 (.get ()), ans 6 (.found [p1, p2])])),
    ("multipart model: a Complete rejected takes no effect, a copy sent before it may, and none is rejected once read",
      run (parts ++ [call 3 (.complete () 7 listing), ans 3 .rejected, call 4 (.get ()), ans 4 .missing])
        && !run (parts ++ [call 3 (.complete () 7 listing), ans 3 .rejected, call 4 (.get ()),
          ans 4 (.found [p1, p2])])
        && run (parts ++ [call 3 (.complete () 7 listing), lost 3, call 4 (.complete () 7 listing),
          ans 4 .rejected, call 5 (.get ()), ans 5 (.found [p1, p2])])
        && !run (parts ++ [call 3 (.complete () 7 listing), call 4 (.get ()), ans 4 (.found [p1, p2]),
          ans 3 .rejected])
        && !run (parts ++ [call 3 (.complete () 7 listing), ans 3 .completed, call 4 (.complete () 7 listing),
          ans 4 .rejected])
        && !run (parts ++ [call 3 (.abort 7), ans 3 .rejected])),
    ("multipart model: an upload id is issued once",
      !run (begun ++ [call 1 (.create ()), ans 1 (.created 7)])) ]

/-! ## The server's flow against the model -/

inductive FIn where
  | start
  /-- The answer to call `call`; `code` is S3's for a refusal, which the model does not tell
  apart. -/
  | reply (call : Nat) (r : Reply) (code : String := "")
  deriving DecidableEq, Repr, Hashable

inductive FOut where
  | call (c : Rpc.Call Step)
  deriving DecidableEq, Repr, Hashable

/-- A 12 MiB body in parts of 5 MiB: three parts, the last of 2 MiB. -/
def plan : Plan := ⟨12 * 1024 ^ 2, ⟨5 * 1024 ^ 2, by decide⟩, by decide⟩

def key : S3.Key := ⟨"big", by decide⟩

/-- A part's SHA-256 in the model, in base64: of its range. -/
def partDigest (r : Range) : String := Base64.encode .std (Sha256.hash s!"{r.1}-{r.2}".toUTF8)

def flow : Flow :=
  { Flow.start key plan (maxAttempts := 2) with
    digests := (List.range plan.count).map fun i => partDigest (plan.range i) }

def foreign : List Range := [(0, plan.size)]

/-- What S3's client reads for what the model answers. A read is answered as a store that keeps
the checksum and makes its ETag another way (`code` "checksum"), or as one that keeps no checksum
and makes S3's ETag. -/
def toS3 (code : String) : Reply → Option S3.Answer
  | .unknown => none
  | .answer (.created u) => some (.started (toString u))
  | .answer (.stored t) => some (.stored (some t))
  | .answer .completed => some (.completed none)
  | .answer .aborted => some .deleted
  | .answer (.found vs) =>
    let size := vs.foldl (fun n r => n + (r.2 - r.1)) 0
    some (.found (if code == "checksum" then
        { size, etag := some s!"\"opaque-{vs.length}\"", checksum := composite (vs.map partDigest) }
      else { size, etag := some (objectTag vs) }))
  | .answer .missing => some .missing
  | .answer .gone => some (.refused 404 "NoSuchUpload")
  | .answer .refused => some (.refused (if code == "AccessDenied" then 403 else 500) code)
  | .answer .rejected => some (.refused 400 "InvalidPart")

structure FState where
  flow : Flow := flow
  /-- The call the flow waits on. -/
  call : Nat := 0
  deriving DecidableEq, Repr, Hashable

def emit (s : FState) : FState × List FOut :=
  match s.flow.next with
  | some step => ({ s with call := s.call + 1 }, [.call ⟨s.call + 1, 1000, step⟩])
  | none => (s, [])

def fstep (s : FState) : FIn → FState × List FOut
  | .start => emit s
  | .reply id r code =>
    if id != s.call then (s, []) else emit { s with flow := s.flow.answer (toS3 code r) }

def flowProcess : Lanes.Model.Process FState FIn FOut where
  init := {}
  step := fstep
  recover s := emit s

def uploadId (s : String) : Nat := s.toNat?.getD 0

def request : Step → Request
  | .create => .create ()
  | .part id n first stop => .part (uploadId id) n.val (first, stop)
  | .complete id m => .complete () (uploadId id) (m.val.map fun (n, t) => (n.val, t))
  | .abort id => .abort (uploadId id)
  | .check => .get ()

def flowPort : Rpc.Port FIn FOut Request (Multipart.Answer Range String) Empty where
  called | .call c => some ⟨c.id, c.deadline_ms, request c.request⟩
  replied | .reply call r _ => some (call, r) | .start => none

def bootOnce {In Out : Type} (start : In) [DecidableEq In] : Outside In Out Bool where
  init := false
  allow booted x := if !booted && x == start then some true else none

def store := (bootOnce (Out := FOut) FIn.start).combine
  (Rpc.outside flowPort (Multipart.server tag [((), foreign)])) (· == .start)

/-- The parts of the plan, in order, with their tags. -/
def planned : List (Nat × String) :=
  (List.range plan.count).map fun i => (i + 1, tag (plan.range i))

def plannedObject : List Range := (List.range plan.count).map plan.range

def objects (d : Store) : List (List Range) :=
  d.completions.map fun (_, _, l) =>
    l.filterMap fun (n, t) => (d.sent.find? fun (_, m, r) => m == n && tag r == t).map (·.2.2)

/-- Every answer the model may give to each open call. -/
def samples (d : Bool × Rpc.State Store) : List FIn :=
  (if !d.1 then [.start] else []) ++
  d.2.pending.eraseDups.flatMap fun call =>
    let lost := [FIn.reply call .unknown, .reply call (.answer .refused) "InternalError"]
    match ((d.2.server.open_.find? (·.1 == call)).map (·.2) : Option Request) with
    | some (.create _) => .reply call (.answer (.created (d.2.server.uploads.length + 7))) :: lost
    | some (.part _ _ r) => .reply call (.answer (.stored (tag r))) :: .reply call (.answer .gone) :: lost
    | some (.complete ..) => .reply call (.answer .completed) :: .reply call (.answer .gone)
        :: .reply call (.answer .rejected) :: lost
    | some (.abort _) => .reply call (.answer .aborted) :: .reply call (.answer .gone)
        :: .reply call (.answer .refused) "AccessDenied" :: lost
    | some (.get _) => .reply call (.answer .missing) :: .reply call (.answer .refused) "AccessDenied"
        :: (foreign :: objects d.2.server).flatMap (fun o =>
          [.reply call (.answer (.found o)), .reply call (.answer (.found o)) "checksum"]) ++ lost
    | none => []

abbrev FW := Lanes.Model.Process.World FState FIn FOut × (Bool × Rpc.State Store)

def phase (w : FW) : Phase := w.1.state.flow.phase

set_option compiler.extract_closed false in
def flowCheck (_ : Unit) :=
  let fcfg : Lanes.Model.Process.FaultConfig := { mayCrash := false }
  Check.search (flowProcess.withOutsideModel store fcfg samples)
    [ .always "every Complete sent lists the plan's parts, in order, with the tags answered" fun w =>
        w.2.2.server.completions.all fun (_, _, l) => l == planned,
      .always "done only when the store may hold the planned object" fun w =>
        !(phase w matches .done _) ||
          (w.2.2.server.completions.any fun (u, _, l) => l == planned
            && (w.2.2.server.completed.any (·.1 == u)
              || w.2.2.server.read.any (·.2 == plannedObject))),
      .always "failed only when no Complete may take effect, and nothing it made was read" fun w =>
        !(phase w matches .failed _) || (w.2.2.server.completions.isEmpty
          && w.2.2.server.read.all (· ∈ [((), foreign)])),
      .always "unknown only when a Complete was sent" fun w =>
        !(phase w matches .unknown _) || !w.2.2.server.completions.isEmpty,
      .sometimes "done" fun w => phase w matches .done _,
      .sometimes "done by its HEAD, after a lost Complete and an abort answered" fun w =>
        phase w matches .done _ && w.2.2.server.completed.isEmpty
          && !w.2.2.server.aborted.isEmpty,
      .sometimes "done by its HEAD, after a lost Complete and the upload gone" fun w =>
        phase w matches .done _ && w.2.2.server.completed.isEmpty
          && !w.2.2.server.gone.isEmpty,
      .sometimes "failed, an abort answered" fun w =>
        phase w matches .failed _ && !w.2.2.server.aborted.isEmpty,
      .sometimes "failed, its first Complete refused for good" fun w =>
        match phase w with
        | .failed why => why.startsWith "Complete was refused"
        | _ => false,
      .sometimes "unknown, by a HEAD of nothing after the abort was answered" fun w =>
        phase w == .unknown "a Complete was sent, and no object is there"
          && !w.2.2.server.aborted.isEmpty,
      .sometimes "unknown, by a HEAD of nothing after the upload was gone" fun w =>
        phase w == .unknown "a Complete was sent, and no object is there"
          && !w.2.2.server.gone.isEmpty,
      .sometimes "unknown, on an object of the plan's size that was there before" fun w =>
        phase w matches .unknown _ && w.2.2.server.read.any (·.2 == foreign),
      .sometimes "done by its HEAD on the parts' checksum, the ETag of another form" fun w =>
        match phase w with
        | .done (some e) => w.2.2.server.completed.isEmpty && e.startsWith "\"opaque"
        | _ => false,
      .sometimes "done by its HEAD on S3's ETag, the store keeping no checksum" fun w =>
        phase w == .done (some (objectTag plannedObject)) && w.2.2.server.completed.isEmpty,
      .sometimes "done by its HEAD, the abort not answered" fun w =>
        phase w matches .done _ && w.2.2.server.completed.isEmpty
          && w.2.2.server.gone.isEmpty && w.2.2.server.aborted.isEmpty,
      .sometimes "unknown, the abort not answered" fun w =>
        phase w matches .unknown _ && w.2.2.server.gone.isEmpty
          && w.2.2.server.aborted.isEmpty,
      .sometimes "unknown, the check refused for good" fun w =>
        phase w == .unknown "a Complete was sent, and the check was refused",
      .sometimes "failed, the abort refused for good" fun w =>
        match phase w with
        | .failed why => why.endsWith "the abort was refused"
        | _ => false,
      .sometimes "a part sent twice" fun w =>
        w.2.2.server.sent.length > (w.2.2.server.sent.eraseDups).length,
      .sometimes "complete sent twice" fun w => w.2.2.server.completions.length ≥ 2,
      .sometimes "aborted" fun w => !w.2.2.server.aborted.isEmpty ]

/-! ## Each answer in each phase -/

def answers : List (Option S3.Answer) :=
  [ none, some (.stored none), some (.stored (some (tag (plan.range 0)))),
    some (.object { size := 0 } .empty), some (.found { size := plan.size }),
    some (.found { size := plan.size, etag := some (objectTag foreign) }),
    some (.found { size := plan.size, etag := some (objectTag plannedObject) }),
    some .deleted, some (.listed { entries := [] }), some (.started "7"), some (.completed none),
    some (.parts { parts := [] }), some .missing, some (.refused 404 "NoSuchUpload"),
    some (.refused 403 "AccessDenied"), some (.refused 503 "SlowDown"), some .unreadable ]

def outcomes (p : Phase) (attempts : Nat := 0) : String :=
  String.ofList <| answers.map fun a =>
    let g := { flow with phase := p, attempts }.answer a
    let q := g.phase
    if q == p then (if g.attempts == attempts + 1 then 'r' else '-') else match q with
      | .creating => 'n' | .uploading .. => 'u' | .completing .. => 'c' | .checking _ => 'k'
      | .aborting .. => 'a' | .done _ => 'd' | .failed _ => 'f' | .unknown _ => 'x'

def flowTests : List (String × Bool) :=
  match S3.Manifest.of? ((List.range plan.count).filterMap fun i =>
    (S3.PartNumber.of? (i + 1)).map (·, tag (plan.range i))) with
  | none => [("multipart flow: the plan's parts make a manifest", false)]
  | some m =>
    [ ("multipart flow: the ETag of a manifest is the one S3 gives its object",
        etagOf m == some (objectTag plannedObject)),
      ("multipart flow: creating, an upload begun moves on, and only no answer or one that may pass is sent again",
        outcomes .creating == "rffffffffufffffrr"),
      ("multipart flow: uploading, a part stored with its ETag moves on, and only no answer or one that may pass is sent again",
        outcomes (.uploading "7" []) == "rauaaaaaaaaaaaarr"),
      ("multipart flow: completing, a refusal aborts and a gone upload is checked",
        outcomes (.completing "7" m) == "raaaaaaaaadaakarr"),
      ("multipart flow: checking, done only on the manifest's ETag: not on the size, nor with no ETag; a refusal ends unknown",
        outcomes (.checking m) == "rxxxxxdxxxxxxxxrr"),
      ("multipart flow: aborting before any Complete, any answer but one that may pass fails it",
        outcomes (.aborting "7" "why" none) == "rffffffffffffffrr"),
      ("multipart flow: aborting after a Complete, any answer but one that may pass is checked",
        outcomes (.aborting "7" "why" (some m)) == "rkkkkkkkkkkkkkkrr"),
      ("multipart flow: a first Complete refused for good is aborted as one that made nothing, a later one as one that may take effect",
        ({ flow with phase := .completing "7" m }.answer (some (.refused 400 "InvalidPart"))).phase
            == .aborting "7" "Complete was refused" none
          && ({ flow with phase := .completing "7" m, attempts := 1 }.answer
              (some (.refused 400 "InvalidPart"))).phase == .aborting "7" "Complete was refused" (some m)
          && ({ flow with phase := .completing "7" m }.answer (some (.refused 404 "NoSuchUpload"))).phase
            == .checking m
          && ([307, 204, 100].all fun status =>
            ({ flow with phase := .completing "7" m }.answer (some (.refused status ""))).phase
              == .aborting "7" "Complete was refused" (some m))),
      ("multipart flow: from its start, every run of answers reaches the end within its bound",
        [[], [some (.started "7")], [some (.started "7"), some (.stored (some "\"e\""))]].all fun pre =>
          answers.all fun a =>
            let run := pre ++ List.replicate flow.bound a
            ((List.range (flow.bound + 1)).any fun k => ((run.take k).foldl Flow.answer flow).next.isNone)),
      ("multipart flow: checking, done on the parts' checksum whatever the ETag, with AWS's `-3` or without; on S3's ETag without quotes or in capitals; on no other",
        let sum := composite (plannedObject.map partDigest)
        let other := composite (foreign.map partDigest)
        let tagBare := (objectTag plannedObject).replace "\"" ""
        let doneOn (info : S3.Info) := ({ flow with phase := .checking m }.answer (some (.found info))).phase matches .done _
        doneOn { size := plan.size, etag := some "\"opaque\"", checksum := sum }
          && doneOn { size := plan.size, checksum := sum.map (· ++ "-3") }
          && doneOn { size := plan.size, etag := some tagBare }
          && doneOn { size := plan.size, etag := some tagBare.toUpper }
          && !doneOn { size := plan.size, etag := some "\"opaque\"", checksum := other }
          && !doneOn { size := plan.size, checksum := sum.map (· ++ "-2") }
          && !doneOn { size := plan.size, etag := some (objectTag foreign) }
          && doneOn { size := plan.size, checksum := sum }
          && !({ flow with phase := .checking m, digests := [] }.answer
              (some (.found { size := plan.size, checksum := composite [] }))).phase matches .done _),
      ("multipart flow: `checksummed` gives each part's SHA-256 (computed apart, by Python's hashlib), and none when told not to",
        let body := ByteArray.mk ((Array.range plan.size).map fun i => (i % 251).toUInt8)
        ((Flow.start key plan).checksummed body).digests
            == ["FrYy8Rz5UN2mfcTBhKP54Kof+kwYknu4l359qXyiW8o=",
                "PuejMB4bOfo6YgjcY0+171869U6jY5/2mHH+Z52YevM=",
                "Mdt+1HCpoP85k4rlYgaa0/cq0Hwrn2VoK9wKohd7S80="]
          && ((Flow.start key plan (checksums := false)).checksummed body).digests.isEmpty),
      ("multipart flow: each part is sent with its checksum, the upload begun asking for one, the Complete listing them",
        flow.op .empty .create == .createUpload key none true
          && flow.op .empty (.part "7" ⟨2, by decide⟩ 0 0) == .uploadPart key "7" ⟨2, by decide⟩ .empty (some (partDigest (plan.range 1)))
          && flow.op .empty (.complete "7" m) == .completeUpload key "7" m flow.digests
          && ({ flow with digests := [] }.op .empty .create) == .createUpload key none false
          && flow.op .empty .check == .head key true
          && ({ flow with digests := [] }.op .empty .check) == .head key false),
      ("multipart flow: no wait before a first attempt, then the backoff doubled with each attempt, up to its most",
        ((List.range 5).map fun n => { flow with attempts := n }.wait_ms 100 1000) == [0, 100, 200, 400, 800]
          && { flow with attempts := 9 }.wait_ms 100 1000 == 1000
          && { flow with attempts := 3 }.wait_ms 0 1000 == 0),
      ("multipart flow: at the last attempt with no answer, a Complete is aborted, an abort after it is checked, and a check ends unknown",
        [outcomes (.completing "7" m) 1, outcomes (.aborting "7" "why" none) 1,
            outcomes (.aborting "7" "why" (some m)) 1, outcomes (.checking m) 1].map (·.toList.head?)
          == [some 'a', some 'f', some 'k', some 'x']) ]

/-! ## A browser that puts every part at once -/

inductive BIn where
  | start
  | reply (call : Nat) (r : Reply)
  deriving DecidableEq, Repr, Hashable

def bParts : List (Nat × Range) := [(1, (0, 5)), (2, (5, 9))]

structure BState where
  upload : Option Nat := none
  /-- Each open call, and what it was. -/
  open_ : List (Nat × Request) := []
  next : Nat := 1
  stored : List Nat := []
  retried : List Nat := []
  completes : Nat := 0
  deriving DecidableEq, Repr, Hashable

def bsend (s : BState) (reqs : List Request) : BState × List (Rpc.Call Request) :=
  let calls := reqs.zipIdx.map fun (r, i) => (s.next + i, r)
  ({ s with open_ := s.open_ ++ calls, next := s.next + reqs.length },
    calls.map fun (id, r) => ⟨id, 1000, r⟩)

def complete (s : BState) (u : Nat) : BState × List (Rpc.Call Request) :=
  if s.completes < 2 then
    bsend { s with completes := s.completes + 1 } [.complete () u (bParts.map fun (n, r) => (n, tag r))]
  else (s, [])

def bstep (s : BState) : BIn → BState × List (Rpc.Call Request)
  | .start => bsend s [.create ()]
  | .reply id r =>
    match s.open_.lookup id with
    | none => (s, [])
    | some req =>
      let s := { s with open_ := s.open_.filter (·.1 != id) }
      match req, r, s.upload with
      | .create _, .answer (.created u), _ =>
        bsend { s with upload := some u } (bParts.map fun (n, v) => .part u n v)
      | .part u n _, .answer (.stored _), _ =>
        let s := { s with stored := n :: s.stored }
        if bParts.all (fun (m, _) => m ∈ s.stored) && s.completes == 0 then complete s u else (s, [])
      | .part u n v, _, _ =>
        if n ∈ s.retried then (s, []) else bsend { s with retried := n :: s.retried } [.part u n v]
      | .complete .., .unknown, some u => complete s u
      | _, _, _ => (s, [])

def browserProcess : Lanes.Model.Process BState BIn (Rpc.Call Request) where
  init := {}
  step := bstep

def bPort : Rpc.Port BIn (Rpc.Call Request) Request (Multipart.Answer Range String) Empty where
  called c := some c
  replied
    | .reply call r => some (call, r)
    | .start => none

def bBoot : Outside BIn (Rpc.Call Request) Bool where
  init := false
  allow started
    | .start => if started then none else some true
    | .reply .. => none
  observe started _ := started

def bStore : Outside BIn (Rpc.Call Request) (Bool × Rpc.State Store) :=
  bBoot.combine (Rpc.outside bPort (Multipart.server tag)) fun | .start => true | _ => false

def bSamples (d : Bool × Rpc.State Store) : List BIn :=
  (if !d.1 then [.start] else []) ++
  d.2.pending.eraseDups.flatMap fun call =>
    let lost := [BIn.reply call .unknown]
    match ((d.2.server.open_.find? (·.1 == call)).map (·.2) : Option Request) with
    | some (.create _) => .reply call (.answer (.created 7)) :: lost
    | some (.part _ _ r) => .reply call (.answer (.stored (tag r))) :: .reply call (.answer .refused) :: lost
    | some (.complete ..) => .reply call (.answer .completed) :: lost
    | _ => []

abbrev BW := Lanes.Model.Process.World BState BIn (Rpc.Call Request) × (Bool × Rpc.State Store)

set_option compiler.extract_closed false in
def browserCheck (_ : Unit) :=
  let fcfg : Lanes.Model.Process.FaultConfig := { mayCrash := false }
  Check.search (browserProcess.withOutsideModel bStore fcfg bSamples)
    [ .always "every listing answered completed is the parts in order" fun w =>
        w.2.2.server.completed.all fun (_, l) => l == bParts.map fun (n, r) => (n, tag r),
      .always "every object the store may hold is the parts in order" fun w =>
        (objects w.2.2.server).all (· == bParts.map (·.2)),
      .sometimes "parts answered out of order" fun w =>
        w.1.state.stored == [1, 2],
      .sometimes "a part put again after a lost answer, and completed" fun w =>
        !w.1.state.retried.isEmpty && !w.2.2.server.completed.isEmpty,
      .sometimes "complete called twice, the first answer lost, and the second answered" fun w =>
        w.2.2.server.completions.length == 2 && w.2.2.server.completed.length == 1 ]

set_option compiler.extract_closed false in
def checks : IO (List (String × Bool)) := do
  let fTask := Task.spawn flowCheck
  let bTask := Task.spawn browserCheck
  let f := fTask.get
  let b := bTask.get
  return [
    ("multipart flow: against the model, every Complete lists the plan's parts in order, done and failed only when true",
      f.ok && f.witnesses.length == 17),
    ("multipart browser: parts put at once, lost and put again, completed twice: the object is the parts in order",
      b.ok && b.witnesses.length == 3) ]

def tests : List (String × Bool) := modelTests ++ flowTests

end LanesTests.MultipartModel
