/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import Lanes.Services.S3
import Lanes.Services.S3.Testing
import LanesTests.Migration

/-!
The test kit itself (`Lanes/Testing/`): what its fakes refuse, a form beyond its policy
included, since a fake that lets through what the real service refuses makes a test pass that
should fail; how the browser keeps and sends cookies; and the helpers that read a response.
`LanesTests/S3.lean`, `LanesTests/S3Upload.lean` and `LanesTests/OAuth.lean` run the S3 client, uploads and
the sign-in against the fakes.
-/

namespace LanesTests.Testing

open Lanes Lanes.Http Lanes.Testing Std Std.Async

def creds : SigV4.Credentials := { accessKeyId := "AKIDEXAMPLE", secretAccessKey := ⟨"secret"⟩ }

def at_ : Civil.DateTime := Civil.DateTime.ofUnix 1700000000

def key (s : String) : S3.Key := (S3.Key.of? s).getD ⟨"k", by decide⟩

def bucket : S3.Bucket :=
  { name := "test", region := "us-east-1",
    endpoint := { host := "127.0.0.1", port := 9000, scheme := .http, addressing := .path } }

/-- A request as the server's reader hands it on. -/
def incoming (request : Request) : Request.Incoming := { request, headOnly := false, close := true }

/-- A presigned link as the fake reads it: its target read as the server's reader reads it. -/
def link (url : String) (method : Method := .get) : Request.Incoming :=
  let (path, query) := (Request.target? ("/" ++ "/".intercalate ((url.splitOn "/").drop 3)).toList)
    |>.toOption.getD ([], [])
  incoming { method, path, query, headers := [("host", "127.0.0.1:9000")] }

/-- The status the fake answers. -/
def answered (i : Request.Incoming) (objects : S3.Objects := [("a", "body".toUTF8, "text/plain", S3.etag "body".toUTF8, none)]) :
    Nat :=
  (S3.serve creds "test" "us-east-1" objects (S3.verb i) i.request).1.status

def s3Tests : List (String × Bool) :=
  let get := S3.presign bucket creds at_ .get (key "a") ⟨600, by decide⟩
  [ ("kit s3: a presigned link the fake's secret signed is answered",
      answered (link get) == 200),
    ("kit s3: a link signed with another secret, or changed, is refused as S3 refuses it",
      answered (link (S3.presign bucket { creds with secretAccessKey := ⟨"other"⟩ } at_ .get
          (key "a") ⟨600, by decide⟩)) == 403
        && answered (link (get.replace "/test/a?" "/test/b?")) == 403
        && answered (link get .delete) == 403),
    ("kit s3: a request with no signature is refused",
      answered (incoming { method := .get, path := ["test", "a"] }) == 403),
    ("kit s3: a link for another bucket is not found",
      answered (link (S3.presign { bucket with name := "other" } creds at_ .get (key "a")
        ⟨600, by decide⟩)) == 404),
    ("kit s3: ranges as S3 reads them",
      S3.range? "bytes=2-5" 10 == some (2, 6) && S3.range? "bytes=-3" 10 == some (7, 10)
        && S3.range? "bytes=4-" 10 == some (4, 10) && S3.range? "items=1-2" 10 == none
        && S3.range? "bytes=9-12" 10 == some (9, 10) && S3.range? "bytes=10-12" 10 == none),
    ("kit s3: an empty object has no range S3 answers", S3.range? "bytes=0-5" 0 == none),
    ("kit s3: a 416 says the object's size, so only an empty object's reads as the empty object",
      let objects : S3.Objects :=
        [("e", .empty, "text/plain", S3.etag .empty, none), ("a", "body".toUTF8, "text/plain", S3.etag "body".toUTF8, none)]
      let got (k range : String) : S3.Answer :=
        let i := link (S3.presign bucket creds at_ .get (key k) ⟨600, by decide⟩)
        let request := { i.request with headers := i.request.headers ++ [("range", range)] }
        S3.interpret (.get (key k) (some (S3.Range.span 0 5 (by decide))))
          (S3.serve creds "test" "us-east-1" objects (S3.verb i) request).1
      got "e" "bytes=0-5" == .object { size := 0 } .empty
        && got "a" "items=0-5" == .refused 416 "InvalidRange"
        && got "a" "bytes=0-5" matches .object _ _) ]

/-- A form posted to the fake's bucket. -/
def formPost (fields : List (String × String)) (file : ByteArray) : Request.Incoming :=
  let boundary := "kit-boundary"
  let body := S3.formBody boundary fields "clip.mp4" file
  incoming { method := .post, path := ["test"], body
             headers := [("host", "127.0.0.1:9000"), ("content-length", toString body.size),
               ("content-type", s!"multipart/form-data; boundary={boundary}")] }

/-- The status and the error code the fake answers a form at `now_s`, and what it then holds. -/
def posted (i : Request.Incoming) (now_s : Int := at_.toUnix + 1) : Nat × String × S3.Objects :=
  let (reply, st) := S3.serveAll creds "test" "us-east-1" now_s {} i
  let text := (String.fromUTF8? reply.body).getD ""
  let code := (((text.splitOn "<Code>")[1]?).map (·.splitOn "</Code>" |>.headD "")).getD ""
  (reply.status, code, st.objects)

def formTests : List (String × Bool) :=
  let policy : S3.Post.Policy := { key := .exact (key "up/a"), length := ⟨2, 10, by decide, by decide⟩
                                   contentType := some "video/mp4", expiry := ⟨600, by decide⟩ }
  let form := S3.Post.form bucket creds at_ policy
  let set (name value : String) := form.fields.map fun (n, v) => if n == name then (n, value) else (n, v)
  let clip := "a clip".toUTF8
  let (stored, _, held) := posted (formPost form.fields clip)
  [ ("kit s3: a form under its policy, its file in range, is stored with its type",
      stored == 204 && held.lookup "up/a" == some (clip, "video/mp4", S3.etag clip, none)),
    ("kit s3: a file larger or smaller than the policy's range is refused as S3 refuses it",
      (posted (formPost form.fields (ByteArray.mk (Array.replicate 11 0)))).1 == 400
        && (posted (formPost form.fields (ByteArray.mk (Array.replicate 11 0)))).2.1 == "EntityTooLarge"
        && (posted (formPost form.fields "a".toUTF8)).2.1 == "EntityTooSmall"),
    ("kit s3: a form signed with another secret, or its policy changed, is refused",
      let other := S3.Post.form bucket { creds with secretAccessKey := ⟨"other"⟩ } at_ policy
      let wider := S3.Post.document bucket creds at_ { policy with length := ⟨2, 100, by decide, by decide⟩ }
      (posted (formPost other.fields clip)).2.1 == "SignatureDoesNotMatch"
        && (posted (formPost (set "policy" wider.encode) clip)).2.1 == "SignatureDoesNotMatch"),
    ("kit s3: another key, another type, a field the policy does not name, and expired, refused",
      (posted (formPost (set "key" "up/b") clip)).2.1 == "AccessDenied"
        && (posted (formPost (set "Content-Type" "text/html") clip)).2.1 == "AccessDenied"
        && (posted (formPost (("acl", "public-read") :: form.fields) clip)).2.1 == "AccessDenied"
        && (posted (formPost form.fields clip) (at_.toUnix + 600)).2.1 == "AccessDenied"),
    ("kit s3: a form's success_action_redirect and success_action_status are signed and obeyed",
      let reply (p : S3.Post.Policy) :=
        (S3.serveAll creds "test" "us-east-1" (at_.toUnix + 1) {}
          (formPost (S3.Post.form bucket creds at_ p).fields clip)).1
      let sent := reply { policy with successActionRedirect := some "https://app.example/done?x=1"
                                      successActionStatus := some .created }
      let created := reply { policy with successActionStatus := some .created }
      sent.status == 303 && (sent.headers.lookup "Location").any
          (·.startsWith "https://app.example/done?x=1&bucket=test&key=up%2Fa&etag=")
        && created.status == 201
        && (((String.fromUTF8? created.body).getD "").splitOn "<Key>up/a</Key>").length == 2
        && (reply { policy with successActionStatus := some .ok }).status == 200
        && (posted (formPost (("success_action_status", "201") :: form.fields) clip)).2.1
          == "AccessDenied") ]

def browserTests : List (String × Bool) :=
  let parse := Browser.Cookie.parse "site.test" true 1000
  let site : Browser.Cookie := { name := "s", value := "1", domain := "site.test" }
  [ ("kit browser: a set-cookie keeps its name, value, path and expiry, and Max-Age=0 clears",
      parse "s=abc; Path=/sign-in; Max-Age=600; HttpOnly"
          == some ({ site with value := "abc", path := "/sign-in", expires_ms := some 601000 }, false)
        && parse "s=; Path=/; Max-Age=0" == some ({ site with value := "", expires_ms := some 1000 }, true)
        && parse "no value" == none
        && parse "__Host-lanes-sign-in=t.v; Path=/; Max-Age=600; HttpOnly; Secure; SameSite=Lax"
          == some ({ site with name := "__Host-lanes-sign-in", value := "t.v",
                               expires_ms := some 601000, secure := true }, false)),
    ("kit browser: Expires is an HTTP date, one past clears, and Max-Age wins over it",
      (Browser.Cookie.parse "site.test" true 0 "s=1; Expires=Thu, 01 Jan 1970 00:00:10 GMT").map (·.1.expires_ms)
          == some (some 10000)
        && (parse "s=1; Expires=Thu, 01 Jan 1970 00:00:01 GMT").map (·.2) == some true
        && (parse "s=1; Max-Age=5; Expires=Thu, 01 Jan 1970 00:00:01 GMT").map (·.2) == some false),
    ("kit browser: a cookie expires at its time",
      (parse "s=1; Max-Age=5").any fun (c, _) =>
        c.goesTo "site.test" true 5999 [] && !c.goesTo "site.test" true 6000 []),
    ("kit browser: a Domain the host is under goes to every host under it; another is refused",
      (parse "s=1; Domain=.Site.test").any (fun (c, _) => !c.hostOnly && c.domain == "site.test"
          && c.goesTo "a.site.test" true 1000 [] && c.goesTo "site.test" true 1000 []
          && !c.goesTo "othersite.test" true 1000 [])
        && parse "s=1; Domain=other.test" == none
        && (Browser.Cookie.parse "a.site.test" true 1000 "s=1; Domain=site.test").isSome
        && Browser.Cookie.parse "127.0.0.1" true 1000 "s=1; Domain=0.0.1" == none),
    ("kit browser: a cookie without Domain goes to its host alone",
      (parse "s=1").any fun (c, _) => c.goesTo "site.test" true 1000 [] && !c.goesTo "a.site.test" true 1000 []),
    ("kit browser: Secure is kept and sent over a secure channel only, and the prefixes need it",
      Browser.Cookie.parse "site.test" false 1000 "s=1; Secure" == none
        && (parse "s=1; Secure").any (fun (c, _) =>
          c.goesTo "site.test" true 1000 [] && !c.goesTo "site.test" false 1000 [])
        && parse "__Secure-s=1" == none && parse "__Host-s=1; Secure; Domain=site.test" == none
        && parse "__Host-s=1; Secure; Path=/a" == none && (parse "__Secure-s=1; Secure; Path=/a").isSome),
    ("kit browser: a cookie goes where its path covers the request",
      let c : Browser.Cookie := { name := "s", value := "v", path := "/sign-in" }
      c.covers ["sign-in", "id", "callback"] && c.covers ["sign-in"] && !c.covers ["sign-inx"]
        && !c.covers [] && ({ c with path := "/" } : Browser.Cookie).covers []),
    ("kit browser: the channel is secure over HTTPS and on a loopback host",
      secureOrigin "https://site.test" && secureOrigin "http://127.0.0.1:80"
        && secureOrigin "http://localhost:3000" && !secureOrigin "http://site.test"
        && siteOf "http://Site.Test:8080/x" == "site.test" && siteOf "http://[::1]:80" == "[::1]"),
    ("kit browser: a redirect's method, as browsers follow it",
      redirectMethod 303 .post == some .get && redirectMethod 302 .post == some .get
        && redirectMethod 307 .post == some .post && redirectMethod 302 .put == some .put
        && redirectMethod 200 .get == none) ]

def page : Option Response :=
  some { (Response.ofText "text/html"
    "<form><input name=\"csrf\" value=\"a&amp;b\"/></form><p>&lt;x&gt; &quot;y&quot;</p>")
    with headers := [("set-cookie", "s=1; Path=/"), ("set-cookie", "t=2; Path=/"), ("location", "/v/3")] }

def httpTests : List (String × Bool) :=
  [ ("kit http: a page's hidden field, unescaped", field page "csrf" == some "a&b"),
    ("kit http: the text between two markers, unescaped",
      between page "<p>" "</p>" == some "<x> \"y\"" && between page "<q>" "</q>" == none),
    ("kit http: a cookie a response sets, by name", setCookie page "t" == some "2"
      && setCookie page "u" == none),
    ("kit http: the status, the location and the text, and none without a response",
      status page == 200 && location page == "/v/3" && shows page "&lt;x&gt;"
        && status none == 0 && text (none : Option Http.Response) == ""),
    ("kit http: a URL's query, decoded, and a path's segments",
      queryOf "https://a.example/p?x=1&y=a%20b" == [("x", "1"), ("y", "a b")] && segments "/v/3/" == ["v", "3"]) ]

def providerTests : List (String × Bool) :=
  let u : OAuth.User := { subject := "7", login := "octo", name := some "Mona \"the\" Cat" }
  let parse (s : String) := (Json.parse s).toOption.getD .null
  [ ("kit provider: the user API's answers read back as the identity of the user",
      (OAuth.readUser "https://hub.example" [parse (OAuth.userJson u), parse (OAuth.emailsJson u)]).toOption
        == some { issuer := "https://hub.example", subject := "7", email := some "7@example.com",
                  emailVerified := true, name := Lanes.OAuth.DisplayName.of? "Mona \"the\" Cat" }),
    ("kit provider: a subject that is not a number is a string, and no address no email",
      (OAuth.readUser "i" [parse (OAuth.userJson { subject := "x\"y", email := none }),
        parse (OAuth.emailsJson { subject := "x\"y", email := none })]).toOption.any
        fun id => id.subject == "x\"y" && id.email.isNone && id.name.map (·.val) == some "x\"y") ]

/-- Counting to three, a step at a time. -/
def counting : Check.Machine Nat Unit where
  init := [0]
  next n := if n < 3 then [((), n + 1)] else []

def runTests : List (String × Bool) :=
  let below := [Check.Property.always "below four" fun n => n < 4]
  let complete := Check.search counting below
  let bounded := Check.search counting below { depth_max := some 1 }
  let failed := Check.search counting [.always "below two" fun n => n < 2]
  let results := [Result.check "all" complete, Result.check "cut" bounded "the report"]
  let exactly := Check.search counting below { states_max := 4 }
  let missing := [Check.Property.sometimes "three" (· == (3 : Nat))]
  let short := Check.search counting missing { states_max := 3 }
  let shallow := Check.search counting missing { depth_max := some 2 }
  let absent := Check.search counting [.sometimes "four" (· == 4)]
  let zero := Check.search counting below { depth_max := some 0 }
  let fork : Check.Machine Nat Unit := { init := [0, 1], next := counting.next }
  let both := Check.search fork below { states_max := 1, depth_max := some 0 }
  let violated := Check.search (L := Unit) { fork with next := fun _ => [] } below
    { states_max := 1, checkDeadlock := true }
  let live := Check.live counting .none [⟨"three", (· == 3), fun _ => true⟩] { states_max := 3 }
  let detail := short.render toString (fun _ => "next")
  [ ("search reports the first refused state, never a merely full queue",
      exactly.ok && exactly.cutoffs == {} && short.cutoffs == { states := some 3 }
        && short.verdict.exitCode == 2 && detail.startsWith "INCOMPLETE" && detail.contains "states_max=3"
        && detail.contains "three" && (toJson [Result.check "cut" short detail]).compress.contains "states_max=3"),
    ("search records depth zero and both limits together",
      zero.cutoffs == { depth := some 0 } && both.cutoffs == { states := some 1, depth := some 0 }),
    ("liveness reports a missing trigger as incomplete when exploration stopped early",
      live.verdict.exitCode == 2 && live.cutoffs.states == some 3
        && (live.render toString (fun _ => "next")).contains "states_max=3"),
    ("a missing witness at a state or depth bound leaves the search undecided",
      [short, shallow].all fun r => r.passed && !r.ok && r.verdict == .bounded
        && (r.failure matches some (.unreached ["three"])) && (Result.check "cut" r).status == .bounded),
    ("search with a missing witness fails on a complete graph",
      !absent.passed && !absent.ok && absent.verdict.exitCode == 1),
    ("a real deadlock after truncation still fails", violated.cutoffs.states == some 1
      && !violated.passed && violated.verdict.exitCode == 1),
    ("kit runner: a complete pass passes, a search cut by a bound is bounded, a violation fails",
      (Result.check "c" complete).status == .passed && (Result.check "b" bounded).status == .bounded
        && (Result.check "f" failed).status == .failed && complete.ok && !bounded.ok
        && bounded.passed && !failed.passed),
    ("kit runner: the exit code is 0 for complete passes, 2 with a bounded one, 1 with a failure",
      exitCode [Result.check "c" complete] == 0 && exitCode results == 2
        && exitCode (results ++ Result.tests [("t", false)]) == 1
        && complete.verdict.exitCode == 0 && bounded.verdict.exitCode == 2
        && failed.verdict.exitCode == 1),
    ("kit runner: the text gives each detail, a line for each result, or each that did not pass, and the counts",
      render (results ++ Result.tests [("t", false)])
        == "ok (check) all\nthe report\nBOUNDED (check) cut\nFAIL (test) t\n1 passed, 1 bounded, 0 skipped, 1 failed"
      && render results 2 == "1 passed, 1 bounded, 0 skipped, 0 failed"
      && render results (passes := false) == "the report\nBOUNDED (check) cut\n1 passed, 1 bounded, 0 skipped, 0 failed"),
    ("kit runner: a skipped test is no pass, has its line though passes have none, and leaves "
        ++ "the exit code 0; it fails when what it needs is required, by name or by `all`",
      let skipped := Result.skipped [] "live" .postgres
      skipped.status == .skipped && exitCode [skipped] == 0
        && render [skipped, .ofBool .test "t" true] (passes := false)
          == "SKIPPED (test) live: needs postgres\n1 passed, 0 bounded, 1 skipped, 0 failed\n\
            1 did not run: LANES_REQUIRE naming what they need, or all, makes that a failure"
        && (Result.ofSkips (some "openssl") [("live", .postgres)]).map (·.status) == [.skipped]
        && (Result.ofSkips (some "openssl, postgres") [("live", .postgres)]).map (·.status) == [.failed]
        && (Result.ofSkips (some "all") [("live", .go)]).map (·.status) == [.failed]
        && (Result.ofSkips none [("live", .go)]).map (·.status) == [.skipped]),
    ("kit runner: a name in `LANES_REQUIRE` that is no need fails the run, with or without a skip",
      exitCode (Result.ofSkips (some "postgress") []) == 1
        && exitCode (Result.ofSkips (some "postgres,python3") [("live", .go)]) == 1
        && exitCode (Result.ofSkips (some "postgres,,all") []) == 0),
    ("kit runner: an application's own need is one its report names, and a skip for any other "
        ++ "own need fails",
      exitCode (Result.ofSkips (some "kafka") [] ["kafka"]) == 0
        && exitCode (Result.ofSkips (some "kafka") [] []) == 1
        && (Result.ofSkips (some "kafka") [("live", .own "kafka")] ["kafka"]).map (·.status) == [.failed]
        && (Result.ofSkips (some "all") [("live", .own "kafka")] ["kafka"]).map (·.status) == [.failed]
        && (Result.ofSkips (some "go") [("live", .own "kafka")] ["kafka"]).map (·.status) == [.skipped]
        && (Result.ofSkips (some "kafka") [("live", .own "kafak")] ["kafka"]).map (·.status) == [.failed]
        && (Result.ofSkips none [("live", .own "kafka")]).map (·.status) == [.failed]),
    ("kit runner: every need is read back from its name",
      Need.all.all fun need => Need.parse (some need.label) == ([need], [])),
    ("kit runner: the JSON gives the counts and each result with its kind and status",
      (toJson [Result.check "cut" bounded "the report", .ofBool .proof "proofs" false]).compress
        == "{\"passed\":0,\"bounded\":1,\"skipped\":0,\"failed\":1,\"results\":[{\"name\":\"cut\",\"kind\":\"check\",\"status\":\"bounded\",\"detail\":\"the report\"},{\"name\":\"proofs\",\"kind\":\"proof\",\"status\":\"failed\",\"detail\":\"\"}]}"),
    ("kit runner: `--json` asks for JSON, and Lake's trace lines are left out of a build's messages",
      wantsJson ["fast", "--json"] && !wantsJson ["fast"]
        && messages "trace: .> lean A.lean\nerror: A.lean:1:0: unknown\n" == "error: A.lean:1:0: unknown") ]

/-- Counting to `n`, a step at a time. -/
def countingTo (n : Nat) : Check.Machine Nat Unit where
  init := [0]
  next k := if k < n then [((), k + 1)] else []

/-- How far `loggedCheck` counts: far enough that its search takes a time a clock sees. -/
def orderStates : Nat := 300000

/-- A model check as an example declares one: an action whose search is a closed pure term. -/
def closedCheck : IO Result := do
  let report := Check.search (countingTo orderStates) [.always "counted" fun k => k ≤ orderStates]
  return .check "closed" report

/-- `Testing.run` of a check declared as an example declares it computes its search when the
step runs, not as the program starts: the step takes about as long as the same search of a size
read at run time, which nothing can compute before. -/
def orderTests : IO (List (String × Bool)) := do
  let start ← IO.monoNanosNow
  let code ← Testing.run [] [.checks [closedCheck]] (print := fun _ => pure ())
  let inStep := (← IO.monoNanosNow) - start
  let size ← IO.mkRef orderStates
  let start ← IO.monoNanosNow
  let fresh := Check.search (countingTo (← size.get)) [.always "counted" fun k => k ≤ orderStates]
  let ran := fresh.passed
  let atRunTime := (← IO.monoNanosNow) - start
  return [
    ("kit runner: `Testing.run` computes a check's closed search in its step, not as the program starts",
      code == 0 && ran && atRunTime ≥ 10000000 && inStep * 4 ≥ atRunTime) ]

/-- `report` as a test program calls it, and `build` of a module that does not exist. -/
def runnerTests : IO (List (String × Bool)) := do
  let printed ← IO.mkRef ""
  let print := fun s => printed.set s
  let complete := Check.search counting [.always "below four" fun n => n < 4]
  let code ← Testing.print ["--json"] [Result.check "all" complete] (print := print)
  let json ← printed.get
  let bounded ← Testing.print [] [Result.check "cut" (Check.search counting [] { depth_max := some 1 })]
    (print := print)
  let before ← skips.get
  let none ← skip "kit runner: a test that cannot run" .network
  let recorded ← skips.get
  skips.set before
  let text ← printed.get
  let missing ← build "missing" ["LanesTests.NoSuchModule"]
  return (← orderTests) ++ [
    ("kit runner: a test program prints the results as asked and exits as `exitCode` says",
      code == 0 && json.startsWith "{\"passed\":1," && bounded == 2
        && text == "BOUNDED (check) cut\n0 passed, 1 bounded, 0 skipped, 0 failed"),
    ("kit runner: `skip` answers no result and records the test for `report`",
      none == [] && recorded.toList == before.toList ++ [("kit runner: a test that cannot run", .network)]),
    ("kit runner: a proof module that does not build is a failure of kind proof, with Lake's message",
      missing.kind == .proof && missing.status == .failed && !missing.detail.isEmpty) ]

def note : Static.Asset := Static.Asset.ofText ["note.txt"] "a note"

/-- A router of one asset under a rate limit of two requests: what it answers shows whether a
session's requests each see the state the ones before left. -/
def noteRouter : Router Unit String Db.NoCmd :=
  Router.of [({ name := "notes", endpoints := [.static "note" [note]] } :
    SubRouter Unit String Db.NoCmd).mount]
    (rateLimit := some {
      config := { bucket := { count := 1, period_ms := 600000, burst := 2 }, keys_max := 8,
                  sweep_ms := 600000 }
      keyOf := fun _ _ => some "all" })

open Loopback (fetch peek) in
def sessionTests : List (String × Bool) :=
  let (statuses, bodies) := (Loopback.ofUnit noteRouter).session do
    let first ← fetch note.request
    let peeked ← peek fun lb => (lb.send note.request).2
    let second ← fetch note.request
    let third ← fetch note.request
    return ([first.status, peeked.status, second.status, third.status], [text first, text peeked])
  [ ("kit loopback: a session sends each request on the state the ones before left, and `peek` keeps it",
      statuses == [200, 200, 200, 429] && bodies == ["a note", "a note"]),
    ("kit http: `text` and `shows` read a page's text, a response and an answer that may not come",
      shows "a note" "note" && !shows "a note" "page"
        && text (Response.text "a note" 200) == "a note"
        && shows (Response.text "a note" 200) "note" && shows (some (Response.text "a note" 200)) "note") ]

def edit : Route Int64 := .post ("notes" /> .int64 </ "edit")

def routeTests : List (String × Bool) :=
  let r := edit.formRequest 7 () [("body", "a b&c")] [("origin", "http://a.example")]
  [ ("kit route: a form request is the route's, its fields encoded under their content type",
      (edit.match? r).map (·.1) == some 7 && r.method == .post
        && r.header? "content-type" == some "application/x-www-form-urlencoded"
        && r.header? "origin" == some "http://a.example"
        && parseForm ((String.fromUTF8? r.body).getD "") == [("body", "a b&c")]),
    ("kit route: a form request keeps the content type its headers give, and adds none",
      ((edit.formRequest 7 () [] [("Content-Type", "text/plain")]).headers.filter
        (·.1.toLower == "content-type")) == [("Content-Type", "text/plain")]),
    ("kit route: a request from htmx says so, and one not from htmx does not",
      r.fromHtmx.isHtmx && !r.isHtmx && r.fromHtmx.body == r.body) ]

def migrationTests : List (String × Bool) :=
  open LanesTests.Migration in
  [ ("kit migrations: the pinned migrations make the declared tables",
      migrationsDeclare [notesFirst] NotesV1Db.schema
        && migrationsDeclare [notesFirst, addStars] NotesV2Db.schema
        && migrationsDeclare [notesFirst] (NotesV1Db.schema.map ({ · with live := true }))),
    ("kit migrations: a table declared and not made, or made and not declared, or changed since, fails",
      !migrationsDeclare [] NotesV1Db.schema && !migrationsDeclare [notesFirst] []
        && !migrationsDeclare [notesFirst] NotesV2Db.schema
        && !migrationsDeclare [notesFirst, .ofOps "0002_other.sql" [.createTable { notesV1 with name := "other" }]]
          (NotesV1Db.schema ++ NotesV1Db.schema)
        && !migrationsDeclare [notesFirst] (NotesV1Db.schema ++ NotesV1Db.schema)
        && !migrationsDeclare [notesFirst, addStars] NotesV1Db.schema) ]

def subscribed (handle : String) (cookie : List (String × String)) : Response :=
  let r := (Live.SubResponse.subscribed handle 1).toHttpResponse 200
  { r with headers := r.headers ++ cookie.map fun (k, v) => ("set-cookie", s!"{k}={v}; Path=/_lanes/live; HttpOnly") }

def liveTests : List (String × Bool) :=
  let made := Live.Sub.answered [("session", "s")] (subscribed "h1" [(Http.Live.subCookieName, "one")])
  let again := made.bind fun sub => Live.Sub.answered sub.cookies (subscribed "h1" [(Http.Live.subCookieName, "two")])
  let unset := again.bind fun sub => Live.Sub.answered sub.cookies (subscribed "h1" [])
  let emptied := again.bind fun sub => Live.Sub.answered sub.cookies (subscribed "h1" [(Http.Live.subCookieName, "")])
  let expired := again.bind fun sub => Live.Sub.answered sub.cookies
    { (subscribed "h1" []) with headers := [("set-cookie", s!"{Http.Live.subCookieName}=two; Max-Age=0")] }
  let req := Live.request "http://a.example" (.create (Live.watches ["t0", "t1"])) [("session", "s")]
  [ ("kit live: a subscription request is a POST from the origin, with its cookies and its watches numbered",
      req.method == .post && req.path == Http.Live.streamPath
        && req.header? "origin" == some "http://a.example"
        && req.header? "cookie" == some "session=s"
        && ((String.fromUTF8? req.body).bind fun b => (Json.parse b >>= Http.Live.SubRequest.ofJson?).toOption)
          == some (.create [{ id := 0, token := "t0" }, { id := 1, token := "t1" }])),
    ("kit live: a subscription keeps its handle and cookies, and the server's newest live cookie",
      made.map (·.handle) == some "h1"
        && made.map (·.cookies) == some [("session", "s"), (Http.Live.subCookieName, "one")]
        && again.map (·.cookies) == some [("session", "s"), (Http.Live.subCookieName, "two")]
        && unset.map (·.cookies) == again.map (·.cookies)),
    ("kit live: a live cookie the server clears, emptied or expired, is dropped",
      emptied.map (·.cookies) == some [("session", "s")] && expired.map (·.cookies) == some [("session", "s")]),
    ("kit live: an answer that subscribes nothing is no subscription",
      (Live.Sub.answered [] ((Live.SubResponse.err "full" "conns_max").toHttpResponse 503)).isNone
        && (Live.Sub.answered [] (Response.text "not json" 200)).isNone
        && (Live.Sub.answered [] ((Live.SubResponse.subscribed "h1" 1).toHttpResponse 404)).isNone
        && (Live.Sub.answered [] ((Live.SubResponse.closed "h1").toHttpResponse 200)).isNone) ]

def tests : List (String × Bool) :=
  s3Tests ++ formTests ++ browserTests ++ httpTests ++ providerTests
    ++ runTests ++ sessionTests ++ routeTests ++ migrationTests ++ liveTests

/-- The browser against a site of `listen` that sets a cookie, clears it, and has a form. -/
def live : Async (List (String × Bool)) := do
  let (server, port) ← listen fun r => do
    let cookie := (r.header? "cookie").getD "none"
    let origin := (r.header? "origin").getD "none"
    let answer := Response.text s!"{r.method == .post} {cookie} {origin} {(String.fromUTF8? r.body).getD ""}"
    match r.path with
    | ["set"] => return { answer with headers := answer.headers ++ [("set-cookie", "s=1; Path=/")] }
    | ["clear"] => return { answer with headers := answer.headers ++ [("set-cookie", "s=; Path=/; Max-Age=0")] }
    | ["notes", "7", "edit"] => return { answer with body := ("edit " ++ text (some answer)).toUTF8 }
    | ["form"] => return Response.html ("<form method=\"post\" action=\"/show\">"
        ++ "<input type=\"hidden\" name=\"csrf\" value=\"t&amp;1\"><input name=\"note\" value=\"n\">"
        ++ "<input type=\"checkbox\" name=\"on\" checked><input type=\"checkbox\" name=\"off\" value=\"x\">"
        ++ "<input type=\"radio\" name=\"r\" value=\"a\"><input type=\"radio\" name=\"r\" value=\"b\" checked>"
        ++ "<select name=\"s\"><option value=\"1\">one</option><option selected>two</option></select>"
        ++ "<select name=\"first\"><option>f</option><option>g</option></select>"
        ++ "<textarea name=\"t\">hi</textarea><input name=\"d\" value=\"no\" disabled>"
        ++ "<input type=\"submit\" name=\"go\" value=\"Go\"></form>")
    | ["go"] => return { Response.redirect "/show" 302 with
        headers := [("location", "/show"), ("set-cookie", "r=1; Path=/")] }
    | ["see"] => return Response.redirect "http://site.test/show"
    | ["temp"] => return Response.redirect "show" 307
    | ["away"] => return Response.redirect "http://elsewhere.test/show" 302
    | ["loop"] => return Response.redirect "/loop" 302
    | ["short"] => return { answer with headers := answer.headers ++ [("set-cookie", "e=1; Path=/; Max-Age=1")] }
    | ["secure"] => return { answer with headers := answer.headers ++ [("set-cookie", "z=1; Path=/; Secure")] }
    | _ => return answer
  let b ← Browser.new port "http://site.test"
  let first ← b.get ["show"]
  let _ ← b.get ["set"]
  let kept ← b.post ["show"] [("a", "b c")]
  let _ ← b.get ["clear"]
  let cleared ← b.get ["show"]
  let _ ← b.get ["set"]
  b.forget "s"
  let forgotten ← (b.at port).get ["show"]
  let form ← b.get ["form"]
  let submitted ← b.submit form (.post (.seg "show") : Route Unit) () () [("x", "y")]
  let forged ← b.submit form (.post (.seg "show") : Route Unit) () () [("csrf", "forged")]
  let noForm ← b.submit form (.post (.seg "other") : Route Unit) () ()
  let unfollowed ← b.get ["go"]
  let now ← IO.mkRef 0
  let f := { ← Browser.new port "http://site.test" (redirects := 3) with clock := now.get }
  let followed ← f.get ["go"]
  let seeOther ← f.post ["see"] [("a", "1")]
  let temporary ← f.post ["temp"] [("a", "1")]
  let away ← f.get ["away"]
  let loop ← f.get ["loop"]
  let _ ← f.get ["short"]
  now.set 999
  let before ← f.get ["show"]
  now.set 1000
  let after ← f.get ["show"]
  let _ ← f.get ["secure"]
  let plain ← f.cookie "z"
  let tls ← Browser.new port "http://site.test" (secure := true)
  let _ ← tls.get ["secure"]
  let overTls ← tls.get ["show"]
  let typed ← Browser.new port "http://site.test"
  let sent ← typed.send edit 7 () [("a", "b c")]
  let gotten ← typed.send (.get (.seg "show") : Route Unit) () ()
  server.close
  return [
    ("kit browser: no redirect is followed unless asked", status unfollowed == 302),
    ("kit browser: a redirect within the site is followed, its cookie kept; 303 fetches, 307 posts again",
      text followed == "false r=1 none " && text seeOther == "false r=1 none "
        && text temporary == "true r=1 http://site.test a=1"),
    ("kit browser: a redirect off the site, or past the hops allowed, is given to the test",
      status away == 302 && location away == "http://elsewhere.test/show" && status loop == 302),
    ("kit browser: a cookie is sent until it expires by the browser's clock",
      text before == "false r=1; e=1 none " && text after == "false r=1 none "),
    ("kit browser: a Secure cookie is not kept over plain HTTP, and kept and sent over TLS",
      plain.isNone && text overTls == "false z=1 none "),
    ("kit browser: a cookie the site set is sent back, a form from its origin, then cleared",
      text first == "false none none "
        && text kept == "true s=1 http://site.test a=b%20c"
        && text cleared == "false none none "),
    ("kit browser: a typed route is sent as its method and path, a form only when it posts",
      text sent == "edit true none http://site.test a=b%20c" && text gotten == "false none none "),
    ("kit browser: a cookie forgotten is not sent; a form sends what it holds as a browser does (checked boxes and radios, selected options, text, no disabled control or button), a field the test names in place of the form's, and a form the page lacks is not sent",
      text forgotten == "false none none "
        && text submitted == "true none http://site.test csrf=t%261&note=n&on=on&r=b&s=two&first=f&t=hi&x=y"
        && text forged == "true none http://site.test note=n&on=on&r=b&s=two&first=f&t=hi&csrf=forged"
        && noForm.isNone) ]


end LanesTests.Testing
