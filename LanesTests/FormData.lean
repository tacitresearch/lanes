/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes

/-!
`multipart/form-data` (`Lanes/Web/Http/Multipart.lean`): a body as Chrome sends one, read; parts
written and read back; the limits; a request's form and file, and a form posted through a front
end with no socket.
-/

namespace LanesTests.FormData

open Lanes Lanes.Http Lanes.Multipart

/-- A form with a text field and a file as Chrome 131 posts it, with a preamble Chrome does not
send and blanks after a delimiter. -/
def chrome : ByteArray :=
  "ignored preamble\r\n".toUTF8
  ++ "------WebKitFormBoundaryx7Gq2gNTjDo4Ah0S\r\n".toUTF8
  ++ "Content-Disposition: form-data; name=\"title\"\r\n\r\nHello, world\r\n".toUTF8
  ++ "------WebKitFormBoundaryx7Gq2gNTjDo4Ah0S  \r\n".toUTF8
  ++ "Content-Disposition: form-data; name=\"photo\"; filename=\"café.png\"\r\n".toUTF8
  ++ "Content-Type: image/png\r\n\r\n".toUTF8
  ++ ⟨#[0x89, 0x50, 0x4e, 0x47, 13, 10, 0x1a, 10, 0, 45, 45]⟩
  ++ "\r\n------WebKitFormBoundaryx7Gq2gNTjDo4Ah0S--\r\nepilogue".toUTF8

def chromeBoundary : String := "----WebKitFormBoundaryx7Gq2gNTjDo4Ah0S"

/-- Parts whose bytes hold line breaks, dashes and most of the delimiter, but not all of it. -/
def sample : List Part :=
  [ Part.field "name" "Ada Lovelace",
    Part.field "note" "a\r\n--B\r\n--Boun, never the whole delimiter\r\n",
    Part.file "upload" "notes \"draft\".txt" "text/plain" "line\r\n\r\nline\r\n-".toUTF8,
    {},
    { headers := [("x-empty", "")], body := ⟨#[13, 10, 13, 10]⟩ } ]

def roundTrips (limits : Limits) (b : String) (ps : List Part) : Bool :=
  match parse limits b (write b ps) with
  | .ok qs => qs == ps
  | .error _ => false

def refused (r : Except Error (List Part)) (e : Error) : Bool :=
  match r with
  | .error e' => e' == e
  | .ok _ => false

def request (b : String) (parts : List Part) : Request :=
  { method := .post, path := ["upload"], body := write b parts
    headers := [("content-type", s!"multipart/form-data; boundary=\"{b}\"")] }

def uploadRoute : Route Unit := Route.post (.seg "upload")

/-- Answers a form with its text fields and the name, type and size of its file. -/
def formRouter : Http.Router Unit String (Db.TxnM Unit String) :=
  Http.Router.of [SubRouter.mount ({ name := "main", endpoints := [
        Http.Endpoint.write "upload" uploadRoute .anon
          (fun r =>
            let file := (r.request.file? "upload").map fun p =>
              s!"{p.filename?.getD "?"} {p.contentType?.getD "?"} {p.body.size}"
            return Response.text s!"{r.request.form} {file}")
          (policy := some { csrf := false, securityHeaders := false })] } :
      Http.SubRouter Unit String (Db.TxnM Unit String) Unit)]

def tests : List (String × Bool) :=
  let chromeParts := parse {} chromeBoundary chrome
  let lb : Http.Loopback Unit String (Db.TxnM Unit String) :=
    Http.Loopback.ofSchema formRouter id ()
  let (lb, posted) := lb.send (request "LanesTestBoundary"
    [Part.field "title" "Hi", Part.file "upload" "a.bin" "application/octet-stream" ⟨#[0, 1, 2]⟩])
  let (_, plain) := lb.send
    { method := .post, path := ["upload"]
      headers := [("content-type", "application/x-www-form-urlencoded")]
      body := (Http.encodeForm [("title", "plain & simple")]).toUTF8 }
  [ ("form-data: a form as Chrome posts it, with a preamble, padding and an epilogue",
      match chromeParts with
      | .ok ps =>
        fields ps == [("title", "Hello, world")]
          && ((file? ps "photo").map fun p => (p.filename?, p.contentType?, p.body.size))
            == some (some "café.png", some "image/png", 11)
      | .error _ => false),
    ("form-data: header names are kept in lowercase",
      match chromeParts with
      | .ok (p :: _) => p.headers.map (·.1) == ["content-disposition"]
      | _ => false),
    ("form-data: the sample is valid and clear of its boundary, and reads back",
      sample.all Part.valid && sample.all (clear "Bound")
        && roundTrips {} "Bound" sample && roundTrips {} "x" []),
    ("form-data: a part holding the delimiter is not clear, and does not read back",
      let bad := [Part.field "a" "x\r\n--Bound--\r\n"]
      !bad.all (clear "Bound") && !roundTrips {} "Bound" bad),
    ("form-data: a body over bytes_max is refused",
      refused (parse { bytes_max := 10 } "Bound" (write "Bound" sample)) .tooLarge),
    ("form-data: more parts than parts_max are refused, as many are read",
      refused (parse { parts_max := 4 } "Bound" (write "Bound" sample)) .tooManyParts
        && roundTrips { parts_max := 5 } "Bound" sample),
    ("form-data: more header lines than headers_max are refused",
      refused (parse { headers_max := 1 } "Bound" (write "Bound" sample)) .tooManyHeaders
        && roundTrips { headers_max := 2 } "Bound" sample),
    ("form-data: a header line longer than headerLine_max is refused, at the bound is read",
      let okPart := [{ headers := [("x", "123456")] : Part }] -- "x: 123456" = 9 bytes
      let bigPart := [{ headers := [("x", "1234567")] : Part }] -- "x: 1234567" = 10 bytes
      roundTrips { headerLine_max := 9 } "B" okPart
        && refused (parse { headerLine_max := 9 } "B" (write "B" bigPart)) .tooLarge),
    ("form-data: refused: no delimiter, no last delimiter, no line break after a delimiter",
      refused (parse {} "B" "nothing here".toUTF8) .malformed
        && refused (parse {} "B" "--B\r\n\r\nx\r\n".toUTF8) .malformed
        && refused (parse {} "B" "--Bx\r\n\r\nx\r\n--B--".toUTF8) .malformed),
    ("form-data: a part with no header and no body, as RFC 2046's grammar allows",
      match parse {} "B" "--B\r\n\r\n--B--\r\n".toUTF8 with
      | .ok [p] => p == {}
      | _ => false),
    ("form-data: header lines and then the delimiter are a part with no body (RFC 2046)",
      match parse {} "B" "--B\r\ncontent-type: text/plain\r\n\r\n--B\r\na: 1\r\n\r\nx\r\n--B--\r\n".toUTF8 with
      | .ok [p, q] => p == { headers := [("content-type", "text/plain")] }
          && q == { headers := [("a", "1")], body := "x".toUTF8 }
      | _ => false),
    ("form-data: a header line with no colon, or a name that is no token, is refused",
      refused (parse {} "B" "--B\r\nno colon\r\n\r\nx\r\n--B--".toUTF8) .malformed
        && refused (parse {} "B" "--B\r\nbad name: v\r\n\r\nx\r\n--B--".toUTF8) .malformed),
    ("form-data: names and file names read back, quoted when they must be",
      (Part.field "my field" "v").name? == some "my field"
        && (Part.file "f" "a\\b\".txt" "text/plain" .empty).filename? == some "a\\b\".txt"),
    ("form-data: a request's form is its text fields, and its file is there by name",
      let r := request "Bound" sample
      r.form == [("name", "Ada Lovelace"), ("note", "a\r\n--B\r\n--Boun, never the whole delimiter\r\n")]
        && ((r.file? "upload").map (·.filename?)) == some (some "notes \"draft\".txt")
        && (r.file? "name").isNone),
    ("form-data: a form that is not multipart is still read as urlencoded",
      ({ method := .post, path := [], body := "a=1&b=2".toUTF8 } : Request).form
        == [("a", "1"), ("b", "2")]),
    ("form-data: a form with a file posted through the front end",
      posted.body == "[(title, Hi)] (some (a.bin application/octet-stream 3))".toUTF8),
    ("form-data: an urlencoded form posted through the front end",
      plain.body == "[(title, plain & simple)] none".toUTF8),
    ("form-data: boundary over 70 bytes, empty, or holding CR/LF is refused",
      let longB := String.ofList (List.replicate 71 'a')
      let maxB := String.ofList (List.replicate 70 'a')
      refused (parse {} "" "--\r\n--".toUTF8) .malformed
        && refused (parse {} longB (s!"--{longB}--\r\n").toUTF8) .malformed
        && refused (parse {} "a\r\nb" "--a\r\nb--\r\n".toUTF8) .malformed
        && roundTrips {} maxB [Part.field "k" "v"]),
    ("form-data: write? refuses CR/LF in boundary or headers and write strips them",
      let badPart : Part := { headers := [("x-ok", "v\r\nX-Evil: 1"), ("bad\r\nname", "2")], body := "hi".toUTF8 }
      (write? "B" [badPart]).isNone && (write? "B\r\nX" []).isNone
        && (write? "Bound" sample == some (write "Bound" sample))
        && match parse {} "B" (write "B" [badPart]) with
           | .ok [p] => p.headers == [] && p.body == "hi".toUTF8
           | _ => false),
    ("http: Request.decodeJson requires one JSON Content-Type (415), and a body of the type within its bounds (400)",
      let ok : Request :=
        { method := .post, path := [], headers := [("content-type", "application/json; charset=utf-8")]
          body := "42".toUTF8 }
      let plus : Request :=
        { method := .post, path := [], headers := [("content-type", "application/vnd.api+json")]
          body := "42".toUTF8 }
      let plainCt : Request :=
        { method := .post, path := [], headers := [("content-type", "text/plain")], body := "42".toUTF8 }
      let noCt : Request := { method := .post, path := [], body := "42".toUTF8 }
      let bigNum : Request :=
        { method := .post, path := [], headers := [("content-type", "application/json")]
          body := "123456".toUTF8 }
      let twoCt : Request :=
        { method := .post, path := [], body := "42".toUTF8
          headers := [("content-type", "application/json"), ("Content-Type", "text/plain")] }
      let notNat : Request :=
        { method := .post, path := [], headers := [("content-type", "application/json")]
          body := "\"x\"".toUTF8 }
      let notJson : Request :=
        { method := .post, path := [], headers := [("content-type", "application/json")]
          body := "{".toUTF8 }
      ok.decodeJson (α := Nat) matches .ok 42
        && plus.decodeJson (α := Nat) matches .ok 42
        && plainCt.decodeJson (α := Nat) matches .error .unsupportedMediaType
        && noCt.decodeJson (α := Nat) matches .error .unsupportedMediaType
        && twoCt.decodeJson (α := Nat) matches .error .unsupportedMediaType
        && notNat.decodeJson (α := Nat) matches .error .malformed
        && notJson.decodeJson (α := Nat) matches .error .malformed
        && bigNum.decodeJson (α := Nat) (maxDigits := 4) matches .error .malformed
        && bigNum.decodeJson (α := Nat) (maxDigits := 6) matches .ok 123456
        && JsonRefusal.unsupportedMediaType.status == 415 && JsonRefusal.malformed.status == 400),
    ("http: Response.json? reads an outside service's JSON within its bounds, whatever its Content-Type",
      let r (body : String) : Response := { status := 200, body := body.toUTF8 }
      (r "42").json? (α := Nat) == some 42
        && (r "\"x\"").json? (α := Nat) == none
        && (r "{").json? (α := Nat) == none
        && (r "123456").json? (α := Nat) (maxDigits := 4) == none
        && ({ r "[1]" with headers := [("content-type", "text/plain")] }).json? (α := List Nat)
          == some [1]),
    ("http: an Idempotency-Key is 1 to 255 visible ASCII characters, and says why it is not",
      let parse := Db.IdempotencyKeys.Key.parse
      (parse "k-1_Z~").toOption.map (·.val) == some "k-1_Z~"
        && (parse "").toOption.isNone && (match parse "" with | .error e => e == .empty | _ => false)
        && (match parse "a b" with | .error e => e == .notVisible | _ => false)
        && (match parse "é" with | .error e => e == .notVisible | _ => false)
        && (parse (String.ofList (List.replicate 255 'k'))).toOption.isSome
        && (match parse (String.ofList (List.replicate 256 'k')) with | .error e => e == .tooLong | _ => false)) ]

end LanesTests.FormData
