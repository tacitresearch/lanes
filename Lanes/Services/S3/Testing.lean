/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Testing.Http
public import Lanes.Services.S3.IO.Client
public import Lanes.Services.S3.Post
public import Lanes.Lib.Crypto.Md5

/-!
A fake S3 for tests, over plain HTTP on a local port, on the test kit's server
(`Testing.serve`): one bucket, named by path, whose objects are kept in a reference. It checks
each request's signature as S3 would, from the request as the server's reader read it, with the
same secret: in the `Authorization` header, with the payload's hash, and the session token when
the credentials have one; or in the query of a presigned link, with its expiry. A request not signed so is refused as S3 refuses it, `403
SignatureDoesNotMatch`. It answers `PUT`, `GET` (with a range), `HEAD`, `DELETE` and
ListObjectsV2. It takes a browser's `POST` form only with its policy's signature, before its
expiry, with every condition met and every field named, and refuses as S3 does
(`EntityTooLarge`, `EntityTooSmall`, `AccessDenied`), and answers one it takes with the redirect
or the status the form names (`uploaded`). It takes multipart uploads with S3's part
sizes, part order and ETags, and answers a Complete made twice the same. Of an upload begun with
`x-amz-checksum-algorithm` it wants each part's SHA-256, with the part (`BadDigest` for another,
`InvalidRequest` for none) and in the Complete (`InvalidPart`, `InvalidRequest`), and answers a
`HEAD` that asks with the object's, as AWS makes it: the SHA-256 of the parts', `-` and their
number. `Fake.refuse n` has it
answer the next `n` signed requests `503 SlowDown`, as S3 does under load, so that a test can
see a retry. `follow` fetches a link as a browser does, with no credentials, and `postForm`
posts a form as a browser's `FormData`.
-/

@[expose] public section

namespace Lanes.Testing.S3

open Lanes Lanes.S3 Lanes.Http Std Std.Async

/-- The method of a request as it is signed: `HEAD`, which the reader reads as `GET`, apart. -/
def verb (i : Request.Incoming) : String :=
  if i.headOnly then "HEAD" else SigV4.verb i.request.method

def answer (status : Nat) (headers : List (String × String)) (body : ByteArray) : Response :=
  { status, headers, body }

def failure (status : Nat) (code : String) : Response :=
  answer status [("Content-Type", "application/xml")]
    s!"<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<Error><Code>{code}</Code></Error>".toUTF8

/-- `yyyymmddThhmmssZ` as the time it names. -/
private def time? (s : String) : Option Civil.DateTime := do
  let cs := s.toList
  unless cs.length == 16 && cs[8]? == some 'T' && cs[15]? == some 'Z' do none
  let num (from_ n : Nat) := (String.ofList ((cs.drop from_).take n)).toNat?
  let date ← Civil.Date.mk? (← num 0 4) (← num 4 2) (← num 6 2)
  return Civil.DateTime.ofUnix (date.toDays * 86400 + (← num 9 2) * 3600 + (← num 11 2) * 60
    + (← num 13 2))

private def decodePair (pair : String) : Option (String × String) :=
  match pair.splitOn "=" with
  | [k] => (percentDecode k).map (·, "")
  | k :: v => do return (← percentDecode k, ← percentDecode ("=".intercalate v))
  | [] => none

private def splitTarget (target : String) : Option (List String × List (String × String)) := do
  let (path, query) := match target.splitOn "?" with
    | [p] => (p, "")
    | p :: q => (p, "?".intercalate q)
    | [] => ("", "")
  let path ← match path.toList with
    | '/' :: rest => some rest
    | _ => none
  let segments ← (path.splitOn '/').mapM fun s => percentDecode (String.ofList s)
  let query ← if query.isEmpty then some [] else (query.splitOn "&").mapM decodePair
  return (segments, query)

/-- The value after `name=` in an `Authorization` header. -/
private def authField (auth name : String) : Option String :=
  (auth.splitOn (name ++ "="))[1]? |>.map fun rest => (rest.splitOn ",").headD ""

/-- Whether `r`, sent as `verb`, is signed with `creds` for `scope`, in its header or in its
query, as S3 would check it from the request it read; and the path and query it names. S3 wants
the payload's hash in `x-amz-content-sha256`; another service hashes the body it received. -/
@[no_expose] def verified (creds : SigV4.Credentials) (scope : SigV4.Scope) (verb : String) (r : Request) :
    Option (List String × List (String × String)) := do
  let (path, query) := (r.path, r.query)
  let s3 := scope.service == "s3"
  let signedPairs (names : List String) := names.flatMap fun name =>
    (r.headers.filter (·.1 == name)).map fun (_, v) => (name, v)
  match r.headers.lookup "authorization" with
  | some auth =>
    let names := ((authField auth "SignedHeaders").getD "").splitOn ";"
    let t ← time? (← r.headers.lookup "x-amz-date")
    let payload ← if s3 then r.headers.lookup "x-amz-content-sha256"
      else some (SigV4.payloadHash r.body)
    unless payload == SigV4.unsignedPayload || payload == SigV4.payloadHash r.body do none
    unless names.contains "host" && (!s3 || names.contains "x-amz-content-sha256") do none
    unless (creds.sessionToken.map (·.reveal)) == r.headers.lookup "x-amz-security-token" do none
    unless creds.sessionToken.isNone || names.contains "x-amz-security-token" do none
    let expected := SigV4.authorization creds t scope verb path query (signedPairs names) payload
    if expected == auth then some (path, query) else none
  | none =>
    let signature ← query.lookup "X-Amz-Signature"
    let rest := query.filter (·.1 != "X-Amz-Signature")
    let t ← time? (← query.lookup "X-Amz-Date")
    let expires ← (← query.lookup "X-Amz-Expires").toNat?
    unless 0 < expires && expires ≤ 604800 do none
    let names := (← query.lookup "X-Amz-SignedHeaders").splitOn ";"
    let canonical := SigV4.canonicalRequest verb path rest (signedPairs names) SigV4.unsignedPayload
    if SigV4.signature creds.secretAccessKey t scope canonical == signature then
      some (path, rest.filter fun (k, _) => !k.startsWith "X-Amz-")
    else none

/-- A key as S3 escapes it with `encoding-type=url`: a space as `+`. -/
private def escapeKey (k : String) : String :=
  String.join (k.toList.map fun c => if c == ' ' then "+" else SigV4.encode c.toString)

/-- An object's ETag, as S3 makes one put whole: the MD5 of its body. -/
def etag (body : ByteArray) : String := "\"" ++ Bytes.hex (Md5.hash body) ++ "\""

/-- What the fake keeps: of each key, the body, the content type, the ETag, and the SHA-256 of an
object made of parts sent with theirs. -/
abbrev Objects := List (String × ByteArray × String × String × Option String)

private def listXml (objects : Objects) (query : List (String × String)) : ByteArray :=
  let keyPrefix := (query.lookup "prefix").getD ""
  let after := (query.lookup "continuation-token").getD ""
  let max := ((query.lookup "max-keys").bind (·.toNat?)).getD 1000
  let matching := (objects.map (·.1)).filter fun k => k.startsWith keyPrefix && after < k
  let sorted := matching.mergeSort (· ≤ ·)
  let rolled (k : String) : Option String := (query.lookup "delimiter").bind fun d =>
    let rest := (k.drop keyPrefix.length).toString
    match rest.splitOn d with
    | first :: _ :: _ => some (keyPrefix ++ first ++ d)
    | _ => none
  let page := sorted.take max
  let truncated := sorted.length > max
  let contents := page.filterMap fun k =>
    if (rolled k).isSome then none
    else (objects.lookup k).map fun (body, _, e, _) =>
      s!"<Contents><Key>{escapeKey k}</Key><Size>{body.size}</Size><ETag>{Xml.escape e}</ETag></Contents>"
  let prefixes := (page.filterMap rolled).eraseDups.map fun p =>
    s!"<CommonPrefixes><Prefix>{escapeKey p}</Prefix></CommonPrefixes>"
  ("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<ListBucketResult><IsTruncated>"
    ++ toString (decide truncated) ++ "</IsTruncated>" ++ String.join contents ++ String.join prefixes
    ++ (if truncated then
          s!"<NextContinuationToken>{Xml.escape (page.getLast?.getD "")}</NextContinuationToken>"
        else "") ++ "</ListBucketResult>").toUTF8

/-- The bytes `[first, stop)` of an object of `size` bytes that the `Range` header `header` asks
for, or none when S3 answers it `416` with `InvalidRange` and the object's size: a header it does
not read, or a range with no byte of the object in it, as every range of an empty object is. -/
def range? (header : String) (size : Nat) : Option (Nat × Nat) :=
  let span? : Option (Nat × Nat) :=
    match (header.drop 6).toString.splitOn "-", header.startsWith "bytes=" with
    | ["", n], true => n.toNat?.map fun n => (size - n, size)
    | [a, ""], true => a.toNat?.map fun a => (a, size)
    | [a, b], true => do return (← a.toNat?, min size ((← b.toNat?) + 1))
    | _, _ => none
  span?.filter fun (first, stop) => first < stop

/-- What the fake answers, and the objects after, for the bucket `bucket` of `region`. -/
@[no_expose] def serve (creds : SigV4.Credentials) (bucket region : String) (objects : Objects) (verb : String)
    (r : Request) : Response × Objects :=
  match verified creds ⟨region, "s3"⟩ verb r with
  | none => (failure 403 "SignatureDoesNotMatch", objects)
  | some (path, query) =>
    match path with
    | [b] =>
      if b == bucket && verb == "GET" && query.lookup "list-type" == some "2" then
        (answer 200 [("Content-Type", "application/xml")] (listXml objects query), objects)
      else if b == bucket then (failure 400 "InvalidRequest", objects)
      else (failure 404 "NoSuchBucket", objects)
    | b :: segments =>
      if b != bucket then (failure 404 "NoSuchBucket", objects) else
      let k := "/".intercalate segments
      match verb, objects.lookup k with
      | "PUT", some _ =>
        if r.headers.lookup "if-none-match" == some "*" then (failure 412 "PreconditionFailed", objects)
        else
          let type := (r.headers.lookup "content-type").getD "binary/octet-stream"
          (answer 200 [("ETag", etag r.body)] .empty,
            (k, r.body, type, etag r.body, none) :: objects.filter (·.1 != k))
      | "PUT", none =>
        let type := (r.headers.lookup "content-type").getD "binary/octet-stream"
        (answer 200 [("ETag", etag r.body)] .empty,
          (k, r.body, type, etag r.body, none) :: objects.filter (·.1 != k))
      | "DELETE", _ => (answer 204 [] .empty, objects.filter (·.1 != k))
      | "GET", some (body, type, e, _) =>
        match (r.headers.lookup "range").map (range? · body.size) with
        | some (some (first, stop)) =>
          let contentRange := s!"bytes {first}-{stop - 1}/{body.size}"
          (answer 206 [("Content-Type", type), ("Content-Range", contentRange)] (body.extract first stop), objects)
        | some none =>
          (answer 416 [("Content-Type", "application/xml")]
            (s!"<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<Error><Code>InvalidRange</Code>"
              ++ s!"<ActualObjectSize>{body.size}</ActualObjectSize></Error>").toUTF8, objects)
        | none => (answer 200 [("Content-Type", type), ("ETag", e)] body, objects)
      | "HEAD", some (body, type, e, sum) =>
        let asked := r.headers.lookup "x-amz-checksum-mode" == some "ENABLED"
        (answer 200 ([("Content-Type", type), ("ETag", e)]
          ++ (if asked then (sum.map (("x-amz-checksum-sha256", ·))).toList else [])) body, objects)
      | _, none => (failure 404 "NoSuchKey", objects)
      | _, _ => (failure 405 "MethodNotAllowed", objects)
    | [] => (failure 404 "NoSuchBucket", objects)

/-! ## Forms posted under a policy -/

structure FormPart where
  name : String
  filename : Option String
  value : ByteArray

private def formParts (contentType : String) (body : ByteArray) : Option (List FormPart) := do
  let boundary ← Request.boundary?
    { method := .post, path := [], headers := [("content-type", contentType)] }
  let parts ← (Multipart.parse {} boundary body).toOption
  parts.mapM fun p => return { name := ← p.name?, filename := p.filename?, value := p.body }

/-- A body as a browser's `FormData` sends it: the fields, then the file. -/
def formBody (boundary : String) (fields : List (String × String)) (filename : String)
    (file : ByteArray) : ByteArray :=
  Multipart.write boundary ((fields.map fun (n, v) => Multipart.Part.field n v)
    ++ [Multipart.Part.file "file" filename "application/octet-stream" file])

/-- What S3 answers an upload it took, as the form asks: a `303` to `success_action_redirect`
with the bucket, the key and the ETag added to its query; else the status
`success_action_status` names, `201` with a document that names the object, `200`, or `204`,
which it answers to any other value or none. -/
def uploaded (fields : List (String × String)) (bucket key etag : String) : Response :=
  let located := [("ETag", etag), ("Location", s!"/{bucket}/{key}")]
  match Post.lookup fields "success_action_redirect" with
  | some url =>
    let query := Url.encodeQuery [("bucket", bucket), ("key", key), ("etag", etag)]
    answer 303 [("Location", url ++ (if url.contains '?' then "&" else "?") ++ query)] .empty
  | none =>
    match Post.lookup fields "success_action_status" with
    | some "200" => answer 200 located .empty
    | some "201" =>
      answer 201 (("Content-Type", "application/xml") :: located)
        ("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<PostResponse><Location>/" ++ bucket ++ "/"
          ++ Xml.escape key ++ "</Location><Bucket>" ++ bucket ++ "</Bucket><Key>"
          ++ Xml.escape key ++ "</Key><ETag>" ++ Xml.escape etag ++ "</ETag></PostResponse>").toUTF8
    | _ => answer 204 located .empty

/-- What the fake answers a form posted to `bucket` at `now_s`, and the objects after. -/
private def servePost (creds : SigV4.Credentials) (bucket : String) (now_s : Int) (objects : Objects)
    (r : Request) : Response × Objects :=
  let refuse (status : Nat) (code : String) := (failure status code, objects)
  match (r.headers.lookup "content-type").bind (formParts · r.body) with
  | none => refuse 400 "MalformedPOSTRequest"
  | some parts =>
    let fields := (parts.filter fun p => p.filename.isNone && p.name != "file").map fun p =>
      (p.name, (String.fromUTF8? p.value).getD "")
    let get := Post.lookup fields
    match parts.find? (·.name == "file"), get "policy", get "x-amz-signature",
        get "x-amz-credential", (get "x-amz-date").bind time? with
    | some file, some policy, some signature, some credential, some t =>
      match credential.splitOn "/" with
      | [id, _, region, service, "aws4_request"] =>
        if id != creds.accessKeyId
            || Post.signature creds.secretAccessKey t ⟨region, service⟩ policy != signature then
          refuse 403 "SignatureDoesNotMatch"
        else if (creds.sessionToken.map (·.reveal)) != get "x-amz-security-token" then
          refuse 403 "InvalidToken"
        else match Post.decode? policy with
          | none => refuse 400 "InvalidPolicyDocument"
          | some d =>
            let filename := file.filename.getD ""
            let fields := fields.map fun (n, v) =>
              if n.toLower == "key" then (n, v.replace "${filename}" filename) else (n, v)
            match Post.check d bucket fields file.value.size now_s, Post.lookup fields "key" with
            | .ok (), some k =>
              let type := (Post.lookup fields "content-type").getD "binary/octet-stream"
              (uploaded fields bucket k (etag file.value),
                (k, file.value, type, etag file.value, none) :: objects.filter (·.1 != k))
            | .error (.unmet (.length _ max)), _ =>
              if file.value.size > max then refuse 400 "EntityTooLarge" else refuse 400 "EntityTooSmall"
            | .error .unreadable, _ => refuse 400 "InvalidPolicyDocument"
            | _, _ => refuse 403 "AccessDenied"
      | _ => refuse 403 "AuthorizationQueryParametersError"
    | _, _, _, _, _ => refuse 403 "AccessDenied"

/-! ## Multipart uploads -/

structure Upload where
  id : String
  key : String
  contentType : String
  /-- Begun with `x-amz-checksum-algorithm: SHA256`. -/
  checksummed : Bool
  /-- By number: the body, its ETag, and the SHA-256 sent with it. -/
  parts : List (Nat × ByteArray × String × Option String)

/-- What the fake keeps: its objects, the uploads in progress, and those completed. -/
structure State where
  objects : Objects := []
  uploads : List Upload := []
  /-- Uploads completed: the id, the key, the listing and the object's ETag. -/
  completed : List (String × String × List (Nat × String) × String) := []
  next : Nat := 0
  /-- The signed requests still to answer `503 SlowDown`. -/
  refusing : Nat := 0

private def unquote (s : String) : String := s.replace "\"" ""

/-- A multipart object's ETag, as S3 makes it: the MD5 of the parts' MD5s, and their number. -/
private def multipartEtag (parts : List ByteArray) : String :=
  "\"" ++ Bytes.hex (Md5.hash (parts.foldl (fun acc p => acc ++ Md5.hash p) .empty)) ++ "-"
    ++ toString parts.length ++ "\""

private def xmlAnswer (body : String) : Response :=
  answer 200 [("Content-Type", "application/xml")]
    ("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n" ++ body).toUTF8

private def listPartsXml (bucket : String) (u : Upload) (after : Nat) : String :=
  let parts := (u.parts.filter (·.1 > after)).mergeSort (fun a b => a.1 ≤ b.1)
  s!"<ListPartsResult><Bucket>{bucket}</Bucket><Key>" ++ Xml.escape u.key ++ "</Key><UploadId>" ++ u.id
    ++ "</UploadId><IsTruncated>false</IsTruncated>"
    ++ String.join (parts.map fun (n, body, e, _) => s!"<Part><PartNumber>{n}</PartNumber><ETag>{Xml.escape e}</ETag><Size>{body.size}</Size></Part>")
    ++ "</ListPartsResult>"

private def completedXml (bucket k e : String) : String :=
  s!"<CompleteMultipartUploadResult><Location>/{bucket}/" ++ Xml.escape k ++ s!"</Location><Bucket>{bucket}</Bucket><Key>"
    ++ Xml.escape k ++ "</Key><ETag>" ++ Xml.escape e ++ "</ETag></CompleteMultipartUploadResult>"

private def manifest? (body : ByteArray) : Option (List ((Nat × String) × Option String)) := do
  let root ← (String.fromUTF8? body).bind Xml.parse
  unless root.name == "CompleteMultipartUpload" do none
  (root.all "Part").mapM fun p => do
    return ((← decimal? (← p.text? "PartNumber"), ← p.text? "ETag"), p.text? "ChecksumSHA256")

/-- A Complete of `u` with `listing` and the SHA-256 it gives each part: S3 refuses parts out of
order, an ETag not the part's, a part but the last under 5 MiB, and of an upload begun with
checksums a part listed without its SHA-256 or with another. -/
@[no_expose] def complete (bucket : String) (st : State) (u : Upload) (listing : List (Nat × String))
    (sums : List (Option String)) : Response × State :=
  let refuse (status : Nat) (code : String) := (failure status code, st)
  if listing.isEmpty then refuse 400 "MalformedXML"
  else if !decide ((listing.map (·.1)).Pairwise (· < ·)) then refuse 400 "InvalidPartOrder"
  else match listing.mapM fun ((n, e) : Nat × String) =>
      (u.parts.lookup n).filter fun ((_, held, _) : ByteArray × String × Option String) =>
        unquote held == unquote e with
    | none => refuse 400 "InvalidPart"
    | some held =>
      if (held.dropLast.any fun (body, _, _) => body.size < Multipart.minPart_bytes) then
        refuse 400 "EntityTooSmall"
      else if u.checksummed && sums.any (·.isNone) then refuse 400 "InvalidRequest"
      else if u.checksummed && sums != held.map (·.2.2) then refuse 400 "InvalidPart"
      else
        let bodies := held.map (·.1)
        let e := multipartEtag bodies
        let listing := listing.map fun (n, e) => (n, unquote e)
        let sum := (Multipart.composite (held.filterMap (·.2.2))).map (· ++ s!"-{held.length}")
        (xmlAnswer (completedXml bucket u.key e),
          { st with objects := (u.key, bodies.foldl (· ++ ·) .empty, u.contentType, e, sum)
                      :: st.objects.filter (·.1 != u.key)
                    uploads := st.uploads.filter (·.id != u.id)
                    completed := (u.id, u.key, listing, e) :: st.completed })

/-- A request of a multipart upload of `k`, if it is one. -/
private def serveMultipart (bucket : String) (st : State) (verb : String) (r : Request) (k : String)
    (query : List (String × String)) : Option (Response × State) :=
  let upload := (query.lookup "uploadId").bind fun id => st.uploads.find? (·.id == id)
  let gone := (failure 404 "NoSuchUpload", st)
  match verb, query.lookup "uploads", query.lookup "uploadId" with
  | "POST", some _, _ =>
    let id := s!"upload-{st.next}"
    let type := (r.headers.lookup "content-type").getD "binary/octet-stream"
    some (xmlAnswer s!"<InitiateMultipartUploadResult><Bucket>{bucket}</Bucket><Key>{Xml.escape k}</Key><UploadId>{id}</UploadId></InitiateMultipartUploadResult>",
      { st with next := st.next + 1
                uploads := ⟨id, k, type, r.headers.lookup "x-amz-checksum-algorithm" == some "SHA256", []⟩
                  :: st.uploads })
  | "PUT", _, some _ => some <| match upload, (query.lookup "partNumber").bind String.toNat? with
    | some u, some n =>
      let sum := r.headers.lookup "x-amz-checksum-sha256"
      if n < 1 || n > 10000 then (failure 400 "InvalidArgument", st)
      else if sum.isSome != u.checksummed then (failure 400 "InvalidRequest", st)
      else if sum.any (· != Base64.encode .std (Sha256.hash r.body)) then (failure 400 "BadDigest", st)
      else
        let u := { u with parts := (n, r.body, etag r.body, sum) :: u.parts.filter (·.1 != n) }
        (answer 200 [("ETag", etag r.body)] .empty,
          { st with uploads := u :: st.uploads.filter (·.id != u.id) })
    | _, _ => gone
  | "GET", _, some _ => some <| match upload with
    | some u =>
      (xmlAnswer (listPartsXml bucket u
        (((query.lookup "part-number-marker").bind String.toNat?).getD 0)), st)
    | none => gone
  | "POST", _, some id => some <| match upload, manifest? r.body with
    | some u, some parts => complete bucket st u (parts.map (·.1)) (parts.map (·.2))
    | none, some parts =>
      match st.completed.find? (·.1 == id) with
      | some (_, k', done, e) =>
        if done == parts.map (fun ((n, e), _) => (n, unquote e)) then
          (xmlAnswer (completedXml bucket k' e), st)
        else gone
      | none => gone
    | _, none => (failure 400 "MalformedXML", st)
  | "DELETE", _, some id => some <| match upload with
    | some _ => (answer 204 [] .empty, { st with uploads := st.uploads.filter (·.id != id) })
    | none => gone
  | _, _, _ => none

/-- What the fake answers at `now_s`, and its state after: a form, a multipart upload's
request, or one `serve` answers. -/
@[no_expose] def serveAll (creds : SigV4.Credentials) (bucket region : String) (now_s : Int) (st : State)
    (i : Request.Incoming) : Response × State :=
  let r := i.request
  if 0 < st.refusing && (r.headers.lookup "authorization").isSome then
    (failure 503 "SlowDown", { st with refusing := st.refusing - 1 })
  else
  let byForm := verb i == "POST" && (r.headers.lookup "authorization").isNone
    && ((r.headers.lookup "content-type").getD "").startsWith "multipart/form-data"
  if byForm then
    match r.path with
    | [b] =>
      if b == bucket then
        let (reply, objects) := servePost creds bucket now_s st.objects r
        (reply, { st with objects })
      else (failure 404 "NoSuchBucket", st)
    | _ => (failure 404 "NoSuchBucket", st)
  else
    let plain : Unit → Response × State := fun () =>
      let (reply, objects) := serve creds bucket region st.objects (verb i) r
      (reply, { st with objects })
    match verified creds ⟨region, "s3"⟩ (verb i) r with
    | some (b :: segments, query) =>
      if b == bucket then
        (serveMultipart bucket st (verb i) r ("/".intercalate segments) query).getD (plain ())
      else plain ()
    | _ => plain ()

/-- A fake S3 that is running. -/
structure Fake where
  server : TCP.Socket.Server
  /-- Its bucket, at its port, named by path. -/
  bucket : Bucket
  state : IO.Ref State

/-- The most bytes of a body the fake reads: parts of a multipart upload are 5 MiB at least. -/
private def body_max : Nat := 64 * 1024 * 1024

/-- A fake S3 on a local port that checks signatures made with `creds`, on `Testing.serve`. -/
@[no_expose] def Fake.start (creds : SigV4.Credentials) (bucket : String := "test")
    (region : String := "us-east-1") : Async Fake := do
  let state ← IO.mkRef ({} : State)
  let (server, tcpPort) ← Lanes.Testing.serve (limits := { body_max }) fun i => do
    let now_s := (← S3.now).toUnix
    return some (← state.modifyGet fun st => serveAll creds bucket region now_s st i)
  return { server, state, bucket := {
    name := bucket, region,
    endpoint := { host := "127.0.0.1", port := tcpPort, scheme := .http, addressing := .path } } }

/-- A fake S3 over HTTPS on a local port using `cert` and `key`, on `Testing.serveTls`. -/
@[no_expose] def Fake.startTls (creds : SigV4.Credentials) (cert key : System.FilePath)
    (bucket : String := "test") (region : String := "us-east-1") : Async Fake := do
  let state ← IO.mkRef ({} : State)
  let (server, tcpPort) ← Lanes.Testing.serveTls cert key (limits := { body_max }) fun i => do
    let now_s := (← S3.now).toUnix
    return some (← state.modifyGet fun st => serveAll creds bucket region now_s st i)
  return { server, state, bucket := {
    name := bucket, region,
    endpoint := { host := "127.0.0.1", port := tcpPort, scheme := .https, addressing := .path } } }

/-- The body and the content type the fake holds under `key`. -/
def Fake.object? (f : Fake) (key : String) : IO (Option (ByteArray × String)) :=
  return ((← f.state.get).objects.lookup key).map fun (body, type, _, _) => (body, type)

def Fake.holds (f : Fake) (key : String) : IO Bool :=
  return (← f.object? key).isSome

def Fake.keys (f : Fake) : IO (List String) :=
  return (← f.state.get).objects.map (·.1)

/-- The next `n` signed requests are answered `503 SlowDown`. -/
def Fake.refuse (f : Fake) (n : Nat) : IO Unit :=
  f.state.modify fun st => { st with refusing := n }

/-- How many signed requests are still to be refused. -/
def Fake.refusing (f : Fake) : IO Nat :=
  return (← f.state.get).refusing

def Fake.stop (f : Fake) : Async Unit := f.server.close

/-- A link fetched as a browser would: no credentials, the link's own target. -/
@[no_expose] def follow (url : String) (method : Method) (body : ByteArray := .empty)
    (headers : List (String × String) := []) (config : Client.Config := { timeout_ms := 5000 }) :
    Async (Option Response) := do
  let parts := url.splitOn "/"
  let origin := "/".intercalate (parts.take 3)
  let target := "/" ++ "/".intercalate (parts.drop 3)
  let some (path, query) := splitTarget target | return none
  let some c := Client.Call.at origin { method, path, query, headers, body } | return none
  if c.request.target != target then return none
  try (·.toOption) <$> Client.exchange c config catch _ => return none

/-- The code of the error S3 answered, or `""`. -/
def code (r : Option Response) : String := (r.map (errorCode ·.body)).getD ""

/-- Posts `fields` and then `file` to `url`, as a browser's `fetch` of a `FormData` does. -/
def postForm (url : String) (fields : List (String × String)) (file : ByteArray)
    (filename : String := "clip.mp4") (config : Client.Config := { timeout_ms := 5000 }) :
    Async (Option Response) := do
  let parts := url.splitOn "/"
  let origin := "/".intercalate (parts.take 3)
  let path := (parts.drop 3).filter (!·.isEmpty)
  let boundary := "----LanesFormBoundary7MA4YWxkTrZu0gW"
  let body := formBody boundary fields filename file
  let headers := [("content-type", s!"multipart/form-data; boundary={boundary}")]
  let some c := Client.Call.at origin { method := .post, path, headers, body } | return none
  try (·.toOption) <$> Client.exchange c config catch _ => return none

end Lanes.Testing.S3
