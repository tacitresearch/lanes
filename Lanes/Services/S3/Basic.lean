/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lanes.Web.Http.SigV4
public import Lanes.Lib.Environment
public import Lanes.Lib.Encoding.Base64
public import Lanes.Services.S3.Xml
public import Lanes.Web.Http.Client
public import Lanes.Lib.Encoding.Utf8

/-!
The S3 API as pure functions: an operation on a bucket as a signed call for the HTTP client,
what its response means, and links a browser follows to get or put an object itself. AWS's S3
speaks it, and so do the stores that copy it (MinIO, Ceph, R2, LocalStack); `Endpoint` says where
one is and how it names buckets.

A body is whole and in memory, in `Op.put` and in `Answer.object`, and its hash is signed or
`UNSIGNED-PAYLOAD` (`Payload`). That is the one place a streamed body will change: the request
written and the answer read, while the signing, which never needs the body unsigned, stays.
-/

@[expose] public section

namespace Lanes.S3

open Http SigV4

inductive Addressing where
  /-- `bucket.host/key`, which AWS prefers. A bucket whose name has a dot does not match AWS's
  certificate over HTTPS, and needs `path`. -/
  | virtualHosted
  /-- `host/bucket/key`, which MinIO and LocalStack answer without set-up. -/
  | path
  deriving DecidableEq, Repr

structure Endpoint where
  host : String
  port : UInt16 := 443
  scheme : Client.Scheme := .https
  addressing : Addressing := .virtualHosted
  deriving DecidableEq, Repr

/-- AWS's endpoint of a region. -/
def Endpoint.aws (region : String) : Endpoint := { host := "s3." ++ region ++ ".amazonaws.com" }

structure Bucket where
  name : String
  region : String
  endpoint : Endpoint
  deriving DecidableEq, Repr

/-- One bucket and the explicit signing keys used to access it. -/
structure BucketConfig where
  bucket : Bucket
  creds : SigV4.Credentials

open Environment in
/-- Read the five variables of a fixed S3 endpoint. The signing region and endpoint
are independent. This reader never consults the ambient credential chain. -/
def bucketReader (bucketDoc : String := "S3 bucket name.") : Reader BucketConfig := do
  return {
    bucket := {
      name := (← need "S3_BUCKET" (doc := bucketDoc))
      region := (← get "S3_REGION" "us-east-1" (doc := "S3 region for SigV4 signing."))
      endpoint := { host := (← get "S3_HOST" "s3.us-east-1.amazonaws.com" (doc := "S3 endpoint host.")) } }
    creds := {
      accessKeyId := (← need "AWS_ACCESS_KEY_ID" (doc := "S3 access key ID."))
      secretAccessKey := (← secret "AWS_SECRET_ACCESS_KEY" (doc := "S3 secret access key.")) } }

/-- A key S3 accepts: one to 1024 bytes of UTF-8. A `/` in it is kept as it is. -/
abbrev Key := {k : String // 0 < k.utf8ByteSize ∧ k.utf8ByteSize ≤ 1024}

def Key.of? (s : String) : Option Key :=
  if h : 0 < s.utf8ByteSize ∧ s.utf8ByteSize ≤ 1024 then some ⟨s, h⟩ else none

/-- The key `pre` followed by the decimal digits of `n`, for a prefix short enough that every
number's fits (a `UInt64` has at most 20 digits): one key for each number, with no `Option` to
match, as an application naming its objects by ids needs. -/
def Key.numbered (pre : String) (n : UInt64)
    (h : 0 < pre.utf8ByteSize ∧ pre.utf8ByteSize + 80 ≤ 1024 := by decide) : Key :=
  ⟨pre ++ n.toNat.repr, by
    have hlen : n.toNat.repr.length ≤ 20 :=
      (Nat.length_repr_le_iff (by decide)).mpr (Nat.lt_trans (UInt64.toNat_lt _) (by decide))
    have hsize := utf8ByteSize_ofList_le n.toNat.repr.toList
    rw [String.ofList_toList, String.length_toList] at hsize
    simp only [String.utf8ByteSize_append]
    omega⟩

@[simp] theorem Key.val_numbered (pre : String) (n : UInt64) (h) :
    (Key.numbered pre n h).val = pre ++ n.toNat.repr := rfl

/-- Bytes of an object, counted from zero. -/
inductive Range where
  | span (first last : Nat) (ordered : first ≤ last)
  | starting (first : Nat)
  /-- The last `bytes` bytes. -/
  | final (bytes : Nat)
  deriving DecidableEq, Repr, Hashable

def Range.header : Range → String
  | .span first last _ => "bytes=" ++ toString first ++ "-" ++ toString last
  | .starting first => "bytes=" ++ toString first ++ "-"
  | .final bytes => "bytes=-" ++ toString bytes

/-- A parsed `Content-Range: bytes <first>-<last>/<total|*>` header value (RFC 9110 §14.4). -/
structure ContentRange where
  first : Nat
  last : Nat
  total : Option Nat
  ordered : first ≤ last
  within : ∀ t, total = some t → last < t
  deriving DecidableEq, Repr

/-- Number of bytes covered by `cr`: `last - first + 1`. -/
def ContentRange.length (cr : ContentRange) : Nat :=
  cr.last - cr.first + 1

/-- Parses `Content-Range: bytes <first>-<last>/<total>` or `bytes <first>-<last>/*`
(RFC 9110 §14.4), requiring `first ≤ last` and (when `<total>` is numeric) `last < total`. -/
def ContentRange.parse? (raw : String) : Option ContentRange := do
  let trimmed := raw.trimAscii.toString
  guard (trimmed.startsWith "bytes ")
  let rest := (trimmed.drop 6).toString
  match rest.splitOn "/" with
  | [spanPart, totalPart] =>
    match spanPart.splitOn "-" with
    | [firstPart, lastPart] =>
      let first ← decimal? firstPart
      let last ← decimal? lastPart
      let total ←
        if totalPart == "*" then some none
        else (decimal? totalPart).map some
      if hOrd : first ≤ last then
        match total with
        | none => some ⟨first, last, none, hOrd, by intro t ht; cases ht⟩
        | some t =>
          if hLt : last < t then
            some ⟨first, last, some t, hOrd, by intro t' ht'; cases ht'; exact hLt⟩
          else none
      else none
    | _ => none
  | _ => none

/-- Whether a `206` response's `ContentRange` matches the requested `Range`.
Open-ended ranges (`.starting` and `.final`) require a known numeric total length so the client
can verify that the response reaches the end of the object and covers the exact suffix. -/
def Range.matchesContentRange (r : Range) (cr : ContentRange) : Bool :=
  match r with
  | .span reqFirst reqLast _ =>
    cr.first == reqFirst &&
      match cr.total with
      | some t => cr.last == min reqLast (t - 1)
      | none => cr.last == reqLast
  | .starting reqFirst =>
    match cr.total with
    | some t => cr.first == reqFirst && cr.last + 1 == t
    | none => false
  | .final reqBytes =>
    match cr.total with
    | some t => cr.last + 1 == t && cr.first == t - min reqBytes t
    | none => false

/-- Validates the response status and headers for a full (`range = none`) or ranged
(`range = some reqRange`) download. Returns `some expectedBytes` when the response head is valid
(`none` for a `200` full download, `some cr.length` for a `206` ranged download whose single
`Content-Range` matches `reqRange` and agrees with `Content-Length` if present), or `none` when
the head must be rejected. -/
def validateDownloadHead (range : Option Range) (status : Nat)
    (headers : List (String × String)) : Option (Option Nat) :=
  match range with
  | none => if status == 200 then some none else none
  | some reqRange =>
    if status != 206 then none
    else
      let contentRanges := headers.filterMap fun (k, v) =>
        if k == "content-range" then some v else none
      match contentRanges with
      | [rawCr] =>
        match ContentRange.parse? rawCr with
        | some cr =>
          let clOk := match headers.lookup "content-length" with
            | none => true
            | some cl => decimal? cl == some cr.length
          if reqRange.matchesContentRange cr && clOk then some (some cr.length)
          else none
        | none => none
      | _ => none

/-- How many keys a page of a listing holds at most: S3 gives at most 1000. -/
abbrev PageSize := {n : Nat // 0 < n ∧ n ≤ 1000}

/-- A part's number in a multipart upload: S3 takes 1 to 10,000. -/
abbrev PartNumber := {n : Nat // 1 ≤ n ∧ n ≤ 10000}

def PartNumber.of? (n : Nat) : Option PartNumber := if h : 1 ≤ n ∧ n ≤ 10000 then some ⟨n, h⟩ else none

/-- What completes a multipart upload: each part by its number, with the ETag its upload was
answered, at least one, in ascending order of number, as S3 requires. -/
abbrev Manifest :=
  {parts : List (PartNumber × String) // parts ≠ [] ∧ (parts.map (·.1.val)).Pairwise (· < ·)}

def Manifest.of? (parts : List (PartNumber × String)) : Option Manifest :=
  if h : parts ≠ [] ∧ (parts.map (·.1.val)).Pairwise (· < ·) then some ⟨parts, h⟩ else none

/-- The body of CompleteMultipartUpload. -/
def Manifest.xml (m : Manifest) (checksums : List String := []) : String :=
  "<CompleteMultipartUpload xmlns=\"http://s3.amazonaws.com/doc/2006-03-01/\">"
    ++ String.join (m.val.zipIdx.map fun ((n, etag), i) => "<Part><PartNumber>" ++ toString n.val
      ++ "</PartNumber><ETag>" ++ Xml.escape etag ++ "</ETag>"
      ++ (match checksums[i]? with
        | some c => "<ChecksumSHA256>" ++ Xml.escape c ++ "</ChecksumSHA256>"
        | none => "")
      ++ "</Part>")
    ++ "</CompleteMultipartUpload>"

inductive Op where
  /-- With `ifAbsent`, a conditional write (`If-None-Match: *`): S3 writes only if no object is
  at `key`, and otherwise refuses with `412`, writing nothing. A put that may be handed over
  again after a restart, and must not overwrite what came after it, is made so. -/
  | put (key : Key) (body : ByteArray) (contentType : Option String := none)
    (ifAbsent : Bool := false)
  | get (key : Key) (range : Option Range := none)
  /-- With `checksum`, the store is asked for the object's checksum (`x-amz-checksum-mode`); under
  SSE-KMS that needs `kms:Decrypt`. -/
  | head (key : Key) (checksum : Bool := false)
  | delete (key : Key)
  /-- ListObjectsV2: the keys that start with `keyPrefix`, after `continuation` if given, those
  with `delimiter` after the prefix rolled up into one prefix each. -/
  | list (keyPrefix : String := "") (delimiter : Option String := none)
    (continuation : Option String := none) (pageSize : PageSize := ⟨1000, by decide⟩)
  /-- CreateMultipartUpload: the object `key` will be, with `contentType`. With `checksummed`,
  each part carries its SHA-256, and the object their composite (`x-amz-checksum-algorithm`). -/
  | createUpload (key : Key) (contentType : Option String := none) (checksummed : Bool := false)
  /-- `checksum`: the part's SHA-256, in base64. -/
  | uploadPart (key : Key) (uploadId : String) (part : PartNumber) (body : ByteArray)
    (checksum : Option String := none)
  /-- CompleteMultipartUpload: the object is the parts listed, in order; `checksums` are theirs,
  for an upload begun `checksummed`. -/
  | completeUpload (key : Key) (uploadId : String) (parts : Manifest) (checksums : List String := [])
  | abortUpload (key : Key) (uploadId : String)
  /-- ListParts: the parts S3 holds, at most 1000, after `marker`. -/
  | listParts (key : Key) (uploadId : String) (marker : Option PartNumber := none)
  deriving DecidableEq, Repr, Hashable

namespace Op

def method : Op → Method
  | .put .. | .uploadPart .. => .put
  | .delete _ | .abortUpload .. => .delete
  | .createUpload .. | .completeUpload .. => .post
  | _ => .get

private def verb (op : Op) : String := if op matches .head .. then "HEAD" else SigV4.verb op.method

private def segments : Op → List String
  | .put key .. | .get key _ | .head key .. | .delete key | .createUpload key ..
  | .uploadPart key .. | .completeUpload key .. | .abortUpload key _ | .listParts key .. =>
    SigV4.segments key.val
  | .list .. => []

/-- Keys come back escaped (`encoding-type=url`), so a key XML cannot carry still lists. -/
def query : Op → List (String × String)
  | .list keyPrefix delimiter continuation pageSize =>
    [("list-type", "2"), ("encoding-type", "url"), ("max-keys", toString pageSize.val)]
      ++ (if keyPrefix.isEmpty then [] else [("prefix", keyPrefix)])
      ++ (delimiter.map (("delimiter", ·))).toList
      ++ (continuation.map (("continuation-token", ·))).toList
  | .createUpload .. => [("uploads", "")]
  | .uploadPart _ uploadId part .. => [("partNumber", toString part.val), ("uploadId", uploadId)]
  | .completeUpload _ uploadId .. | .abortUpload _ uploadId => [("uploadId", uploadId)]
  | .listParts _ uploadId marker =>
    ("uploadId", uploadId) :: (marker.map (("part-number-marker", toString ·.val))).toList
  | _ => []

def headers : Op → List (String × String)
  | .put _ _ contentType ifAbsent =>
    (contentType.map (("content-type", ·))).toList
      ++ if ifAbsent then [("if-none-match", "*")] else []
  | .createUpload _ contentType checksummed =>
    (contentType.map (("content-type", ·))).toList
      ++ if checksummed then [("x-amz-checksum-algorithm", "SHA256")] else []
  | .uploadPart _ _ _ _ checksum => (checksum.map (("x-amz-checksum-sha256", ·))).toList
  | .get _ (some range) => [("range", range.header)]
  | .head _ true => [("x-amz-checksum-mode", "ENABLED")]
  | .completeUpload .. => [("content-type", "application/xml")]
  | _ => []

private def body : Op → ByteArray
  | .put _ body .. | .uploadPart _ _ _ body _ => body
  | .completeUpload _ _ parts checksums => (parts.xml checksums).toUTF8
  | _ => .empty

end Op

/-- Whether a body is signed by its hash, or sent as `UNSIGNED-PAYLOAD`, which S3 accepts over
HTTPS and which a streamed body needs. -/
inductive Payload where
  | signed
  | unsigned
  deriving DecidableEq, Repr

def Bucket.host (b : Bucket) : String :=
  match b.endpoint.addressing with
  | .virtualHosted => b.name ++ "." ++ b.endpoint.host
  | .path => b.endpoint.host

def Bucket.path (b : Bucket) (segments : List String) : List String :=
  match b.endpoint.addressing with
  | .virtualHosted => segments
  | .path => b.name :: segments

def Bucket.scope (b : Bucket) : Scope := ⟨b.region, "s3"⟩

/-- The call for `op` on `b`, signed with `creds` at `t`. Reuses a part's precomputed SHA-256
digest when present so multipart uploads do not hash each part twice. -/
@[no_expose] def call (b : Bucket) (creds : Credentials) (t : Civil.DateTime) (op : Op)
    (payload : Payload := .signed) : Client.Call :=
  let hash := match payload with
    | .signed =>
      match op with
      | .uploadPart _ _ _ _ (some b64) =>
        match Base64.decode .std b64 with
        | some raw => if raw.size == 32 then Bytes.hex raw else payloadHash op.body
        | none => payloadHash op.body
      | _ => payloadHash op.body
    | .unsigned => unsignedPayload
  let request : Request :=
    { method := op.method, path := b.path op.segments, query := op.query
      headers := op.headers ++ [("x-amz-content-sha256", hash)], body := op.body }
  let unsigned : Client.Call :=
    { host := b.host, port := b.endpoint.port, scheme := b.endpoint.scheme, request
      headOnly := op matches .head .. }
  { unsigned with request := sign creds t b.scope unsigned.authority op.verb hash unsigned.request }

/-! ## Answers -/

structure Info where
  /-- Of the body sent, a range's included. -/
  size : Nat
  etag : Option String := none
  contentType : Option String := none
  lastModified : Option String := none
  /-- The SHA-256 the store holds, asked for with `x-amz-checksum-mode`: a multipart object's is
  the digest of its parts' digests, `-` and their number on AWS. -/
  checksum : Option String := none
  deriving DecidableEq, Repr, Hashable

structure Entry where
  key : String
  size : Nat
  etag : String := ""
  lastModified : String := ""
  deriving DecidableEq, Repr, Hashable

structure Page where
  entries : List Entry
  /-- With a delimiter: the prefixes the keys under them were rolled up into. -/
  prefixes : List String := []
  /-- What `Op.list` takes to go on, when the listing goes on. -/
  next : Option String := none
  deriving DecidableEq, Repr, Hashable

structure Part where
  number : Nat
  etag : String
  size : Nat
  deriving DecidableEq, Repr, Hashable

/-- A page of ListParts. -/
structure Parts where
  parts : List Part
  /-- The marker of the next page, when there is one. -/
  next : Option Nat := none
  deriving DecidableEq, Repr, Hashable

inductive Answer where
  | stored (etag : Option String)
  | object (info : Info) (body : ByteArray)
  | found (info : Info)
  | deleted
  | listed (page : Page)
  /-- A multipart upload begun, with its id. -/
  | started (uploadId : String)
  /-- A multipart upload completed: the object is there, with its ETag. -/
  | completed (etag : Option String)
  | parts (page : Parts)
  /-- No such key: `404` to a head, or to a get with `NoSuchKey` or no code. -/
  | missing
  /-- An error the store gave, with its code (`NoSuchBucket`, `SignatureDoesNotMatch`), or `""`
  when it gave none. -/
  | refused (status : Nat) (code : String)
  /-- A success whose body this reader does not understand. -/
  | unreadable
  deriving DecidableEq, Repr, Hashable

private def unescapeKey (s : String) : Option String := percentDecode s (plusIsSpace := true)

private def entry? (n : Xml.Node) : Option Entry := do
  let key ← unescapeKey (← n.text? "Key")
  let size ← decimal? (← n.text? "Size")
  return { key, size, etag := (n.text? "ETag").getD "", lastModified := (n.text? "LastModified").getD "" }

/-- A page of ListObjectsV2, with its keys escaped as `Op.list` asks. -/
@[no_expose] def page? (body : ByteArray) : Option Page := do
  let root ← Xml.parse (← String.fromUTF8? body)
  unless root.name == "ListBucketResult" do none
  let entries ← (root.all "Contents").mapM entry?
  let prefixes ← (root.all "CommonPrefixes").mapM fun n => do unescapeKey (← n.text? "Prefix")
  let truncated := root.text? "IsTruncated" == some "true"
  return { entries, prefixes, next := if truncated then root.text? "NextContinuationToken" else none }

/-- The `Code` of an S3 error document, or `""`. -/
def errorCode (body : ByteArray) : String :=
  ((String.fromUTF8? body).bind Xml.parse |>.filter (·.name == "Error")).bind (·.text? "Code")
    |>.getD ""

private def root? (body : ByteArray) : Option Xml.Node := (String.fromUTF8? body).bind Xml.parse

private def started? (body : ByteArray) : Option String := do
  let root ← root? body
  unless root.name == "InitiateMultipartUploadResult" do none
  root.text? "UploadId"

private def part? (n : Xml.Node) : Option Part := do
  return { number := ← decimal? (← n.text? "PartNumber"), etag := ← n.text? "ETag"
           size := ← decimal? (← n.text? "Size") }

private def parts? (body : ByteArray) : Option Parts := do
  let root ← root? body
  unless root.name == "ListPartsResult" do none
  let parts ← (root.all "Part").mapM part?
  let truncated := root.text? "IsTruncated" == some "true"
  return { parts, next := if truncated then (root.text? "NextPartNumberMarker").bind decimal? else none }

/-- S3 may answer CompleteMultipartUpload `200` and an error in the body. -/
@[no_expose] def completed (body : ByteArray) : Answer :=
  match root? body with
  | some root =>
    if root.name == "CompleteMultipartUploadResult" then .completed (root.text? "ETag")
    else if root.name == "Error" then .refused 200 ((root.text? "Code").getD "")
    else .unreadable
  | none => .unreadable

def info (r : Response) (size : Nat) : Info :=
  { size, etag := r.header? "etag", contentType := r.header? "content-type",
    lastModified := r.header? "last-modified", checksum := r.header? "x-amz-checksum-sha256" }

def refusal (r : Response) : Answer := .refused r.status (errorCode r.body)

/-- Whether `r`, a `206`, is the range `range` a get asked for: one `Content-Range` that matches it
(`validateDownloadHead`), and as many bytes as that covers. -/
def rangeAnswered (range : Option Range) (r : Response) : Bool :=
  match validateDownloadHead range r.status (r.headers.map fun (k, v) => (k.toLower, v)) with
  | some (some n) => n == r.body.size
  | _ => false

/-- Whether `r`, a `416`, shows that the object holds no bytes, so every range of it is empty: every
`ActualObjectSize` in its error is `0`, and it has one `Content-Range`, of `bytes */0` (RFC 9110
§14.4), or none and S3's one code `InvalidRange` with at least one `ActualObjectSize`. Two
`Content-Range`s, or any size other than `0`, show nothing. -/
def emptyShown (r : Response) : Bool :=
  let error := ((String.fromUTF8? r.body).bind Xml.parse).filter (·.name == "Error")
  let within (name : String) := ((error.map (·.all name)).getD []).map Xml.Node.content
  let sizes := within "ActualObjectSize"
  r.status == 416 && sizes.all (decimal? · == some 0) &&
    match r.headers.filter (·.1.toLower == "content-range") with
    | [] => within "Code" == ["InvalidRange"] && !sizes.isEmpty
    | [(_, range)] => range.trimAscii.toString == "bytes */0"
    | _ => false

-- A `HEAD` answer has no body, so its `404` cannot say that the bucket is gone.
-- A `206` is an object only when it is the range asked for: else the bytes may be part of one.
-- A `416` to a range is the empty object only when it shows the object holds no bytes.
@[no_expose] def interpret (op : Op) (r : Response) : Answer :=
  let ok := r.status == 200
  match op with
  | .put .. | .uploadPart .. => if ok then .stored (r.header? "etag") else refusal r
  | .get _ range =>
    if ok || (r.status == 206 && rangeAnswered range r) then .object (info r r.body.size) r.body
    else if r.status == 206 then .unreadable
    else if range.isSome && emptyShown r then .object { size := 0 } .empty
    else if r.status == 404 && errorCode r.body ∈ ["NoSuchKey", ""] then .missing
    else refusal r
  | .head .. =>
    if ok then match (r.header? "content-length").bind decimal? with
      | some size => .found (info r size)
      | none => .unreadable
    else if r.status == 404 then .missing
    else refusal r
  | .delete _ | .abortUpload .. => if ok || r.status == 204 then .deleted else refusal r
  | .list .. =>
    if ok then match page? r.body with
      | some page => .listed page
      | none => .unreadable
    else refusal r
  | .createUpload .. =>
    if ok then match started? r.body with
      | some id => .started id
      | none => .unreadable
    else refusal r
  | .completeUpload .. => if ok then completed r.body else refusal r
  | .listParts .. =>
    if ok then match parts? r.body with
      | some page => .parts page
      | none => .unreadable
    else refusal r

/-! ## Links for a browser -/

/-- A link that gets (`Method.get`) or puts (`Method.put`) the object at `key` for `expiry`
from `t`, with no credentials of its own. A put through it must send `contentType`, when one is
given, as its `Content-Type`. -/
def presign (b : Bucket) (creds : Credentials) (t : Civil.DateTime) (method : Method) (key : Key)
    (expiry : Expiry) (contentType : Option String := none) : String :=
  let call : Client.Call :=
    { host := b.host, port := b.endpoint.port, scheme := b.endpoint.scheme
      request := { method, path := [] } }
  let path := b.path (SigV4.segments key.val)
  let headers := (contentType.map (("content-type", ·))).toList
  let query := SigV4.presign creds t b.scope call.authority (SigV4.verb method) path [] expiry headers
  let scheme := match b.endpoint.scheme with | .http => "http" | .https => "https"
  scheme ++ "://" ++ call.authority ++ ({ method, path, query } : Request).target

/-- A link that uploads part `part` of the upload `uploadId` of `key`, for `expiry` from `t`.
With `length`, the `Content-Length` is signed, so the store takes a part of exactly that many
bytes and no other; the browser sends it as the size of what it puts. -/
def presignPart (b : Bucket) (creds : Credentials) (t : Civil.DateTime) (key : Key)
    (uploadId : String) (part : PartNumber) (expiry : Expiry) (length : Option Nat := none) :
    String :=
  let call : Client.Call :=
    { host := b.host, port := b.endpoint.port, scheme := b.endpoint.scheme
      request := { method := .put, path := [] } }
  let path := b.path (SigV4.segments key.val)
  let headers := (length.map (("content-length", toString ·))).toList
  let own := [("partNumber", toString part.val), ("uploadId", uploadId)]
  let query := SigV4.presign creds t b.scope call.authority "PUT" path own expiry headers
  let scheme := match b.endpoint.scheme with | .http => "http" | .https => "https"
  scheme ++ "://" ++ call.authority ++ ({ method := .put, path, query } : Request).target

/-! ## Credentials that expire -/

/-- `expiry`, shortened so that a link or a form signed at `now_ms` ends no later than the
credentials it is signed with, which expire at `until_ms` if they do: S3 refuses it once they
have expired. `none` when less than a second of them is left. -/
def expiryWithin (expiry : Expiry) (now_ms : Nat) : Option Nat → Option Expiry
  | none => some expiry
  | some until_ms =>
    let left_s := (until_ms - now_ms) / 1000
    if h : 0 < left_s then
      some ⟨min expiry.val left_s, Nat.lt_min.mpr ⟨expiry.property.1, h⟩,
        Nat.le_trans (Nat.min_le_left _ _) expiry.property.2⟩
    else none

/-- What is signed for `e` from `now_ms` ends by `until_ms`, and is no longer than asked. -/
theorem expiryWithin_le {expiry e : Expiry} {now_ms until_ms : Nat}
    (h : expiryWithin expiry now_ms (some until_ms) = some e) :
    e.val ≤ expiry.val ∧ now_ms + e.val * 1000 ≤ until_ms := by
  simp only [expiryWithin] at h
  split at h
  · cases h
    refine ⟨Nat.min_le_left _ _, ?_⟩
    have hmin : min expiry.val ((until_ms - now_ms) / 1000) * 1000 ≤ until_ms - now_ms :=
      Nat.le_trans (Nat.mul_le_mul_right 1000 (Nat.min_le_right _ _)) (Nat.div_mul_le_self _ _)
    have hpos : 0 < (until_ms - now_ms) / 1000 := by assumption
    have : 0 < until_ms - now_ms := Nat.lt_of_lt_of_le hpos (Nat.div_le_self _ _)
    show now_ms + min expiry.val ((until_ms - now_ms) / 1000) * 1000 ≤ until_ms
    omega
  · cases h

/-- Credentials of credentials that never expire are signed for all that is asked. -/
theorem expiryWithin_none (expiry : Expiry) (now_ms : Nat) :
    expiryWithin expiry now_ms none = some expiry := rfl

end Lanes.S3
