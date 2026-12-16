/-
Copyright (c) 2026 The Lanes Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lanes
import Lanes.Testing
import Lanes.Services.S3.MultipartModel
import LanesTests.S3

/-!
Bounded and large uploads: the browser's `POST` under a policy, and multipart uploads.

- AWS's documented example of a `POST` policy (SigV4, `sigv4examplebucket`, 29 December 2015),
  whose signature is computed from its policy and read back; and botocore 1.44's
  `generate_presigned_post` and presigned `UploadPart` at a fixed time, as vectors: the
  conditions read from botocore's policy are those `Post.conditions` gives, the fields are the
  same, and the signature of botocore's policy is botocore's.
- What `Post.check` refuses, the multipart calls and the answers read.
- The test kit's fake S3 (`Lanes/Services/S3/Testing.lean`): it takes a `POST` form only with the
  policy's signature, before its expiry, with every condition met and every field named, and
  refuses as S3 does (`EntityTooLarge`, `EntityTooSmall`, `AccessDenied`); and multipart
  uploads, with S3's part sizes, part order, ETags, checksums and a Complete made twice. A server's multipart upload
  (`S3.upload`), a browser's parts through presigned links with their length signed, and the run
  checked against the multipart model.
-/

namespace LanesTests.S3Upload

open Lanes Lanes.S3 Lanes.Http Std Std.Async
open LanesTests.S3 (bytes creds key docTime config)
open Lanes.Testing (status)
open Lanes.Testing.S3 (Fake follow postForm code etag)

/-! ## AWS's documented example -/

def awsPolicy : String :=
  "eyAiZXhwaXJhdGlvbiI6ICIyMDE1LTEyLTMwVDEyOjAwOjAwLjAwMFoiLA0KICAiY29uZGl0aW9ucyI6IFsNCiAgICB7ImJ1Y2tldCI6ICJzaWd2NGV4YW1wbGVidWNrZXQifSwNCiAgICBbInN0YXJ0cy13aXRoIiwgIiRrZXkiLCAidXNlci91c2VyMS8iXSwNCiAgICB7ImFjbCI6ICJwdWJsaWMtcmVhZCJ9LA0KICAgIHsic3VjY2Vzc19hY3Rpb25fcmVkaXJlY3QiOiAiaHR0cDovL3NpZ3Y0ZXhhbXBsZWJ1Y2tldC5zMy5hbWF6b25hd3MuY29tL3N1Y2Nlc3NmdWxfdXBsb2FkLmh0bWwifSwNCiAgICBbInN0YXJ0cy13aXRoIiwgIiRDb250ZW50LVR5cGUiLCAiaW1hZ2UvIl0sDQogICAgeyJ4LWFtei1tZXRhLXV1aWQiOiAiMTQzNjUxMjM2NTEyNzQifSwNCiAgICB7IngtYW16LXNlcnZlci1zaWRlLWVuY3J5cHRpb24iOiAiQUVTMjU2In0sDQogICAgWyJzdGFydHMtd2l0aCIsICIkeC1hbXotbWV0YS10YWciLCAiIl0sDQoNCiAgICB7IngtYW16LWNyZWRlbnRpYWwiOiAiQUtJQUlPU0ZPRE5ON0VYQU1QTEUvMjAxNTEyMjkvdXMtZWFzdC0xL3MzL2F3czRfcmVxdWVzdCJ9LA0KICAgIHsieC1hbXotYWxnb3JpdGhtIjogIkFXUzQtSE1BQy1TSEEyNTYifSwNCiAgICB7IngtYW16LWRhdGUiOiAiMjAxNTEyMjlUMDAwMDAwWiIgfQ0KICBdDQp9"

def awsCredential : String := "AKIAIOSFODNN7EXAMPLE/20151229/us-east-1/s3/aws4_request"

def awsConditions : List Post.Condition :=
  [ .eq "bucket" "sigv4examplebucket", .startsWith "key" "user/user1/", .eq "acl" "public-read",
    .eq "success_action_redirect" "http://sigv4examplebucket.s3.amazonaws.com/successful_upload.html",
    .startsWith "Content-Type" "image/", .eq "x-amz-meta-uuid" "14365123651274",
    .eq "x-amz-server-side-encryption" "AES256", .startsWith "x-amz-meta-tag" "",
    .eq "x-amz-credential" awsCredential, .eq "x-amz-algorithm" "AWS4-HMAC-SHA256",
    .eq "x-amz-date" "20151229T000000Z" ]

/-- The example's form, the file's name put into its key as S3 does. -/
def awsFields : List (String × String) :=
  [ ("key", "user/user1/photo.jpg"), ("acl", "public-read"),
    ("success_action_redirect", "http://sigv4examplebucket.s3.amazonaws.com/successful_upload.html"),
    ("Content-Type", "image/jpeg"), ("x-amz-meta-uuid", "14365123651274"),
    ("x-amz-server-side-encryption", "AES256"), ("X-Amz-Credential", awsCredential),
    ("X-Amz-Algorithm", "AWS4-HMAC-SHA256"), ("X-Amz-Date", "20151229T000000Z"),
    ("x-amz-meta-tag", ""), ("Policy", awsPolicy), ("X-Amz-Signature", "") ]

/-- What `Post.check` refused, if anything. -/
def verdict : Except Post.Refusal Unit → Option Post.Refusal
  | .ok () => none
  | .error r => some r

/-- The manifest of `parts`, which the test gives in order. -/
def manifest (parts : List (PartNumber × String)) : Manifest :=
  match Manifest.of? parts with
  | some m => m
  | none => ⟨[(⟨1, by decide⟩, "")], by decide⟩

def day (y m d : Nat) (s : Nat := 0) : Civil.DateTime :=
  Civil.DateTime.ofUnix (((Civil.Date.mk? y m d).map (·.toDays)).getD 0 * 86400 + s)

def awsTests : List (String × Bool) :=
  let t := day 2015 12 29
  let d := Post.decode? awsPolicy
  let check (at_ : Civil.DateTime) (fields := awsFields) :=
    d.map fun d => verdict (Post.check d "sigv4examplebucket" fields 1000 at_.toUnix)
  [ ("post policy: AWS's example is signed as documented",
      Post.signature creds.secretAccessKey t ⟨"us-east-1", "s3"⟩ awsPolicy
        == "8afdbf4008c03f22c2cd3cdb72e4afbb1f6a588f3255ac628749a66d7f09699e"),
    ("post policy: AWS's example reads as its conditions, in order",
      d == some { expiration := "2015-12-30T12:00:00.000Z", conditions := awsConditions }),
    ("post policy: AWS's example form is admitted before its expiry, and not after",
      check t == some none && check (day 2015 12 30 43200) == some (some .expired)),
    ("post policy: a key outside the prefix, a type not an image, an unnamed field, refused",
      check t (awsFields.map fun (n, v) => if n == "key" then (n, "user/user2/a") else (n, v))
          == some (some (.unmet (.startsWith "key" "user/user1/")))
        && check t (awsFields.map fun (n, v) => if n == "Content-Type" then (n, "text/html") else (n, v))
          == some (some (.unmet (.startsWith "Content-Type" "image/")))
        && check t (awsFields ++ [("x-amz-meta-other", "1")])
          == some (some (.unnamed "x-amz-meta-other"))) ]

/-! ## botocore's `generate_presigned_post` -/

def boto : Bucket := { name := "examplebucket", region := "us-east-1", endpoint := { host := "s3.amazonaws.com" } }

def minio : Bucket :=
  { name := "examplebucket", region := "us-east-1",
    endpoint := { host := "localhost", port := 9000, scheme := .http, addressing := .path } }

def range (min max : Nat) : Post.Length :=
  if h : min ≤ max ∧ max ≤ Post.maxObject_bytes then ⟨min, max, h.1, h.2⟩
  else ⟨0, 0, by decide, by decide⟩

def expiry (s : Nat) : SigV4.Expiry := if h : 0 < s ∧ s ≤ 604800 then ⟨s, h⟩ else ⟨1, by decide⟩

structure Vector where
  bucket : Bucket
  creds : SigV4.Credentials
  policy : Post.Policy
  url : String
  fields : List (String × String)
  botoPolicy : String
  botoSignature : String

def vectors : List (String × Vector) :=
  [ ("an exact key with a type, 1 byte to 2 GiB, 15 minutes",
      { bucket := boto, creds, url := "https://examplebucket.s3.amazonaws.com/"
        policy := { key := .exact (key "videos/7"), length := range 1 2147483648
                    contentType := some "video/mp4", expiry := expiry 900 }
        fields := [("Content-Type", "video/mp4"), ("key", "videos/7"),
          ("x-amz-algorithm", "AWS4-HMAC-SHA256"),
          ("x-amz-credential", "AKIAIOSFODNN7EXAMPLE/20130524/us-east-1/s3/aws4_request"),
          ("x-amz-date", "20130524T000000Z")]
        botoPolicy := "eyJleHBpcmF0aW9uIjogIjIwMTMtMDUtMjRUMDA6MTU6MDBaIiwgImNvbmRpdGlvbnMiOiBbWyJjb250ZW50LWxlbmd0aC1yYW5nZSIsIDEsIDIxNDc0ODM2NDhdLCB7IkNvbnRlbnQtVHlwZSI6ICJ2aWRlby9tcDQifSwgeyJidWNrZXQiOiAiZXhhbXBsZWJ1Y2tldCJ9LCB7ImtleSI6ICJ2aWRlb3MvNyJ9LCB7IngtYW16LWFsZ29yaXRobSI6ICJBV1M0LUhNQUMtU0hBMjU2In0sIHsieC1hbXotY3JlZGVudGlhbCI6ICJBS0lBSU9TRk9ETk43RVhBTVBMRS8yMDEzMDUyNC91cy1lYXN0LTEvczMvYXdzNF9yZXF1ZXN0In0sIHsieC1hbXotZGF0ZSI6ICIyMDEzMDUyNFQwMDAwMDBaIn1dfQ=="
        botoSignature := "33c85669b849b4140e7cf8d8f9e8b1e82dde61594667bce309a381cd34bd2e74" }),
    ("a key under a prefix, with a session token, up to 1 MiB, an hour",
      { bucket := boto, creds := { creds with sessionToken := some ⟨"the-token"⟩ }
        url := "https://examplebucket.s3.amazonaws.com/"
        policy := { key := .startsWith "user/alice/", length := range 0 1048576, expiry := expiry 3600 }
        fields := [("key", "user/alice/${filename}"), ("x-amz-algorithm", "AWS4-HMAC-SHA256"),
          ("x-amz-credential", "AKIAIOSFODNN7EXAMPLE/20130524/us-east-1/s3/aws4_request"),
          ("x-amz-date", "20130524T000000Z"), ("x-amz-security-token", "the-token")]
        botoPolicy := "eyJleHBpcmF0aW9uIjogIjIwMTMtMDUtMjRUMDE6MDA6MDBaIiwgImNvbmRpdGlvbnMiOiBbWyJjb250ZW50LWxlbmd0aC1yYW5nZSIsIDAsIDEwNDg1NzZdLCB7ImJ1Y2tldCI6ICJleGFtcGxlYnVja2V0In0sIFsic3RhcnRzLXdpdGgiLCAiJGtleSIsICJ1c2VyL2FsaWNlLyJdLCB7IngtYW16LWFsZ29yaXRobSI6ICJBV1M0LUhNQUMtU0hBMjU2In0sIHsieC1hbXotY3JlZGVudGlhbCI6ICJBS0lBSU9TRk9ETk43RVhBTVBMRS8yMDEzMDUyNC91cy1lYXN0LTEvczMvYXdzNF9yZXF1ZXN0In0sIHsieC1hbXotZGF0ZSI6ICIyMDEzMDUyNFQwMDAwMDBaIn0sIHsieC1hbXotc2VjdXJpdHktdG9rZW4iOiAidGhlLXRva2VuIn1dfQ=="
        botoSignature := "16543f530dacedf111978251497012a25e424e8698a84daae1bd088694023afb" }),
    ("path-style at a port, a key with a space, 10 to 20 bytes, a minute",
      { bucket := minio, creds, url := "http://localhost:9000/examplebucket"
        policy := { key := .exact (key "a b/c.png"), length := range 10 20
                    contentType := some "image/png", expiry := expiry 60 }
        fields := [("Content-Type", "image/png"), ("key", "a b/c.png"),
          ("x-amz-algorithm", "AWS4-HMAC-SHA256"),
          ("x-amz-credential", "AKIAIOSFODNN7EXAMPLE/20130524/us-east-1/s3/aws4_request"),
          ("x-amz-date", "20130524T000000Z")]
        botoPolicy := "eyJleHBpcmF0aW9uIjogIjIwMTMtMDUtMjRUMDA6MDE6MDBaIiwgImNvbmRpdGlvbnMiOiBbWyJjb250ZW50LWxlbmd0aC1yYW5nZSIsIDEwLCAyMF0sIHsiQ29udGVudC1UeXBlIjogImltYWdlL3BuZyJ9LCB7ImJ1Y2tldCI6ICJleGFtcGxlYnVja2V0In0sIHsia2V5IjogImEgYi9jLnBuZyJ9LCB7IngtYW16LWFsZ29yaXRobSI6ICJBV1M0LUhNQUMtU0hBMjU2In0sIHsieC1hbXotY3JlZGVudGlhbCI6ICJBS0lBSU9TRk9ETk43RVhBTVBMRS8yMDEzMDUyNC91cy1lYXN0LTEvczMvYXdzNF9yZXF1ZXN0In0sIHsieC1hbXotZGF0ZSI6ICIyMDEzMDUyNFQwMDAwMDBaIn1dfQ=="
        botoSignature := "a3f36b45c6e7d8039ffa1c53046bca67d10ca91f75a0b95e0718393087f2b865" }) ]

def vectorTests : List (String × Bool) :=
  vectors.map fun (name, v) =>
    let f := Post.form v.bucket v.creds docTime v.policy
    (s!"post policy, botocore: {name}",
      Post.decode? v.botoPolicy == some (Post.document v.bucket v.creds docTime v.policy)
        && Post.decode? f.policy == some (Post.document v.bucket v.creds docTime v.policy)
        && Post.signature v.creds.secretAccessKey docTime v.bucket.scope v.botoPolicy == v.botoSignature
        && f.signature == Post.signature v.creds.secretAccessKey docTime v.bucket.scope f.policy
        && f.url == v.url && f.named == v.fields
        && f.fields.map (·.1) == v.fields.map (·.1) ++ ["policy", "x-amz-signature"])

/-- botocore's `generate_presigned_url('upload_part', …)` for 15 minutes, which signs only
`host`; its query is in another order, and the signature is the same. -/
def partTests : List (String × Bool) :=
  let url := presignPart boto creds docTime (key "videos/big.mp4") "VXBsb2FkIElE" ⟨3, by decide⟩
    ⟨900, by decide⟩
  let sized := presignPart boto creds docTime (key "videos/big.mp4") "VXBsb2FkIElE" ⟨3, by decide⟩
    ⟨900, by decide⟩ (some 5242880)
  [ ("presigned part, botocore: the same signature",
      url.startsWith "https://examplebucket.s3.amazonaws.com/videos/big.mp4?X-Amz-Algorithm=AWS4-HMAC-SHA256&"
        && (url.splitOn "X-Amz-Signature=1c8645fe37d0e8e7ef7d89211018dcb508a784858049993aa6feb2d703a3226f").length == 2
        && (url.splitOn "&partNumber=3&uploadId=VXBsb2FkIElE&").length == 2),
    ("presigned part: with a length, Content-Length is signed",
      (sized.splitOn "X-Amz-SignedHeaders=content-length%3Bhost").length == 2) ]

/-! ## What S3 refuses, and the multipart calls -/

def checkTests : List (String × Bool) :=
  let p : Post.Policy := { key := .exact (key "up/a"), length := range 2 10, contentType := some "image/png"
                           expiry := expiry 60 }
  let d := Post.document minio creds docTime p
  let f := Post.form minio creds docTime p
  let at_ := docTime.toUnix + 30
  let fields := f.fields
  let set (name value : String) := fields.map fun (n, v) => if n == name then (n, value) else (n, v)
  let ok (size : Nat) (fs := fields) (now := at_) := verdict (Post.check d "examplebucket" fs size now)
  [ ("post check: the form's own fields and a file in range are admitted",
      ok 2 == none && ok 10 == none),
    ("post check: a file too large or too small is refused by its range",
      ok 11 == some (.unmet (.length 2 10)) && ok 1 == some (.unmet (.length 2 10))),
    ("post check: another key, another type, another bucket, an unnamed field, refused",
      ok 5 (set "key" "up/b") == some (.unmet (.eq "key" "up/a"))
        && ok 5 (set "Content-Type" "text/html") == some (.unmet (.eq "Content-Type" "image/png"))
        && verdict (Post.check d "other" fields 5 at_) == some (.unmet (.eq "bucket" "examplebucket"))
        && ok 5 (fields ++ [("acl", "public-read")]) == some (.unnamed "acl")),
    ("post check: at its expiry and after, refused; names compared without case",
      ok 5 fields (docTime.toUnix + 60) == some .expired
        && ok 5 (fields.map fun (n, v) => (n.toUpper, v)) == none),
    ("post check: the expiration is RFC 3339 in UTC", Post.expiration docTime (expiry 900) == "2013-05-24T00:15:00Z") ]

def callTests : List (String × Bool) :=
  let k := key "big video.mp4"
  let c (op : Op) := (S3.call minio creds docTime op).request
  let m := (manifest [(⟨1, by decide⟩, "\"a\""), (⟨2, by decide⟩, "\"b\"")])
  [ ("multipart call: create is a POST of ?uploads, with the type",
      (c (.createUpload k (some "video/mp4"))).method == .post
        && (c (.createUpload k (some "video/mp4"))).target == "/examplebucket/big%20video.mp4?uploads="
        && (c (.createUpload k (some "video/mp4"))).headers.lookup "content-type" == some "video/mp4"),
    ("multipart call: a part is a PUT with its number and upload, its body signed",
      (c (.uploadPart k "u1" ⟨3, by decide⟩ (bytes "abc"))).target
          == "/examplebucket/big%20video.mp4?partNumber=3&uploadId=u1"
        && (c (.uploadPart k "u1" ⟨3, by decide⟩ (bytes "abc"))).headers.lookup "x-amz-content-sha256"
          == some (SigV4.payloadHash (bytes "abc"))),
    ("multipart call: complete is a POST of the parts in XML, their ETags escaped",
      (c (.completeUpload k "u1" m)).method == .post
        && (c (.completeUpload k "u1" m)).body == bytes ("<CompleteMultipartUpload xmlns=\"http://s3.amazonaws.com/doc/2006-03-01/\">"
          ++ "<Part><PartNumber>1</PartNumber><ETag>&quot;a&quot;</ETag></Part>"
          ++ "<Part><PartNumber>2</PartNumber><ETag>&quot;b&quot;</ETag></Part></CompleteMultipartUpload>")),
    ("multipart call: abort is a DELETE, list parts a GET after a marker",
      (c (.abortUpload k "u1")).method == .delete
        && (c (.listParts k "u1" (some ⟨2, by decide⟩))).target
          == "/examplebucket/big%20video.mp4?part-number-marker=2&uploadId=u1"),
    ("multipart: a manifest must be ascending and not empty",
      (Manifest.of? []).isNone && (Manifest.of? [(⟨2, by decide⟩, "a"), (⟨1, by decide⟩, "b")]).isNone
        && (Manifest.of? [(⟨1, by decide⟩, "a"), (⟨1, by decide⟩, "b")]).isNone
        && (PartNumber.of? 0).isNone && (PartNumber.of? 10001).isNone && (PartNumber.of? 10000).isSome) ]

def initiated : String :=
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<InitiateMultipartUploadResult xmlns=\"http://s3.amazonaws.com/doc/2006-03-01/\">"
    ++ "<Bucket>example-bucket</Bucket><Key>example-object</Key>"
    ++ "<UploadId>VXBsb2FkIElEIGZvciA2aWWpbmcncyBteS1tb3ZpZS5tMnRzIHVwbG9hZA</UploadId>"
    ++ "</InitiateMultipartUploadResult>"

def listed : String :=
  "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<ListPartsResult xmlns=\"http://s3.amazonaws.com/doc/2006-03-01/\">"
    ++ "<Bucket>example-bucket</Bucket><Key>example-object</Key><UploadId>XXBsb2FkIElEIGZvciBlbHZpbmcncyVcdS1tb3ZpZS5tMnRzEEEwbG9hZA</UploadId>"
    ++ "<PartNumberMarker>1</PartNumberMarker><NextPartNumberMarker>3</NextPartNumberMarker>"
    ++ "<MaxParts>2</MaxParts><IsTruncated>true</IsTruncated>"
    ++ "<Part><PartNumber>2</PartNumber><LastModified>2010-11-10T20:48:34.000Z</LastModified>"
    ++ "<ETag>\"7778aef83f66abc1fa1e8477f296d394\"</ETag><Size>10485760</Size></Part>"
    ++ "<Part><PartNumber>3</PartNumber><LastModified>2010-11-10T20:48:33.000Z</LastModified>"
    ++ "<ETag>\"aaaa18db4cc2f85cedef654fccc4a4x8\"</ETag><Size>10485760</Size></Part></ListPartsResult>"

def answerTests : List (String × Bool) :=
  let k := key "k"
  let m := (manifest [(⟨1, by decide⟩, "\"a\"")])
  let r (status : Nat) (headers : List (String × String) := []) (body := "") : Response :=
    { status, headers, body := bytes body }
  [ ("multipart answer: an upload begun, with its id",
      interpret (.createUpload k) (r 200 [] initiated)
        == .started "VXBsb2FkIElEIGZvciA2aWWpbmcncyBteS1tb3ZpZS5tMnRzIHVwbG9hZA"),
    ("multipart answer: a part's ETag, and the parts held, a page at a time",
      interpret (.uploadPart k "u" ⟨1, by decide⟩ .empty) (r 200 [("etag", "\"e1\"")]) == .stored (some "\"e1\"")
        && interpret (.listParts k "u") (r 200 [] listed) == .parts {
          parts := [⟨2, "\"7778aef83f66abc1fa1e8477f296d394\"", 10485760⟩,
            ⟨3, "\"aaaa18db4cc2f85cedef654fccc4a4x8\"", 10485760⟩], next := some 3 }),
    ("multipart answer: completed, or a 200 whose body is an error, or no such upload",
      interpret (.completeUpload k "u" m) (r 200 [] ("<CompleteMultipartUploadResult><Location>x</Location>"
          ++ "<ETag>&quot;3858f62230ac3c915f300c664312c11f-9&quot;</ETag></CompleteMultipartUploadResult>"))
          == .completed (some "\"3858f62230ac3c915f300c664312c11f-9\"")
        && interpret (.completeUpload k "u" m) (r 200 [] "<Error><Code>InternalError</Code></Error>")
          == .refused 200 "InternalError"
        && interpret (.completeUpload k "u" m) (r 404 [] "<Error><Code>NoSuchUpload</Code></Error>")
          == .refused 404 "NoSuchUpload"),
    ("multipart answer: aborted", interpret (.abortUpload k "u") (r 204) == .deleted) ]

def planTests : List (String × Bool) :=
  let mib := 1024 ^ 2
  let p0 := Multipart.Plan.auto 0 (by decide)
  let p1 := Multipart.Plan.auto (5 * mib + 3) (by decide)
  let big := Multipart.Plan.auto Multipart.maxObject_bytes (by decide)
  [ ("multipart plan: an empty body is one empty part", p0.count == 1 && p0.range 0 == (0, 0)),
    ("multipart plan: 5 MiB and 3 bytes are a part of 5 MiB and one of 3 bytes",
      p1.partSize.val == 5 * mib && p1.count == 2 && p1.range 1 == (5 * mib, 5 * mib + 3)),
    ("multipart plan: 5 TiB in at most 10,000 parts of whole MiB",
      big.count ≤ 10000 && big.partSize.val % mib == 0 && big.partSize.val == 525 * mib),
    ("multipart plan: too many parts are refused",
      (Multipart.Plan.of? (10001 * 5 * mib) ⟨5 * mib, by decide⟩).isNone),
    ("multipart concurrency: 1 to 16 admitted, 0 and 17 refused",
      (Multipart.Concurrency.of? 0).isNone && (Multipart.Concurrency.of? 1).isSome
        && (Multipart.Concurrency.of? 16).isSome && (Multipart.Concurrency.of? 17).isNone),
    ("multipart plan batches: 7 parts with concurrency 3 split into waves of 3, 3, 1 in order",
      let p7 := Multipart.Plan.auto (6 * 5 * mib + 1) (by decide)
      let waves := p7.batches ⟨3, by decide⟩
      waves.map (·.length) == [3, 3, 1]
        && waves.flatten.map (·.number.val) == [1, 2, 3, 4, 5, 6, 7]) ]

def contentRangeTests : List (String × Bool) :=
  let matchOk (r : Range) (hdr : String) : Bool :=
    match ContentRange.parse? hdr with
    | some cr => r.matchesContentRange cr
    | none => false
  [ ("content-range: parses bytes first-last/total and bytes first-last/*, rejecting invalid bounds",
      (match ContentRange.parse? "bytes 0-15/100" with
        | some cr => cr.first == 0 && cr.last == 15 && cr.total == some 100 && cr.length == 16
        | none => false)
        && (match ContentRange.parse? "bytes 4-9/*" with
          | some cr => cr.first == 4 && cr.last == 9 && cr.total == none && cr.length == 6
          | none => false)
        && (ContentRange.parse? "bytes 10-5/100").isNone
        && (ContentRange.parse? "bytes 0-100/100").isNone
        && (ContentRange.parse? "bytes */100").isNone
        && (ContentRange.parse? "items 0-5/10").isNone),
    ("content-range: matchesContentRange checks span (including EOF clamp), starting, and final ranges",
      matchOk (.span 0 15 (by decide)) "bytes 0-15/100"
        && matchOk (.span 0 15 (by decide)) "bytes 0-9/10"
        && matchOk (.span 0 15 (by decide)) "bytes 0-15/*"
        && !matchOk (.span 0 15 (by decide)) "bytes 1-16/100"
        && !matchOk (.span 0 15 (by decide)) "bytes 0-14/100"
        && !matchOk (.span 0 15 (by decide)) "bytes 0-14/*"
        && matchOk (.starting 10) "bytes 10-19/20"
        && !matchOk (.starting 10) "bytes 10-18/20"
        && matchOk (.final 5) "bytes 15-19/20"
        && matchOk (.final 50) "bytes 0-19/20"
        && !matchOk (.final 5) "bytes 14-19/20") ]

def tests : List (String × Bool) :=
  awsTests ++ vectorTests ++ partTests ++ checkTests ++ callTests ++ answerTests ++ planTests
    ++ contentRangeTests

/-! ## Forms against the fake S3 of the test kit -/

/-- Posts `form` with `file`; `change` alters the fields first. -/
def post (form : Post.Form) (file : ByteArray) (filename : String := "clip.mp4")
    (change : List (String × String) → List (String × String) := id) : Async (Option Response) :=
  postForm form.url (change form.fields) file filename config

def postTests : Async (List (String × Bool)) := do
  let store ← Fake.start creds "videos"
  let b := store.bucket
  let t ← S3.now
  let policy : Post.Policy := { key := .exact (key "up/a.mp4"), length := range 1 100
                                contentType := some "video/mp4", expiry := expiry 600 }
  let form := Post.form b creds t policy
  let clip := bytes "twenty bytes of clip"
  let ok ← post form clip
  let stored ← store.object? "up/a.mp4"
  let large ← post form (ByteArray.mk (Array.replicate 101 65))
  let empty ← post form .empty
  let set (name value : String) (fs : List (String × String)) :=
    fs.map fun (n, v) => if n == name then (n, value) else (n, v)
  let otherKey ← post form clip (change := set "key" "up/b.mp4")
  let otherType ← post form clip (change := set "Content-Type" "text/html")
  let extra ← post form clip (change := fun fs => ("acl", "public-read") :: fs)
  let wider := Post.document b creds t { policy with length := range 1 1000 }
  let tampered ← post form clip (change := set "policy" wider.encode)
  let prefixed := Post.form b creds t { policy with key := .startsWith "user/alice/", contentType := none }
  let chosen ← post prefixed clip "cat.png"
  let outside ← post prefixed clip (change := set "key" "user/bob/cat.png")
  let old := Post.form b creds (Civil.DateTime.ofUnix (t.toUnix - 3600)) { policy with expiry := expiry 60 }
  let expired ← post old clip
  let chosenKept ← store.holds "user/alice/cat.png"
  store.stop
  let withToken := { creds with sessionToken := some ⟨"tok"⟩ }
  let tokenStore ← Fake.start withToken "videos"
  let tb := tokenStore.bucket
  let tokened ← post (Post.form tb withToken t policy) clip
  let untokened ← post (Post.form tb creds t policy) clip
  tokenStore.stop
  return [
    ("s3 fake, post: a form under its policy stores the file, with its type",
      status ok == 204 && stored == some (clip, "video/mp4")),
    ("s3 fake, post: a file larger or smaller than the range is refused as S3 refuses it",
      status large == 400 && code large == "EntityTooLarge" && status empty == 400
        && code empty == "EntityTooSmall"),
    ("s3 fake, post: another key, another type, a field the policy does not name, refused",
      status otherKey == 403 && status otherType == 403 && status extra == 403),
    ("s3 fake, post: a policy changed after signing is refused",
      status tampered == 403 && code tampered == "SignatureDoesNotMatch"),
    ("s3 fake, post: under a prefix the file's name is the key's end, and a key outside it refused",
      status chosen == 204 && chosenKept && status outside == 403),
    ("s3 fake, post: an expired policy is refused", status expired == 403 && code expired == "AccessDenied"),
    ("s3 fake, post: a session token is a field the policy names, and one missing refused",
      status tokened == 204 && status untokened == 403) ]

/-! ## Multipart against the fake -/

def mib : Nat := 1024 ^ 2

def filled (n : Nat) (byte : UInt8) : ByteArray := ByteArray.mk (Array.replicate n byte)

/-- The events of a run of the flow, for the multipart model: each call and its answer. -/
abbrev Request := Lanes.Multipart.Request Unit ByteArray String

inductive In where
  | reply (call : Nat) (r : Rpc.Reply (Lanes.Multipart.Answer ByteArray String))
  deriving DecidableEq, Repr, Hashable

abbrev TraceItem := Rpc.Call Request ⊕ In

def toStep : TraceItem → Option (Rpc.Step Request (Lanes.Multipart.Answer ByteArray String) Empty)
  | .inl c => some (.call c)
  | .inr (.reply call r) => some (.reply call r)

def uploadNumber (id : String) : Nat := ((id.drop 7).toString.toNat?).getD 0

def modelled (body : ByteArray) : Multipart.Step → Request
  | .create => .create ()
  | .part id n first stop => .part (uploadNumber id) n.val (body.extract first stop)
  | .complete id m => .complete () (uploadNumber id) (m.val.map fun (n, e) => (n.val, e))
  | .abort id => .abort (uploadNumber id)
  | .check => .get ()

def answerOf : Option Answer → Rpc.Reply (Lanes.Multipart.Answer ByteArray String)
  | some (.started id) => .answer (.created (uploadNumber id))
  | some (.stored (some e)) => .answer (.stored e)
  | some (.completed _) => .answer .completed
  | some .deleted => .answer .aborted
  | some _ => .answer .refused
  | none => .unknown

/-- `S3.upload`'s loop, with its calls and answers kept as events for the model. -/
def recorded (b : Bucket) (flow : Multipart.Flow) (body : ByteArray) :
    Async (Multipart.Phase × List TraceItem) := do
  let mut f := flow
  let mut events := #[]
  for i in [0:flow.bound] do
    let some step := f.next | break
    let answer ← try exchange b creds (f.op body step) config catch _ => pure none
    events := events.push (.inl ⟨i, 1000, modelled body step⟩) |>.push (.inr (.reply i (answerOf answer)))
    f := f.answer answer
  return (f.phase, events.toList)

def completeLost (b : Bucket) (flow : Multipart.Flow) (body : ByteArray) (sent : Bool) :
    Async Multipart.Phase := do
  let mut f := flow
  for _ in [0:flow.bound] do
    let some step := f.next | break
    let complete := step matches .complete ..
    let answer ← if complete && !sent then pure none
      else try exchange b creds (f.op body step) config catch _ => pure none
    f := f.answer (if complete then none else answer)
  return f.phase

def multipartTests : Async (List (String × Bool)) := do
  let store ← Fake.start creds "videos"
  let b := store.bucket
  let ex (op : Op) := exchange b creds op { config with maxResponseBytes := 16 * mib }
  let body := filled (5 * mib) 97 ++ bytes "end"
  let k := key "big/a.mp4"
  let flow := Multipart.Flow.start k (Multipart.Plan.auto (5 * mib + 3) (by decide)) (some "video/mp4")
  let (phase, events) ← recorded b flow body
  let whole ← ex (.get k)
  let plan := Multipart.Plan.auto (5 * mib + 3) (by decide)
  let lostDone ← completeLost b (Multipart.Flow.start (key "big/lost.mp4") plan) body true
  let other := key "big/other.mp4"
  let _ ← ex (.put other (filled (5 * mib + 3) 98))
  let lostNotDone ← completeLost b (Multipart.Flow.start other plan) body false
  -- Parts by hand: out of order, one sent again with other bytes.
  let k2 := key "big/b.mp4"
  let started ← ex (.createUpload k2)
  let id := match started with | some (.started id) => id | _ => ""
  let tail := bytes "tail"
  let first := filled (5 * mib) 98
  let p2 ← ex (.uploadPart k2 id ⟨2, by decide⟩ tail)
  let _ ← ex (.uploadPart k2 id ⟨1, by decide⟩ (filled (5 * mib) 97))
  let p1 ← ex (.uploadPart k2 id ⟨1, by decide⟩ first)
  let held ← ex (.listParts k2 id)
  let etagOf (a : Option Answer) := match a with | some (.stored (some e)) => e | _ => ""
  let listing := (manifest [(⟨1, by decide⟩, etagOf p1), (⟨2, by decide⟩, etagOf p2)])
  let stale := (manifest [(⟨1, by decide⟩, etag (filled (5 * mib) 97)), (⟨2, by decide⟩, etagOf p2)])
  let wrong ← ex (.completeUpload k2 id stale)
  let done ← ex (.completeUpload k2 id listing)
  let again ← ex (.completeUpload k2 id listing)
  let object ← ex (.get k2)
  -- Parts too small, and an abort.
  let k3 := key "big/c.mp4"
  let id3 := match ← ex (.createUpload k3) with | some (.started id) => id | _ => ""
  let s1 ← ex (.uploadPart k3 id3 ⟨1, by decide⟩ (bytes "small"))
  let s2 ← ex (.uploadPart k3 id3 ⟨2, by decide⟩ (bytes "parts"))
  let small := (manifest [(⟨1, by decide⟩, etagOf s1), (⟨2, by decide⟩, etagOf s2)])
  let tooSmall ← ex (.completeUpload k3 id3 small)
  let aborted ← ex (.abortUpload k3 id3)
  let afterAbort ← ex (.uploadPart k3 id3 ⟨1, by decide⟩ (bytes "x"))
  -- A browser's parts through presigned links, the first with its length signed.
  let k4 := key "big/d.mp4"
  let id4 := match ← ex (.createUpload k4) with | some (.started id) => id | _ => ""
  let t ← S3.now
  let link1 := presignPart b creds t k4 id4 ⟨1, by decide⟩ ⟨600, by decide⟩ (some (5 * mib))
  let link2 := presignPart b creds t k4 id4 ⟨2, by decide⟩ ⟨600, by decide⟩
  let short ← follow link1 .put (filled (5 * mib - 1) 99)
  let put1 ← follow link1 .put (filled (5 * mib) 99)
  let put2 ← follow link2 .put tail
  let browserEtag (r : Option Response) := ((r.bind (·.headers.lookup "etag")).getD "")
  let byLinks := (manifest [(⟨1, by decide⟩, browserEtag put1), (⟨2, by decide⟩, browserEtag put2)])
  let linked ← ex (.completeUpload k4 id4 byLinks)
  let linkedObject ← ex (.get k4)
  let shortMismatch ← S3.upload b creds flow (bytes "short") config (backoff_ms := 0)
  let longMismatch ← S3.upload b creds flow (body ++ bytes "extra") config (backoff_ms := 0)
  let k5 := key "big/e.mp4"
  let uploaded ← S3.upload b creds (Multipart.Flow.start k5 plan) body config (backoff_ms := 0)
  let uploadedObject ← ex (.get k5)
  let uploadedHead ← ex (.head k5 true)
  let plainHead ← ex (.head k5)
  let sha (part : ByteArray) := Base64.encode .std (Sha256.hash part)
  -- Parts by hand with their SHA-256: another's, none, and a Complete without them or with another's.
  let k6 := key "big/f.mp4"
  let id6 := match ← ex (.createUpload k6 none true) with | some (.started id) => id | _ => ""
  let badDigest ← follow (presignPart b creds t k6 id6 ⟨1, by decide⟩ ⟨600, by decide⟩) .put first
    (headers := [("x-amz-checksum-sha256", sha tail)])
  let badHash ← ex (.uploadPart k6 id6 ⟨1, by decide⟩ first (some (sha tail)))
  let noDigest ← ex (.uploadPart k6 id6 ⟨1, by decide⟩ first)
  let c1 ← ex (.uploadPart k6 id6 ⟨1, by decide⟩ first (some (sha first)))
  let c2 ← ex (.uploadPart k6 id6 ⟨2, by decide⟩ tail (some (sha tail)))
  let summed := manifest [(⟨1, by decide⟩, etagOf c1), (⟨2, by decide⟩, etagOf c2)]
  let unsummed ← ex (.completeUpload k6 id6 summed)
  let swapped ← ex (.completeUpload k6 id6 summed [sha tail, sha first])
  let summedDone ← ex (.completeUpload k6 id6 summed [sha first, sha tail])
  let summedHead ← ex (.head k6 true)
  let unasked ← ex (.uploadPart k2 "upload-none" ⟨1, by decide⟩ tail)
  let id7 := match ← ex (.createUpload k6) with | some (.started id) => id | _ => ""
  let unexpected ← ex (.uploadPart k6 id7 ⟨1, by decide⟩ tail (some (sha tail)))
  store.stop
  let sumOf (a : Option Answer) := match a with | some (.found info) => info.checksum | _ => none
  let aws (parts : List ByteArray) :=
    (Multipart.composite (parts.map sha)).map (· ++ s!"-{parts.length}")
  return [
    ("s3 fake, multipart: the server's upload of 5 MiB and 3 bytes completes, with the ETag `etagOf` gives its parts",
      phase == .done (Multipart.etagOf (manifest
        [(⟨1, by decide⟩, etag (filled (5 * mib) 97)), (⟨2, by decide⟩, etag (bytes "end"))]))),
    ("s3 fake, multipart: `S3.upload` ends done with the ETag of its parts, and the object is the body",
      uploaded == phase && (phase matches .done (some _))
        && (match uploadedObject with | some (.object _ got) => got == body | _ => false)),
    ("s3 fake, multipart: `S3.upload` sends each part's SHA-256, and a `HEAD` that asks is answered the object's, as AWS makes it",
      (sumOf uploadedHead).isSome && sumOf uploadedHead == aws [filled (5 * mib) 97, bytes "end"]
        && sumOf plainHead == none),
    ("s3 fake, multipart: a part with another's SHA-256 is refused, signed with it or not, and one with none or one unasked for",
      status badDigest == 400 && code badDigest == "BadDigest"
        && badHash == some (.refused 403 "SignatureDoesNotMatch")
        && noDigest == some (.refused 400 "InvalidRequest")
        && unexpected == some (.refused 400 "InvalidRequest")
        && unasked == some (.refused 404 "NoSuchUpload")),
    ("s3 fake, multipart: a Complete without its parts' SHA-256 or with another's is refused, and with them completes",
      unsummed == some (.refused 400 "InvalidRequest") && swapped == some (.refused 400 "InvalidPart")
        && (summedDone matches some (.completed (some _)))
        && (sumOf summedHead).isSome && sumOf summedHead == aws [first, tail]),
    ("s3 fake, multipart: upload fails immediately when body.size differs from flow.plan.size",
      (shortMismatch matches .failed _) && (longMismatch matches .failed _)),
    ("s3 fake, multipart: the object is the body, whole and in order",
      match whole with | some (.object _ got) => got == body | _ => false),
    ("s3 fake, multipart: a Complete that took effect, every answer lost, is done by the object's ETag",
      lostDone == phase && (phase matches .done (some _))),
    ("s3 fake, multipart: a Complete never made, at a key that holds an object of the same size, is aborted and ends unknown",
      lostNotDone == .unknown "a Complete was sent, and the object there is another"),
    ("s3 fake, multipart: the run is one the multipart model allows",
      (Lanes.Multipart.server etag).allows (events.filterMap toStep)),
    ("s3 fake, multipart: parts sent out of order and one sent again are listed with the last ETags",
      match held with
      | some (.parts p) => p.parts.map (·.number) == [1, 2] && p.parts.map (·.etag) == [etagOf p1, etagOf p2]
      | _ => false),
    ("s3 fake, multipart: a stale ETag is refused, and the parts listed make the object, in order",
      wrong == some (.refused 400 "InvalidPart")
        && (match object with | some (.object _ got) => got == first ++ tail | _ => false)),
    ("s3 fake, multipart: complete made twice is answered the same",
      done.isSome && done == again && (done matches some (.completed (some _)))),
    ("s3 fake, multipart: a part under 5 MiB but the last is refused, an abort ends the upload",
      tooSmall == some (.refused 400 "EntityTooSmall") && aborted == some .deleted
        && afterAbort == some (.refused 404 "NoSuchUpload")),
    ("s3 fake, multipart: a browser puts parts through presigned links, the length signed refusing another",
      status short == 403 && status put1 == 200 && status put2 == 200
        && (linked matches some (.completed _))
        && (match linkedObject with | some (.object _ got) => got == filled (5 * mib) 99 ++ tail | _ => false)) ]

def parallelAndStreamTests : Async (List (String × Bool)) := do
  let store ← Fake.start creds "videos"
  let b := store.bucket
  let ex (op : Op) := exchange b creds op { config with maxResponseBytes := 16 * mib }
  -- 3-part body: 5 MiB + 5 MiB + 7 bytes, uploaded in parallel (1 wave of 3, and 2 waves of 2+1).
  let p1 := filled (5 * mib) 65
  let p2 := filled (5 * mib) 66
  let p3 := bytes "tail123"
  let body3 := p1 ++ p2 ++ p3
  let plan3 := Multipart.Plan.auto (10 * mib + 7) (by decide)
  let kPar4 := key "par/wave1.bin"
  let phase4 ← S3.upload b creds (Multipart.Flow.start kPar4 plan3 (some "application/octet-stream"))
    body3 config (backoff_ms := 0) (concurrency := ⟨4, by decide⟩)
  let got4 ← ex (.get kPar4)
  let head4 ← ex (.head kPar4 true)
  let kPar2 := key "par/wave2.bin"
  let phase2 ← S3.upload b creds (Multipart.Flow.start kPar2 plan3) body3 config
    (backoff_ms := 0) (concurrency := ⟨2, by decide⟩)
  let got2 ← ex (.get kPar2)
  let expectedEtag := Multipart.etagOf (manifest
    [(⟨1, by decide⟩, etag p1), (⟨2, by decide⟩, etag p2), (⟨3, by decide⟩, etag p3)])
  let sha (part : ByteArray) := Base64.encode .std (Sha256.hash part)
  let expectedSum := (Multipart.composite [sha p1, sha p2, sha p3]).map (· ++ "-3")
  -- Abort on part failure: verify AbortMultipartUpload is sent when a part is refused.
  let abortedRef ← IO.mkRef false
  let (abortSrv, abortPort) ← Lanes.Testing.serve (limits := { body_max := 16 * mib }) fun i => do
    let r := i.request
    if r.method == .post && r.query.any (·.1 == "uploads") then
      let body := bytes "<InitiateMultipartUploadResult><UploadId>u-abort</UploadId></InitiateMultipartUploadResult>"
      return some { status := 200, headers := [("content-type", "application/xml")], body }
    else if r.method == .put && r.query.any (·.1 == "partNumber") then
      let body := bytes "<Error><Code>AccessDenied</Code></Error>"
      return some { status := 403, headers := [("content-type", "application/xml")], body }
    else if r.method == .delete && r.query.lookup "uploadId" == some "u-abort" then
      abortedRef.set true
      return some { status := 204, headers := [], body := .empty }
    else
      return some { status := 404, headers := [], body := .empty }
  let abortBucket : Bucket := {
    name := "videos", region := "us-east-1",
    endpoint := { host := "127.0.0.1", port := abortPort, scheme := .http, addressing := .path } }
  let failPhase ← S3.upload abortBucket creds
    (Multipart.Flow.start (key "par/fail.bin") plan3 (maxAttempts := 1))
    body3 config (backoff_ms := 0) (concurrency := ⟨2, by decide⟩)
  let wasAborted ← abortedRef.get
  abortSrv.close
  -- Streamed uploadFile & downloadToFile & downloadStream.
  let dir : System.FilePath := s!"/tmp/lanes-s3-stream-{← IO.monoNanosNow}"
  IO.FS.createDirAll dir
  try
    let srcBody := filled (5 * mib) 77 ++ bytes "stream-ending"
    let srcPath := dir / "source.bin"
    let dstPath := dir / "downloaded.bin"
    let rangePath := dir / "range.bin"
    let emptyPath := dir / "empty.bin"
    let missingPath := dir / "missing.bin"
    IO.FS.writeBinFile srcPath srcBody
    let kFile := key "stream/file.bin"
    let upPhase ← S3.uploadFile b creds kFile srcPath (some "application/octet-stream") config
      (backoff_ms := 0) (concurrency := ⟨2, by decide⟩)
    -- Download with maxResponseBytes = 64 KiB (< 5 MiB) to prove body is streamed, not buffered.
    let smallCfg : Client.Config := { config with maxResponseBytes := 65536 }
    let dlOutcome ← S3.downloadToFile b creds kFile dstPath none smallCfg
    let dstBody ← IO.FS.readBinFile dstPath
    let rangeOutcome ← S3.downloadToFile b creds kFile rangePath
      (some (.span 0 15 (by decide))) smallCfg
    let rangeBody ← IO.FS.readBinFile rangePath
    -- Streamed chunks via downloadStream.
    let chunksRef ← IO.mkRef 0
    let bytesRef ← IO.mkRef 0
    let streamOutcome ← S3.downloadStream b creds kFile (fun c => do
        chunksRef.modify (· + 1)
        bytesRef.modify (· + c.size)) none smallCfg
    let chunkCount ← chunksRef.get
    let streamedBytes ← bytesRef.get
    -- 0-byte object creates an empty file; missing object returns .missing and creates no file.
    let kEmpty := key "stream/empty.bin"
    let _ ← ex (.put kEmpty .empty)
    let emptyOutcome ← S3.downloadToFile b creds kEmpty emptyPath none smallCfg
    let emptyExists ← emptyPath.pathExists
    let emptySize ← if emptyExists then do pure (← IO.FS.readBinFile emptyPath).size else pure 999
    let missingOutcome ← S3.downloadToFile b creds (key "stream/does-not-exist") missingPath none smallCfg
    let missingExists ← missingPath.pathExists
    let missingFileUpload ← S3.uploadFile b creds (key "stream/nope") (dir / "nonexistent.bin") none config
    -- Atomic temp-file regression: pre-existing destination file is preserved when download fails mid-transfer.
    let existingPath := dir / "existing.bin"
    let sentinel := bytes "preserve-me-intact"
    IO.FS.writeBinFile existingPath sentinel
    let cutSrv ← TCP.Socket.Server.mk
    cutSrv.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
    cutSrv.listen 16
    let cutPort := (← cutSrv.getSockName).port
    background do
      try
        let client ← cutSrv.accept
        discard <| client.recv? 65536
        client.send (bytes "HTTP/1.1 200 OK\r\nContent-Length: 1000\r\n\r\npartial-bytes")
        client.close
      catch _ => pure ()
    let cutBucket : Bucket := {
      name := "videos", region := "us-east-1",
      endpoint := { host := "127.0.0.1", port := cutPort, scheme := .http, addressing := .path } }
    let cutOutcome ← S3.downloadToFile cutBucket creds (key "cut") existingPath none smallCfg
    cutSrv.close
    let preserved ← IO.FS.readBinFile existingPath
    let entries ← dir.readDir
    let leftoverTmp := entries.any fun e => e.fileName.startsWith "existing.bin.part."
    -- 206 ranged download regressions: mismatched Content-Range interval, truncated chunked 206 body,
    -- and Content-Length mismatch must all be rejected without committing or invoking onChunk on bad headers.
    let serveRawOnce (rawResp : String) : Async Bucket := do
      let srv ← TCP.Socket.Server.mk
      srv.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
      srv.listen 16
      let port := (← srv.getSockName).port
      background do
        try
          let client ← srv.accept
          discard <| client.recv? 65536
          client.send (bytes rawResp)
          client.close
        catch _ => pure ()
        srv.close
      return {
        name := "videos", region := "us-east-1",
        endpoint := { host := "127.0.0.1", port, scheme := .http, addressing := .path } }
    let reqRange := some (Range.span 0 15 (by decide))
    let badRangeBucket ← serveRawOnce
      "HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 1-16/100\r\nContent-Length: 16\r\n\r\n0123456789abcdef"
    let badRangeOutcome ← S3.downloadToFile badRangeBucket creds (key "bad-range") existingPath reqRange smallCfg
    let badRangeStreamBucket ← serveRawOnce
      "HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 1-16/100\r\nContent-Length: 16\r\n\r\n0123456789abcdef"
    let badRangeChunksRef ← IO.mkRef 0
    let badRangeStreamOutcome ← S3.downloadStream badRangeStreamBucket creds (key "bad-range")
      (fun _ => badRangeChunksRef.modify (· + 1)) reqRange smallCfg
    let badRangeChunks ← badRangeChunksRef.get
    let trunc206Bucket ← serveRawOnce
      "HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 0-15/100\r\nTransfer-Encoding: chunked\r\n\r\na\r\n0123456789\r\n0\r\n\r\n"
    let trunc206Outcome ← S3.downloadToFile trunc206Bucket creds (key "trunc-206") existingPath reqRange smallCfg
    let badCl206Bucket ← serveRawOnce
      "HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 0-15/100\r\nContent-Length: 10\r\n\r\n0123456789"
    let badClChunksRef ← IO.mkRef 0
    let badCl206Outcome ← S3.downloadStream badCl206Bucket creds (key "bad-cl-206")
      (fun _ => badClChunksRef.modify (· + 1)) reqRange smallCfg
    let badClChunks ← badClChunksRef.get
    let extra206Bucket ← serveRawOnce
      "HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 0-15/100\r\nTransfer-Encoding: chunked\r\n\r\n12\r\n0123456789abcdef!!\r\n0\r\n\r\n"
    let extra206Outcome ← S3.downloadToFile extra206Bucket creds (key "extra-206") existingPath reqRange smallCfg
    let extra206StreamBucket ← serveRawOnce
      "HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 0-15/100\r\nTransfer-Encoding: chunked\r\n\r\n12\r\n0123456789abcdef!!\r\n0\r\n\r\n"
    let extra206StreamBytesRef ← IO.mkRef 0
    let extra206StreamOutcome ← S3.downloadStream extra206StreamBucket creds (key "extra-206-stream")
      (fun c => extra206StreamBytesRef.modify (· + c.size)) reqRange smallCfg
    let extra206StreamBytes ← extra206StreamBytesRef.get
    let extra206SplitBucket ← serveRawOnce
      "HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 0-15/100\r\nTransfer-Encoding: chunked\r\n\r\n10\r\n0123456789abcdef\r\n2\r\n!!\r\n0\r\n\r\n"
    let extra206SplitBytesRef ← IO.mkRef 0
    let extra206SplitOutcome ← S3.downloadStream extra206SplitBucket creds (key "extra-206-split")
      (fun c => extra206SplitBytesRef.modify (· + c.size)) reqRange smallCfg
    let extra206SplitBytes ← extra206SplitBytesRef.get
    let dupCr206Bucket ← serveRawOnce
      "HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 0-15/100\r\nContent-Range: bytes 0-15/100\r\nContent-Length: 16\r\n\r\n0123456789abcdef"
    let dupCrChunksRef ← IO.mkRef 0
    let dupCr206Outcome ← S3.downloadStream dupCr206Bucket creds (key "dup-cr-206")
      (fun _ => dupCrChunksRef.modify (· + 1)) reqRange smallCfg
    let dupCrChunks ← dupCrChunksRef.get
    let unknownSuffixBucket ← serveRawOnce
      "HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 10-11/*\r\nContent-Length: 2\r\n\r\nab"
    let unknownSuffixChunksRef ← IO.mkRef 0
    let unknownSuffixOutcome ← S3.downloadStream unknownSuffixBucket creds (key "unknown-suffix-206")
      (fun _ => unknownSuffixChunksRef.modify (· + 1)) (some (Range.final 5)) smallCfg
    let unknownSuffixChunks ← unknownSuffixChunksRef.get
    let unknownStartBucket ← serveRawOnce
      "HTTP/1.1 206 Partial Content\r\nContent-Range: bytes 0-15/*\r\nContent-Length: 16\r\n\r\n0123456789abcdef"
    let unknownStartChunksRef ← IO.mkRef 0
    let unknownStartOutcome ← S3.downloadStream unknownStartBucket creds (key "unknown-start-206")
      (fun _ => unknownStartChunksRef.modify (· + 1)) (some (Range.starting 0)) smallCfg
    let unknownStartChunks ← unknownStartChunksRef.get
    let preservedAfter206 ← IO.FS.readBinFile existingPath
    let entriesAfter206 ← dir.readDir
    let leftoverTmpAfter206 := entriesAfter206.any fun e => e.fileName.startsWith "existing.bin.part."
    -- Bounded interim 1xx head bytes: repeated 100 Continue past headLimit is rejected.
    let floodSrv ← TCP.Socket.Server.mk
    floodSrv.bind (.v4 ⟨.ofParts 127 0 0 1, 0⟩)
    floodSrv.listen 16
    let floodPort := (← floodSrv.getSockName).port
    background do
      try
        let client ← floodSrv.accept
        discard <| client.recv? 65536
        let cont := bytes (String.join (List.replicate 20 "HTTP/1.1 100 Continue\r\n\r\n")
          ++ "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok")
        client.send cont
        client.close
      catch _ => pure ()
    let floodCall : Client.Call := {
      host := "127.0.0.1", port := floodPort, scheme := .http,
      request := { method := .get, path := ["x"] } }
    let floodRes ← Client.exchangeStream floodCall { timeout_ms := 3000, maxResponseBytes := 256 }
      4096 (fun _ _ => pure true) (fun _ => pure ())
    floodSrv.close
    -- Resumed Multipart.Flow progress: resume from `.uploading` (with empty digests cache!) and `.completing`.
    let kRes := key "par/resumed.bin"
    let resId := match ← ex (.createUpload kRes none true) with | some (.started id) => id | _ => ""
    let resP1 ← ex (.uploadPart kRes resId ⟨1, by decide⟩ p1 (some (sha p1)))
    let resEtag1 := match resP1 with | some (.stored (some e)) => e | _ => ""
    let resumedFlow : Multipart.Flow := {
      Multipart.Flow.start kRes plan3 with
      phase := .uploading resId [(⟨1, by decide⟩, resEtag1)]
      digests := [] }
    let resumedPhase ← S3.upload b creds resumedFlow body3 config (backoff_ms := 0)
      (concurrency := ⟨2, by decide⟩)
    let resumedGot ← ex (.get kRes)
    -- Resumed `.uploading` with `attempts := 2, maxAttempts := 3`: first pending part gets only 1 attempt.
    let attemptCountRef ← IO.mkRef 0
    let (attSrv, attPort) ← Lanes.Testing.serve (limits := { body_max := 16 * mib }) fun i => do
      let r := i.request
      if r.method == .put && r.query.any (·.1 == "partNumber") then
        attemptCountRef.modify (· + 1)
        let body := bytes "<Error><Code>SlowDown</Code></Error>"
        return some { status := 503, headers := [("content-type", "application/xml")], body }
      else if r.method == .delete then
        return some { status := 204, headers := [], body := .empty }
      else
        return some { status := 404, headers := [], body := .empty }
    let attBucket : Bucket := {
      name := "videos", region := "us-east-1",
      endpoint := { host := "127.0.0.1", port := attPort, scheme := .http, addressing := .path } }
    let attFlow : Multipart.Flow := {
      Multipart.Flow.start (key "par/att.bin") plan3 (maxAttempts := 3) with
      phase := .uploading "u-att" [(⟨1, by decide⟩, resEtag1)]
      attempts := 2
      digests := [sha p1] }
    let attPhase ← S3.upload attBucket creds attFlow body3 config (backoff_ms := 0)
      (concurrency := ⟨1, by decide⟩)
    let attCount ← attemptCountRef.get
    attSrv.close
    let kComp := key "par/resumed-complete.bin"
    let compId := match ← ex (.createUpload kComp none true) with | some (.started id) => id | _ => ""
    let cp1 ← ex (.uploadPart kComp compId ⟨1, by decide⟩ p1 (some (sha p1)))
    let cp2 ← ex (.uploadPart kComp compId ⟨2, by decide⟩ p2 (some (sha p2)))
    let cp3 ← ex (.uploadPart kComp compId ⟨3, by decide⟩ p3 (some (sha p3)))
    let etagOfA (a : Option Answer) := match a with | some (.stored (some e)) => e | _ => ""
    let compManifest := manifest [(⟨1, by decide⟩, etagOfA cp1), (⟨2, by decide⟩, etagOfA cp2), (⟨3, by decide⟩, etagOfA cp3)]
    let compFlow : Multipart.Flow := {
      Multipart.Flow.start kComp plan3 with
      phase := .completing compId compManifest
      digests := [sha p1, sha p2, sha p3] }
    let compPhase ← S3.upload b creds compFlow body3 config (backoff_ms := 0)
    store.stop
    let sumOf (a : Option Answer) := match a with | some (.found info) => info.checksum | _ => none
    return [
      ("s3 parallel: 3-part upload with concurrency 4 completes with matching ETag, checksum, and body",
        phase4 == .done expectedEtag && sumOf head4 == expectedSum
          && (match got4 with | some (.object _ got) => got == body3 | _ => false)),
      ("s3 parallel: 3-part upload with concurrency 2 (2 waves) completes with matching ETag and body",
        phase2 == .done expectedEtag
          && (match got2 with | some (.object _ got) => got == body3 | _ => false)),
      ("s3 parallel: a refused part aborts the multipart upload cleanly without leaking parts",
        (failPhase matches .failed _) && wasAborted),
      ("s3 parallel: resuming a checksummed flow with empty digests or from .completing preserves progress and attempts budget",
        resumedPhase == .done expectedEtag
          && (match resumedGot with | some (.object _ got) => got == body3 | _ => false)
          && compPhase == .done expectedEtag
          && (attPhase matches .failed _) && attCount == 1),
      ("s3 stream: uploadFile streams a multi-part file from disk and downloadToFile streams it back past maxResponseBytes",
        (upPhase matches .done (some _))
          && (match dlOutcome with | .answered (.found info) => info.size == srcBody.size | _ => false)
          && dstBody == srcBody),
      ("s3 stream: downloadToFile supports byte ranges, 0-byte objects, and leaves no file on 404",
        (match rangeOutcome with | .answered (.found info) => info.size == 16 | _ => false)
          && rangeBody == srcBody.extract 0 16
          && (match emptyOutcome with | .answered (.found info) => info.size == 0 | _ => false)
          && emptyExists && emptySize == 0
          && missingOutcome == .answered .missing && !missingExists),
      ("s3 stream: downloadToFile preserves an existing destination file and cleans up its temp file on mid-transfer failure",
        cutOutcome == .unanswered .incomplete && preserved == sentinel && !leftoverTmp),
      ("s3 stream: 206 ranged downloads reject mismatched Content-Range intervals, duplicate headers, unknown totals on open-ended ranges, Content-Length mismatches, and truncated/extra bodies without committing",
        badRangeOutcome == .answered .unreadable
          && badRangeStreamOutcome == .answered .unreadable && badRangeChunks == 0
          && trunc206Outcome == .answered .unreadable
          && badCl206Outcome == .answered .unreadable && badClChunks == 0
          && extra206Outcome == .answered .unreadable
          && extra206StreamOutcome == .answered .unreadable && extra206StreamBytes == 0
          && extra206SplitOutcome == .answered .unreadable && extra206SplitBytes == 16
          && dupCr206Outcome == .answered .unreadable && dupCrChunks == 0
          && unknownSuffixOutcome == .answered .unreadable && unknownSuffixChunks == 0
          && unknownStartOutcome == .answered .unreadable && unknownStartChunks == 0
          && preservedAfter206 == sentinel && !leftoverTmpAfter206),
      ("s3 range: ContentRange.parse? and Range.matchesContentRange validate bounds, clamping, and unknown totals",
        (match ContentRange.parse? "bytes 0-15/16" with
          | some cr => cr.first == 0 && cr.last == 15 && cr.total == some 16 && cr.length == 16
              && (Range.span 0 15 (by decide)).matchesContentRange cr
              && (Range.span 0 99 (by decide)).matchesContentRange cr
              && (Range.starting 0).matchesContentRange cr
              && (Range.final 16).matchesContentRange cr
              && (Range.final 50).matchesContentRange cr
              && !(Range.span 1 15 (by decide)).matchesContentRange cr
              && !(Range.final 10).matchesContentRange cr
          | none => false)
        && (match ContentRange.parse? "bytes 0-15/*" with
          | some cr => cr.total == none && cr.length == 16
              && (Range.span 0 15 (by decide)).matchesContentRange cr
              && !(Range.span 0 99 (by decide)).matchesContentRange cr
              && !(Range.starting 0).matchesContentRange cr
              && !(Range.final 16).matchesContentRange cr
              && !(Range.final 15).matchesContentRange cr
          | none => false)
        && (match ContentRange.parse? "bytes 10-11/*" with
          | some cr => cr.total == none && cr.length == 2
              && !(Range.final 5).matchesContentRange cr
              && !(Range.starting 10).matchesContentRange cr
          | none => false)
        && (ContentRange.parse? "bytes 10-5/20").isNone
        && (ContentRange.parse? "bytes 0-20/20").isNone
        && (ContentRange.parse? "bytes */100").isNone
        && (ContentRange.parse? "items 0-5/10").isNone),
      ("s3 stream: exchangeStream rejects repeated 1xx interim heads exceeding headLimit",
        floodRes matches .error .incomplete),
      ("s3 stream: downloadStream delivers multiple chunks totaling the object size; missing source file fails uploadFile",
        (match streamOutcome with | .answered (.found info) => info.size == srcBody.size | _ => false)
          && streamedBytes == srcBody.size && chunkCount > 1
          && (missingFileUpload matches .failed _)) ]
  finally
    discard (IO.FS.removeDirAll dir).toBaseIO

def live : Async (List (String × Bool)) := do
  return (← postTests) ++ (← multipartTests) ++ (← parallelAndStreamTests)

end LanesTests.S3Upload
