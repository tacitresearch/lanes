# S3

Status: **checked: model plus oracle**. For any S3-compatible store (AWS, MinIO), named virtual-hosted or by path.

- **Client**: pure calls and the reading of answers (`Basic.lean`, `Xml.lean`), browser uploads
  by a form under a policy (`Post.lean`, proved in `PostSound.lean`) and multipart uploads
  (`Multipart.lean`); the IO, which signs with the core's Signature Version 4 and only performs,
  is `IO/Client.lean`. Each part of a multipart upload carries its SHA-256. One whose Complete
  was not answered is confirmed, after the upload is aborted, by the object's checksum, the SHA-256
  of the parts' SHA-256s, whatever the store's ETag; or, from a store that keeps no checksum, by
  its ETag, the MD5 of the parts' MD5s and their number (`Multipart.Flow.done_completed`,
  `Multipart.Flow.check_confirmed`). `failed` says that no Complete was sent, or one only, which
  S3 refused for good (`Multipart.Flow.failed_unsent`, `Multipart.read_rejected`, joined in
  `MultipartSound.lean` by `Multipart.Flow.failed_makes_nothing`); after a
  Complete, what the `HEAD` does not confirm is `unknown`.
- **Model**: the object store, `Lanes/Outside/ObjectStore.lean`, a shape of the core; and S3's
  multipart uploads, `MultipartModel.lean`, built from the core's `Lanes/Outside/Rpc.lean`. The
  multipart model is here, not in the core, because only S3 has it.
- **Oracle**: moto, an emulator. `oracles/moto/run.sh` runs the calls, the forms and the
  multipart flow against moto's S3 and checks the runs against the models
  (`oracles/moto/s3.jsonl`, `oracles/moto/s3-post.jsonl`, `oracles/moto/s3-multipart.jsonl`);
  CI runs it nightly. The signing is compared with botocore (`oracles/botocore`) and the XML
  reader with Go's (`oracles/go/xml`) on every pull request.
- **Fake**: `Testing.lean`, the fake S3 that tests run against, which checks each signature.
  It is here rather than in `Lanes/Testing/` because the core never imports a service.

## Authentication

`Credentials.find` reads the environment once at start and returns what to sign with, in the
SDKs' order (`Imds.chain`):

- static keys: `AWS_ACCESS_KEY_ID`, `AWS_SECRET_ACCESS_KEY` and `AWS_SESSION_TOKEN`;
- else the server's AWS role, from a container's endpoint (ECS, EKS Pod Identity) or the
  instance's metadata service (IMDSv2), unless `AWS_EC2_METADATA_DISABLED` is `true`.

A role's credentials are fetched at once and again before they expire, by a proved machine
(`Refresh.lean`, `Refresh.refresh_in_time`) whose IO only performs (`IO/Credentials.lean`). A
presigned link or form lasts no longer than the credentials it was signed with
(`S3.expiryWithin_le`). This part is client only: tested against fakes of the metadata service
and of a container's endpoint written from AWS's documentation (`LanesTests/S3Imds.lean`), and
model-checked against a model of the metadata service (`LanesTests/S3Refresh.lean`). Profiles, SSO
and STS's `AssumeRole` are not read.
