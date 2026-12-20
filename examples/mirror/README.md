# mirror

Files served from an S3 bucket, through what each instance keeps in its memory: a cache of the
files it served last (`Mem.cache`), so a file asked for again makes no call, and a circuit breaker
in front of the bucket (`Mem.breaker`), so that while the bucket does not answer a request is
refused at once rather than held for the call's whole deadline. Both are process memory (`Mem`):
each instance has its own, and a restart empties the cache and closes the breaker. They are two
stores of one memory (`Web.memory`), each operation naming its store (`Web.MemOp`), configured from
the environment at start; the server, `Http.Loopback` and the model check (`Check.Service.ofApp`)
are each given that memory.

Lanes' API docs, <https://tacitresearch.github.io/lanes/Lanes.html>, document each library module this
application uses: search them before writing a helper.

```bash
cd examples/mirror
lake build --wfail    # the application, its proofs, and its tests
lake test             # the proofs built, Loopback and served tests, then the model checks
S3_BUCKET=files AWS_ACCESS_KEY_ID=… AWS_SECRET_ACCESS_KEY=… lake exe mirror 8080
```

## Over HTTP

- `GET /f/<name>`: the bytes of the object `name` in the bucket.
  - A name that is no S3 key (longer than 1024 bytes) is `404`, with no call and the memory as it
    was.
  - From the cache when it holds them (`x-mirror-cache: hit`), with no call.
  - Else, when the breaker lets a call go, from the bucket (`x-mirror-cache: miss`). It is kept in
    the cache for up to 30 s when no larger than `Web.cacheable_bytes` (64 KiB), the cache holding at
    most 64 files (`MIRROR_CACHE_TTL_MS`, `MIRROR_CACHE_FILES`).
  - An object the bucket does not hold is `404`. An object larger than `Web.file_max_bytes` (1 MiB),
    or an error of the bucket's own below `500` (such as `403`), is `502`: the bucket answered, so
    the breaker counts it as an answer. A call it does not answer within `Web.get_ms` (5 s), or
    answers with an error of `500` or above, is `504`.
- After 3 calls in a row the bucket did not answer, a request for a file not in the cache is `503`
  with no call, until 10 s after the last call's deadline (`MIRROR_BREAKER_FAILURES`,
  `MIRROR_BREAKER_OPEN_MS`). Then one call tries
  the bucket, and its answer closes the breaker.
  - Each call the breaker lets go carries its ticket, so a call that went before the breaker opened
    and is answered late changes nothing.
  - A route reads no clock after its call, so the call is reported as ended at its deadline, counted
    from the request's arrival.

## Environment

Read once at start by `setup` (`Mirror/Config.lean`), from the process's environment and `.env`,
where the process wins (`docs/DEPLOY.md`). The library's own variables (`LANES_ORIGIN`,
`LANES_HOST` and the rest) are in `.env.example`, which is what `lake exe mirror --env-example`
prints. The mirror's own:

| Variable | Default | Purpose |
| --- | --- | --- |
| `S3_BUCKET` | required | The bucket the files are read from |
| `S3_REGION` | `us-east-1` | Region for SigV4 signing |
| `S3_HOST` | `s3.us-east-1.amazonaws.com` | The bucket's endpoint host |
| `AWS_ACCESS_KEY_ID` | required | Key ID the bucket is read with |
| `AWS_SECRET_ACCESS_KEY` | required | Its secret |
| `MIRROR_BREAKER_FAILURES` | `3` | Calls in a row the bucket does not answer that open an instance's breaker (1 to 100) |
| `MIRROR_BREAKER_OPEN_MS` | `10000` | How long the breaker stays open after the last call's deadline (1 to 600000) |
| `MIRROR_CACHE_FILES` | `64` | Most files an instance's cache keeps (at most 4096; `0` keeps none) |
| `MIRROR_CACHE_TTL_MS` | `30000` | Lifetime from arrival of the request that fetched the file (at most 3600000) |

The last four configure each instance's memory (`MemConfig`; `memConfig` when none is set): `setup` reads them into `Setup.memory`, and `Serve.app` serves `Web.memory` of it.

## What is proved

`SPEC.md` lists the gated theorems; `lanesReach --app .` fails when it is not this build's.

- `Web.file_not_key`: a name that is no key is no file, with the memory and the bucket untouched.
- `Web.file_cached`: a file in the cache is served from it, with no call.
- `Web.file_refused_while_open`: while the breaker is open, a file not in the cache is refused
  (`Web.shut`), with no call.
- `Web.file_calls_when_allowed`: while it is not, a file not in the cache is read with one call.
- `Web.file_answered`: a file the bucket answers with closes the breaker and is kept in the cache,
  unless it is larger than `Web.cacheable_bytes`.
- `Web.file_refused_by_bucket`: the bucket's refusal is `502`, and closes the breaker.
- `Web.file_unanswered_opens`: the call that makes `failures` in a row the bucket did not answer
  opens the breaker until `open_ms` after its deadline, under every config.
- `memory_bounded`: in every state of the model, on any number of instances, under every config,
  crashes, restarts, unanswered calls and times the clock moves to, each instance's breaker counts fewer failures than its threshold
  and its cache holds at most `capacity` files.

The tests run the router in `Loopback` against a fake of the bucket built from its model
(`Model.Rpc.Server.fake`). They serve it on a port against the test kit's fake S3, whose `503`s
open the breaker and whose too-large objects do not. They model-check it on one instance with three
calls unanswered, and on two instances with a restart, the bucket able to refuse any call. A third
check moves the clock past the cache's time and past the breaker's (`Mirror.ticks`), with a call
unanswered and a restart. In one run a file expires from the cache and, with no restart since, a
request calls the bucket and is served the file from it, and the cache keeps it again. In another
the breaker lets a request try the bucket; in every way that run goes on, at most one call goes
while it tries and at most one request answered meanwhile is answered from the bucket, the rest from
the cache or refused, and in one of them a request that misses the cache is refused. These are
counts; that the request let try is the one that calls is what `Mirror.Web.file_calls_when_allowed` states.
