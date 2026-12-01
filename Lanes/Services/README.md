# Services

What a particular vendor needs.
Each service is a folder here, in the same Lake package as the core, with a
README that names its client, its model and its oracle, and says which of two it is:

- **checked: model plus oracle**: a client, a model of the service built from a shape of the
  core (`Lanes/Outside/`), and an oracle that checks the model against the real service or an
  emulator (`oracles/README.md`). A service is checked when an application's proof depends on
  how it behaves.
- **client only**: a client with tests, and no model of its own.
- **types only**: a vendor's types and their encodings, before its client. It may still be paired with a
  shape of the core when an application needs it.

| Service | What it is | Status |
| --- | --- | --- |
| `Lanes/Services/Anthropic/` | Anthropic's Messages API: a request streamed, its reply, when to try again | the types and stream checked by oracles; the model checked only against a fake (no key in CI) |
| `Lanes/Services/Postgres/` | PostgreSQL's client, and the typed store's driver | checked: model plus oracle |
| `Lanes/Services/S3/` | S3, for any S3-compatible store: calls, multipart and browser uploads | checked: model plus oracle |
| `Lanes/Services/Aws/` | AWS: SES; role credentials, SQS's calls, CloudFront's signed links | SES checked: model plus oracle; the rest client only |
| `Lanes/Services/Oidc/` | Sign-in presets: Google and GitHub | client only |
| `Lanes/Services/Redis/` | Redis and Valkey: a cache, counters, pub/sub and rate limits | checked: model plus oracle |
| `Lanes/Services/Sqlite/` | SQLite, in a file or in memory: its binding, the typed store's SQL and the store | checked: model plus oracle |
| `Lanes/Services/Stripe/` | Stripe: a PaymentIntent made under an idempotency key, and its webhooks | the client checked by oracles; the model has no recorded run (issue #411) |

The rules:

- A service imports the core; the core never imports a service (lint `layering`,
  `LanesCli/Layers.lean`).
- `import Lanes` leaves the services out. A program imports the services it calls
  (`import Lanes.Services.Postgres`), and Lake builds only the modules a program imports, so a
  service it does not use costs it nothing. `import Lanes.Services` imports every service with
  its soundness theorems, but a service with C of its own.
- A protocol (HTTP, Signature Version 4, OAuth and OpenID Connect) and a shape (a store, a queue,
  a lifecycle) are core. What only one vendor does (S3's multipart uploads, Stripe's statuses) is
  the vendor's service.
- A service's fake for tests is in its folder (`Lanes/Services/S3/Testing.lean`,
  `Lanes/Services/Stripe/Testing.lean`), and its tests are in `Tests/` (`Tests/Aws/`,
  `Tests/Oidc/`, `Tests/S3.lean`, `Tests/Stripe.lean`, `Tests/Anthropic.lean`).
- A service that brings C of its own is a Lake library of its own in this package, which links
  the C, so that only a program importing the service compiles and links it (`LanesSqlite` in
  `lakefile.lean`). `import Lanes.Services` leaves such a service out.
- A service becomes a Lake package of its own only when it brings a large package or needs its
  own release cadence.
