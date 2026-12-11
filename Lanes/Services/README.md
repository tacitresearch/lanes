# Services

What a particular vendor needs.
Each service is a folder here, in the same Lake package as the core, with a
README that names its client, its model and its oracle, and says which of two it is:

- **oracle-verified engine (model + real binary oracle)**: a client, a model built from `Lanes/Outside/`, and a differential oracle run against the real open-source server binary (`PostgreSQL`, `SQLite`, `Redis`/`Valkey`).
- **contract-assumed cloud/SaaS (client + assumed contract model)**: a client plus an abstract contract model checked only against an emulator (e.g. Moto for S3) or hand-written traces; theorems hold of the real vendor only as far as the vendor honors the assumed contract (such as S3 read-after-write or Stripe's 24-hour idempotency-key retention).
- **client only**: a client or preset with tests, and no model of its own.

| Service | What it is | Status |
| --- | --- | --- |
| `Lanes/Services/Postgres/` | PostgreSQL's client, and the typed store's driver | oracle-verified engine (real PostgreSQL 16/17/18) |
| `Lanes/Services/Sqlite/` | SQLite, in a file or in memory: its binding, the typed store's SQL and the store | oracle-verified engine (vendored SQLite 3.52.0) |
| `Lanes/Services/Redis/` | Redis and Valkey: a cache, counters, pub/sub and rate limits | oracle-verified engine (real `redis-server` / Valkey) |
| `Lanes/Services/S3/` | S3, for any S3-compatible store: calls, multipart and browser uploads, and AWS role credentials | contract-assumed cloud (Moto emulator; role credentials client only) |
| `Lanes/Services/Oidc/` | Sign-in presets: Google and GitHub | client only |

The rules:

- A service imports the core; the core never imports a service (lint `layering`,
  `LanesCli/Layers.lean`).
- `import Lanes` leaves the services out. A program imports the services it calls
  (`import Lanes.Services.Postgres`), and Lake builds only the modules a program imports, so a
  service it does not use costs it nothing. `import Lanes.Services` imports every service with
  its soundness theorems, but a service with C of its own.
- A protocol (HTTP, Signature Version 4, OAuth and OpenID Connect) and a shape (a store, a
  lifecycle) are core. Universal infrastructure protocols (Postgres, SQLite, S3, Redis, OIDC)
  live here; fast-changing SaaS vendor REST APIs belong in userland or separate packages.
- A service's fake for tests is in its folder (`Lanes/Services/S3/Testing.lean`), and its tests
  are in `LanesTests/` (`LanesTests/Oidc/`, `LanesTests/S3.lean`).
- A service that brings C of its own is a Lake library of its own in this package, which links
  the C, so that only a program importing the service compiles and links it (`LanesSqlite` in
  `lakefile.lean`). `import Lanes.Services` leaves such a service out.
- A service becomes a Lake package of its own only when it brings a large package or needs its
  own release cadence.
