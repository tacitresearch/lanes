module

public import Lanes.Data.Declare
public import Lanes.Data.Enum
public import Lanes.Data.Mem
public import Lanes.Data.Mem.Breaker
public import Lanes.Data.Mem.Cache
public import Lanes.Data.Rpc
public import Lanes.Data.Sample
public import Lanes.Data.Secret
public import Lanes.Data.Time
public import Lanes.Db.AppWrites
public import Lanes.Db.Basic
public import Lanes.Db.CallFlow
public import Lanes.Db.Columns
public import Lanes.Db.Counts
public import Lanes.Db.DbM
public import Lanes.Db.Ddl
public import Lanes.Db.Footprint
public import Lanes.Db.Invariant
public import Lanes.Db.Jobs
public import Lanes.Db.Lease
public import Lanes.Db.Live
public import Lanes.Db.Memory
public import Lanes.Db.Migration
public import Lanes.Db.MigrationText
public import Lanes.Db.Idempotency
public import Lanes.Db.Prune
public import Lanes.Db.Workflow
public import Lanes.Db.Query
public import Lanes.Db.Retry
public import Lanes.Db.Store
public import Lanes.Db.TableMap
public import Lanes.Db.Version
public import Lanes.Lib.Crypto.Certificate
public import Lanes.Lib.Crypto.Hkdf
public import Lanes.Lib.Crypto.Hmac
public import Lanes.Lib.Crypto.Md5
public import Lanes.Lib.Crypto.Native
public import Lanes.Lib.Crypto.Pbkdf2
public import Lanes.Lib.Crypto.PublicKey
public import Lanes.Lib.Crypto.Random
public import Lanes.Lib.Crypto.Sha256
public import Lanes.Lib.Crypto.Sha512
public import Lanes.Lib.Crypto.Verify
public import Lanes.Lib.Encoding.Base32
public import Lanes.Lib.Encoding.Base64
public import Lanes.Lib.Encoding.Csv
public import Lanes.Lib.Encoding.Digits
public import Lanes.Lib.Encoding.Json
public import Lanes.Lib.Encoding.Utf8
public import Lanes.Lib.Dotenv
public import Lanes.Lib.Environment
public import Lanes.Lib.Log
public import Lanes.Lib.Metrics
public import Lanes.Lib.Net.Channel
public import Lanes.Lib.Net.Deadline
public import Lanes.Lib.Net.Dial
public import Lanes.Lib.Net.Ip
public import Lanes.Lib.Net.Tls
public import Lanes.Lib.Net.IO.Channel
public import Lanes.Lib.Net.IO.Deadline
public import Lanes.Lib.Net.IO.Hint
public import Lanes.Lib.Net.IO.Loop
public import Lanes.Lib.Net.IO.Tls
public import Lanes.Lib.Net.IO.Transport
public import Lanes.Lib.Net.Percent
public import Lanes.Lib.Net.Url
public import Lanes.Lib.Pool
public import Lanes.Lib.RateLimit
public import Lanes.Lib.RateLimit.Table
public import Lanes.Lib.Time.Civil
public import Lanes.Lib.Time.Format
public import Lanes.Lib.Time.IO.Clock
public import Lanes.Lib.TimerQueue
public import Lanes.Runtime.IO.Environment
public import Lanes.Runtime.IO.Log
public import Lanes.Runtime.IO.Signal
public import Lanes.Web.Auth.Callback
public import Lanes.Web.Auth.IdToken
public import Lanes.Web.Auth.Jose
public import Lanes.Web.Auth.Login
public import Lanes.Web.Auth.OAuth
public import Lanes.Web.Auth.Password
public import Lanes.Web.Auth.Refresh
public import Lanes.Web.Auth.Rows
public import Lanes.Web.Auth.Scheme
public import Lanes.Web.Auth.Token
public import Lanes.Web.Auth.Totp
public import Lanes.Web.Html.Basic
public import Lanes.Web.Html.Form
public import Lanes.Web.Html.Htmx
public import Lanes.Web.Html.Syntax
public import Lanes.Web.Http.Basic
public import Lanes.Web.Http.Client
public import Lanes.Web.Http.ClientPool
public import Lanes.Web.Http.Conn
public import Lanes.Web.Http.Cookie
public import Lanes.Web.Http.Cors
public import Lanes.Web.Http.Router
public import Lanes.Web.Http.Flash
public import Lanes.Web.Http.SealedCookie
public import Lanes.Web.Http.Gate
public import Lanes.Web.Http.MediaType
public import Lanes.Web.Http.Multipart
public import Lanes.Web.Http.Negotiate
public import Lanes.Runtime.LoopPlace
public import Lanes.Runtime.Offload
public import Lanes.Runtime.IO.Socket
public import Lanes.Db.LiveCodec
public import Lanes.Db.CountsMetrics
public import Lanes.Db.Backend
public import Lanes.Db.IO.Backend
public import Lanes.Db.IO.Counts
public import Lanes.Db.IO.Memory
public import Lanes.Db.IO.Prune
public import Lanes.Web.Http.Ops
public import Lanes.Web.Http.Proxy
public import Lanes.Web.Http.ReadRequest
public import Lanes.Web.Http.Route
public import Lanes.Web.Http.Shutdown
public import Lanes.Web.Http.SigV4
public import Lanes.Web.Http.Sse
public import Lanes.Web.Http.Static
public import Lanes.Web.Http.Stream
public import Lanes.Web.Http.Streaming
public import Lanes.Web.Http.TrustedProxy
public import Lanes.Web.Http.WsTopic
public import Lanes.Web.Http.Waiting
public import Lanes.Web.Http.Wire
public import Lanes.Web.Http.WireSpec
public import Lanes.Web.CoresTypes
public import Lanes.Web.IO.App
public import Lanes.Web.IO.Client
public import Lanes.Web.IO.Cores
public import Lanes.Web.IO.Jobs
public import Lanes.Web.IO.Mail
public import Lanes.Web.IO.Ops
public import Lanes.Web.IO.Router
public import Lanes.Web.IO.SigV4
public import Lanes.Web.IO.SignIn
public import Lanes.Web.LiveState
public import Lanes.Web.Mail
public import Lanes.Web.ServerConfig

/-!
# Lanes

The production API, `import Lanes` (`LanesLib` + `LanesDb` + `LanesWeb`): everything a serving
binary needs, with zero model-checker (`Lanes.Check`), specification/outside model (`Lanes.Model`,
`Lanes.Outside`), soundness/proof (`Lanes.Proof`, `Lanes.Proofs`), or test-kit (`Lanes.Testing`)
code. Services (`Lanes.Services.<Name>`) are imported opt-in.

These pages are published at <https://tacitresearch.github.io/lanes/Lanes.html>, rebuilt from
`main` (for copyable task idioms, see `docs/COOKBOOK.md`).
**Before writing a helper, search the API docs**: the search box finds a declaration by name, and
each module listed below opens with what it gives, when to use it, and what it replaces. A helper the library
has is proved or tested once; a copy in an application is neither.

## Where to look

- Row types, enums, JSON and tables: `lanes_data` (`Lanes.Data.Declare`, `docs/SCHEMA.md`),
  `Lanes.Db.Columns`, `Lanes.Lib.Encoding.Json`.
- Queries and transactions (`DbM`, `QueryM`, `TxnM`, lifts, `both`, `freshId`):
  `Lanes.Db.DbMCore`; a table's reads and writes (`TableRef.get`, `scanWhere`, `upsert`, ...):
  `Lanes.Db.DbM`.
- Migrations: `Lanes.Db.Migration`. Acting once per request (`Idempotency-Key`):
  `Lanes.Db.Idempotency`. Work after a commit (outbox, schedules, workers): `Lanes.Db.Jobs`,
  `Lanes.Db.AppWrites` (`App.Writes`, `App.Worker`).
- Routes and links: `Lanes.Web.Http.Route` (`docs/ROUTES.md`). The router, endpoints, sub-routers
  and their policies: `Lanes.Web.Http.Router`, `Lanes.Web.Http.Router.Endpoint`,
  `Lanes.Web.Http.Router.Policy`. What a cache may keep of a route's answers (`RoutePolicy.cache`,
  `Freshness`, `Cache-Control`, ETag, `304`): `Lanes.Web.Http.Cache`, `Lanes.Web.Http.Router.Cache`.
- Handlers and live pages (`HandlerM`, `HandlerM.live`, `<Live>`):
  `Lanes.Web.Http.Router.RouteM` (`docs/LIVE.md`).
- Views: `Lanes.Web.Html.Syntax`, `Lanes.Web.Html.Basic`; htmx answers (`Response.view`,
  `Response.redirectFor`): `Lanes.Web.Html.Htmx`. Forms and their CSRF field:
  `Lanes.Web.Html.Form` (`docs/FORMS.md`).
- Cookies: `Lanes.Web.Http.Cookie`; a cookie carrying a sealed value (a session, a preference):
  `Lanes.Web.Http.SealedCookie`; flash messages: `Lanes.Web.Http.Flash`; signed and sealed
  tokens (`Auth.Box`): `Lanes.Web.Auth.Token`; sessions and failed log-ins as rows:
  `Lanes.Web.Auth.Rows`; password hashes: `Lanes.Web.Auth.Password`; sign-in with OAuth or
  OpenID Connect: `Lanes.Web.Auth.OAuth`, `Lanes.Web.Auth.Callback`.
- Settings from the environment: `Lanes.Lib.Environment`, `Lanes.Runtime.IO.Environment`,
  `Lanes.Lib.Dotenv`; secrets: `Lanes.Data.Secret`. Running the binary (`App.Config`,
  `App.run`): `Lanes.Web.IO.App`.
- Calls to other services: `Lanes.Web.Http.Client`, `Lanes.Web.IO.Client`; email outbox and
  transports: `Lanes.Web.Mail`, `Lanes.Web.IO.Mail`; time: `Lanes.Lib.Time.Civil`,
  `Lanes.Lib.Time.Format`.
- The router with no socket, for tests and proofs (`import Lanes`):
  `Lanes.Web.Http.Router.Loopback`. Tests, `import Lanes.Testing`: `Lanes.Testing`, whose
  `Lanes.Testing.Http` runs requests on a `Loopback` in order (`Loopback.session`). The
  PostgreSQL a test runs against: `Lanes.Services.Postgres.Testing`.
- Proofs, `import Lanes.Proofs`: the `db_wp` tactic (`Lanes.Db.DbMSound`) and its simp set
  (`Lanes.Proof.DbSimp`), and the soundness theorems of each module, in its `…Sound` module.
-/
