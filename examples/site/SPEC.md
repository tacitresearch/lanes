# What is proved of `site`

The receipt of this application, written from its built modules by
`lake exe lanesReach --app <dir> --receipt --write`. Do not edit it: `lake exe lanesReach --app <dir>`
fails when it is not what that command writes.

It does not show the models of outside services the theorems are about, the IO the application
gives its routes and workers, or what is only model-checked or tested.

## 1. Writes: `App.Spec` and its commands
- No `App.Spec` is reached from `main`.
- Nothing writes to the store outside an `App.Spec`.

Commands (the top-level write transactions):
- No reached definition of the application is a write transaction.

## 2. Migrations that change rows (run at start, outside `App.Spec`)
- No reached definition changes or drops rows in a migration.

## 3. Routes
- `Site.Web.exportRouter` (`Site/Web.lean`)
  - GET `/` (`home`): no login required
  - GET `/about` (`about`): no login required
  - GET `/posts/:any` (`post`): no login required
  - GET `/style.css` (`assets`): no login required
  - Auth scheme in `Site.Web.exportRouter`: none (no request is logged in)
- `Site.Web.router` (`Site/Web.lean`)
  - GET `/` (`home`): no login required
  - GET `/about` (`about`): no login required
  - GET `/posts/:any` (`post`): no login required
  - POST `/theme` (`theme`): no login required
  - GET `/style.css` (`assets`): no login required
  - Auth scheme in `Site.Web.subRouter`: none (no request is logged in)

## 4. Gated theorems (statements, without proofs)
- `Site.Web.prefs_roundtrip`: Encrypting `SessionPrefs` with `boxPrefs` and decrypting with `unboxPrefs?` before expiry …
  ```lean
  ∀ (keys : Lanes.Auth.Keys) (now_s : Nat) (prefs : Site.Web.SessionPrefs),
    Eq (Site.Web.unboxPrefs? keys now_s (Site.Web.boxPrefs keys now_s prefs)) (Option.some prefs)
  ```
- `Site.Web.router_routesDisjoint`: No two routes of the site answer one request or share a name, and its sub-router's name is …
  ```lean
  ∀ (keys : Lanes.Auth.Keys) (origin : String),
    Eq (Lanes.Http.Router.routesDisjoint (Site.Web.router keys origin)) Bool.true
  ```
- `Site.Web.exportRouter_routesDisjoint`: The static host's router passes the same check, so `--export` does not fail for two of its …
  ```lean
  Eq (Lanes.Http.Router.routesDisjoint Site.Web.exportRouter) Bool.true
  ```
- `Site.Web.router_enforces_csrf`: Every state-changing request failing `sameOrigin origin` is answered immediately without …
  ```lean
  ∀ (keys : Lanes.Auth.Keys) (origin : String) (req : Lanes.Http.Request),
    Eq req.method.isMutating Bool.true →
      Eq (req.sameOrigin origin) Bool.false →
        Eq (Lanes.Db.Workflow.Of.isDone (Lanes.Http.Router.decide (Site.Web.router keys origin) req))
          Bool.true
  ```
- `Site.Web.home_renders`: Running `GET /` in `Loopback.ofUnit` with a valid encrypted preference cookie answers `200` and …
  ```lean
  ∀ (keys : Lanes.Auth.Keys) (origin : String) (req : Lanes.Http.Request)
    (prefs : Site.Web.SessionPrefs),
    Eq req.method Lanes.Http.Method.get →
      Eq req.path List.nil →
        Eq req.query List.nil →
          Eq req.arrived_ms 0 →
            (have lb := Lanes.Http.Loopback.ofUnit (Site.Web.router keys origin);
              Eq
                ((Lanes.Http.Router.prepareRequest
                      { method := req.method, path := req.path, query := req.query,
                        headers := req.headers, body := req.body, arrived_ms := lb.now_ms Empty Empty,
                        peerAddr := req.peerAddr, parsedMultipart := req.parsedMultipart }).cookie?
                  Site.Web.prefsCookieName)
                (Option.some
                  (Site.Web.boxPrefs keys (instHDiv.hDiv (lb.now_ms Empty Empty) 1000) prefs))) →
              have lb := Lanes.Http.Loopback.ofUnit (Site.Web.router keys origin);
              And (Eq (lb.send req).snd.status 200)
                (Eq (lb.send req).snd.body (Site.Web.HomePage prefs).document.toUTF8)
  ```

## 5. The application's propositions those statements name
- None.

## 6. Unproved library code `main` reaches (sections of Lanes' `TRUST.md`)
- The C
- TLS
- Authenticated encryption
- The server on loops
- Serving with a store
- Live routes served
- The store in memory
- The worker of a jobs table
- A hint to wake one waiter
- What the server tells its operators
- A deadline, resolver, and connection pool on network work
- Waiting for a stop signal
- Wall clock and randomness
- Writing log lines
- Reading the environment
- The HTTP wire format
- The template macro
- Unproved runtime and PostgreSQL state-machine modules
