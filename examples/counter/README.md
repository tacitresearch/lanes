# counter

A count that a page shows live and a button adds one to, up to a limit. It is a
[Lanes](https://github.com/tacitresearch/lanes) application: its writes are proved to keep the
count within the limit, its router is proved to refuse writes from other origins, and its tests
run it in `Loopback` and on an in-memory server.

Lanes' API docs, <https://tacitresearch.github.io/lanes/Lanes.html>, document each library module
this application uses: search them before writing a helper.

```bash
# The proofs, the router, the server in memory, and the model check
lake test
# Serve http://127.0.0.1:8080 in memory: the count ends with the process.
lake exe counter --memory 8080
# Serve it on SQLite: the count is kept in a file.
DATABASE_URL=sqlite:counter.db lake exe counter 8080
```

Open it at `http://127.0.0.1:8080`, the origin it prints: it refuses a write from any other origin,
`http://localhost:8080` among them, unless `LANES_ORIGIN` names that one.
`lake exe lanes dev` serves it in memory and builds and serves it again when a file changes.
Use `lake exe lanes dev --configured-store` to use the configured database. Keep SQLite files
outside the watched tree. Changes to the root `.env` restart the server.
`AGENTS.md` lists the rest of the commands, PostgreSQL among them.

## Settings

`counter` reads the variables every Lanes binary reads (`LANES_ORIGIN`, `LANES_HOST`,
`DATABASE_URL`, `LANES_LIVE_KEY` and the rest; `docs/DEPLOY.md` in Lanes) and one of its own:

| Variable | Default | What it is |
| --- | --- | --- |
| `COUNTER_LIMIT` | `1000` | The most the count reaches: an increment at it is refused. A whole number below 2^63. Lowered below a count already stored, it leaves that count above it and refuses every increment: the theorems start from an empty database under one limit. |

`lake exe counter --env-example` prints them all (`.env.example`); a copy filled in as `.env` is
read beside the process's environment, where the process wins.

## What is proved

`SPEC.md` holds the statement of each theorem, written from the build. In short:

- The count never passes the limit, whatever runs as SQL (`Counter.within_always`) and
  whatever requests reach the router, with crashes and store calls failed or not answered, in a
  setup that runs no task on a timer (`Counter.within_served`, of the runs the model check
  searches: `Proofs/Checked.lean`).
- An increment below the limit adds one and changes nothing else
  (`Counter.increment_adds_one`); one at the limit is refused (`Counter.increment_refused_at_limit`).
- A write from another origin runs no handler (`Counter.Web.router_enforces_csrf`), a method a
  path does not allow is answered `405` (`Counter.Web.router_405_on_wrong_method`), and no two
  routes answer one request (`Counter.Web.router_routesDisjoint`).
- The page shows the count that is stored, in a region that refreshes live
  (`Counter.Web.home_shows`).

`TRUST.md` lists the code of this application outside the proofs: none yet.
