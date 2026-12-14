# potluck

A sign-up sheet for a potluck with a fixed number of seats: a page lists, live, who comes and
what they bring, and a form signs one more guest up until every seat is taken. It is the
application [`docs/TUTORIAL.md`](../../docs/TUTORIAL.md) builds, step by step, from what
`lanes new` writes. It is a [Lanes](https://github.com/tacitresearch/lanes) application: its
writes are proved never to seat more guests than there are seats, its router is proved to refuse
writes from other origins, and its tests run it in memory, on SQLite and on PostgreSQL.

```bash
# The proofs, the router, the server on each store, and the model check:
lake test
# Serve http://localhost:8080 in memory: the guest list ends with the process.
lake exe potluck --memory 8080
# Serve it on SQLite: the guest list is kept in a file.
DATABASE_URL=sqlite:potluck.db lake exe potluck 8080
```

`lake exe lanes dev` serves it in memory and builds and serves it again when a file changes.
`AGENTS.md` lists the rest of the commands, PostgreSQL among them.

## Settings

`potluck` reads the variables every Lanes binary reads (`LANES_ORIGIN`, `LANES_HOST`,
`DATABASE_URL`, `LANES_LIVE_KEY` and the rest; `docs/DEPLOY.md` in Lanes) and one of its own:

| Variable | Default | What it is |
| --- | --- | --- |
| `POTLUCK_SEATS` | `12` | How many guests can sign up: one more is refused. A whole number from 1 to 1000. Lowered below the guests already signed up, it refuses every sign-up until enough leave: the theorems start from an empty database under one setting. |

`lake exe potluck --env-example` prints them all (`.env.example`); a copy filled in as `.env` is
read beside the process's environment, where the process wins.

## What is proved

`SPEC.md` holds the statement of each theorem, written from the build. In short:

- There are never more guests than seats, whatever runs as SQL (`Potluck.seated_always`) and
  whatever requests reach the router, with crashes and store calls failed or not answered, in a
  setup that runs no task on a timer (`Potluck.seated_served`, of the runs the model check
  searches: `Proofs/Checked.lean`).
- A sign-up while a seat is free stores its guest under their name (`Potluck.signUp_stores`);
  one when every seat is taken is refused (`Potluck.signUp_refused_full`).
- A write from another origin runs no handler (`Potluck.Web.router_enforces_csrf`), a method a
  path does not allow is answered `405` (`Potluck.Web.router_405_on_wrong_method`), and no two
  routes answer one request (`Potluck.Web.router_routesDisjoint`).
- The page shows the guests that are stored, in a region that refreshes live
  (`Potluck.Web.home_shows`).

`TRUST.md` lists the code of this application outside the proofs: none yet.
