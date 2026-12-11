# counter

```bash
lake build --wfail
lake test
LANES_POSTGRES=127.0.0.1:5432 lake test
lake exe check find
lake exe counter --memory 8080
DATABASE_URL=sqlite:app.db lake exe counter 8080
PGHOST=... PGUSER=... PGDATABASE=... lake exe counter 8080
```

Run `lake build --wfail && lake test && lake exe lanes lint` before finishing.
