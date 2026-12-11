# Lanes

```bash
lake build --wfail
lake test
scripts/with-postgres lake test
lake exe lanesCheck
lake exe lanes lint
lake exe lanes lint --fix
lake exe lanesReach --app examples/<name>
lake exe lanesReach --names
```

Run `lake build --wfail`, `lake test`, `lake exe lanes lint`, and `lake exe lanesReach` (`--names`, plus `--app` on changed examples) before finishing. Never edit `.lake/build` in place.
