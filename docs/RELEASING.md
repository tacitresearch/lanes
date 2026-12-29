# Releasing

How Lanes is versioned and released. A release's notes say what changed for users: the net
change since the last release, written when the release is cut, not entry by entry.

## Versions

Lanes follows [Semantic Versioning](https://semver.org/). While it is 0.x, a minor release
(0.1.0 to 0.2.0) may break the API, and a patch release (0.1.0 to 0.1.1) only fixes: no
declaration is removed, renamed or given another type. From 1.0.0 on, only a major release
breaks a stable module (Stability, below).

A release is a tag `vX.Y.Z` on `main`, at a commit whose `version` in `lakefile.lean` is
`X.Y.Z`. Reservoir, Lean's package index, reads the tags and the version from the repository.
`lake exe lanes new` makes an app that requires the release tag of the checkout it runs from,
or that checkout's commit when no tag is at it, unless it is given `--rev`. When run from an
untagged commit, a new app is pinned to that commit, and its lakefile says so. It warns when the
commit is on no branch of a remote, where nobody else can fetch it, and when the checkout has
changes not committed, which the app does not get. This is how a first application is made
(the README's Quick start): from a clone of Lanes, with no project of one's own to run it from.

## Toolchain

Each release names, in its notes, the Lean toolchain it targets (the contents
of `lean-toolchain`); Lanes requires no other package. A toolchain bump is a pull request of its
own, with nothing else in it but what the bump needs.

## Deprecation

A public declaration of a stable module that is renamed or removed is kept for one minor release
with `@[deprecated new_name (since := "X.Y.Z")]`, or `@[deprecated (since := "X.Y.Z")]` when
nothing replaces it, and removed in the minor release after. A patch release deprecates nothing.

## Stability

Until 1.0.0 every module is experimental: it may change or go in any minor release, without
deprecation, and the deprecation rule above applies to no module yet.

Tagging 1.0.0 names the stable modules. From then, a module is stable when its `/-! -/` header
has the line `Stability: stable`, and its changes follow the deprecation rule; a module without
the line stays experimental. `lanes lint` does not check this yet.

## Checklist

1. Check that `lake exe lanes lint` and `lake exe lanesReach --names` pass with zero findings,
   and that every open issue labelled `known-limit` is fixed or named in the notes.
2. Write the release's notes: the net change since the last tag, from the pull requests merged
   since (`git log --merges vPREV..HEAD`, each with its description). Something added and taken
   out again between releases is not in them. Keep them short: one line per change a user
   notices, breaking changes first, and the toolchain line.
3. Set `version` in `lakefile.lean` to `X.Y.Z` and `Lanes.Cli.New.defaultRev` in
   `LanesCli/New.lean` to `vX.Y.Z` in the same pull request. Update the status and pins in
   `README.md` and `docs/TUTORIAL.md`. CI checks these together on every pull request.
   Run `python3 scripts/release_version.py vX.Y.Z` to check the proposed tag too.
4. Run the benchmark on the runner machine (`.github/workflows/bench.yml`, `bench/README.md`) and
   compare it with the last release; say a regression in the notes.
5. Merge the pull request through the merge queue. Tag the merge commit on `main`, signed
   (`git tag -s vX.Y.Z -m "Lanes X.Y.Z"`) or annotated (`git tag -a`), and push the tag.
6. Make a GitHub Release from the tag with those notes:
   `gh release create vX.Y.Z --verify-tag --latest=false --title "Lanes X.Y.Z" --notes-file <notes>`.
   The tag push checks the versions and waits up to five minutes for publication. If it times out,
   publish the release and rerun the failed check.
7. Check that `.github/workflows/release.yml` succeeds on both platforms (Linux and macOS):
   publishing the GitHub Release triggers it to build the public libraries and `lanes`
   CLI and upload platform-specific Lake build archives (`lanes-<target>.tar.gz`) via
   `lake upload`. With `preferReleaseBuild := true` in `lakefile.lean`, downstream apps requiring
   the release tag download the matching archive automatically (re-run the workflow via
   `workflow_dispatch` with the tag if an upload fails). The workflow checks the tag again
   before building, installs both downloads on their respective platforms and checks the default
   dependency of a new app. To check existing archives without uploading, run
   `gh workflow run release.yml -f tag=vX.Y.Z -f verify_only=true`.
   Once both pass, run `gh release edit vX.Y.Z --latest` to switch the default installer.
8. Within a day, check that Reservoir lists `X.Y.Z` and that its build of it passed; if not,
   find out why before announcing the release.
