Independent review of lana-agents/iut PR #41 at cf208904d52f89e972c59f9dd58601587bd6de00

Scope: all 8 changed files (workflow, 4 cache scripts, check_root_imports.sh, validation.sh, README). No Lean files change, so there are no sorry/axiom/statement questions.

## Findings
1. **Shells/trust:** none. No Lean content. No secrets are exposed. `GH_TOKEN` is `github.token`, set only in the publish and dry-run steps.
2. **Permissions:** the workflow default is `contents: read`. Only `lake-cache-publish` has `contents: write`. It runs only on push or `workflow_dispatch` on `refs/heads/main`, after `build` succeeds. PR jobs never write releases or save caches. The dry run uses `cache/restore` only.
3. **Pinning:** I checked that all 3 action SHAs (checkout, cache, lean-action) exist upstream. They are pinned with version comments. No untrusted input reaches a `run:` step. Only `github.sha`, runner paths, and cache outputs are interpolated.
4. **Actions cache not evicted:** main-only save is kept. PR jobs only restore. The `push` trigger is restricted to main. No new job saves to the Actions cache.
5. **Package set:** the pack script includes `.lake/build` of iut plus the 15 lana-agents packages in lake-manifest.json. It excludes mathlib and the 8 packages in mathlib's manifest (plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries, Cli). The `«»` names are stripped correctly and match the `.lake/packages/*` directories. Whole `build` dirs are archived, so `.trace`/`.hash` files are included. The dry run on CI extracted into a different directory (`fresh/`), and `--deps-strict` (no stale dependency module) passed.
6. **Key:** `scripts/lake-cache-key.sh` is the single implementation, used by pack, fetch and verify. The Actions cache key (`hashFiles`) is a separate mechanism, and the two do not need to agree.
7. **Release size:** parts are `split -b 1900M`, which is 1.86 GiB, below the 2 GiB asset limit. The archive is about 1.4 GB. xz integrity is checked on extraction. The manifest is uploaded last, and stale assets are deleted.
8. **Cleanup:** the current tag is excluded. The 2 newest other `lake-cache-*` releases are kept and older ones deleted with `--cleanup-tag`. This is fine. Minor nit, not blocking: `gh` runs inside `while read` loops that read stdin from a pipe. `--yes` is given, so it should not consume stdin, and I did not test this.
9. **Fetch script:** robust (`set -euo pipefail`, curl `-f --retry`, stamp-based idempotence, fallback to the newest release with a warning). The fallback uses the unauthenticated releases API (60 requests/hour per IP), which is acceptable.
10. **mk_all check:** the logic is moved verbatim from `.orchestra/validation.sh` into `scripts/check_root_imports.sh`, and `validation.sh` now calls it. I ran `scripts/check_root_imports.sh Iut Iut4Sec1` locally: both say "No update necessary", and the worktree stays clean (root files restored). CI job `import-order` is green. `scripts/shell_lint.sh --debts` passes. The README is updated consistently.
11. **CI on head cf20890:** build, import-order, changes, lake-cache-dry-run (about 10 min) and lake-cache-verify are all success. lake-cache-publish is skipped, as expected on a PR.
12. **PR body:** accurate for the design. It says "opus" and omits the final commit's details (xz level, `LAKE_CACHE_*` env vars), which is not important. The commit message adds the post-merge verification steps.

## Only verifiable after merge
- The first main run must create release `lake-cache-75955910d30e`. This exercises real `gh release create/upload` with `contents: write` (the repo's workflow token default and org settings must permit it), the cleanup branch, and the strict verify.
- Download speed and the real `curl` path from an agent sandbox. CI used `LAKE_CACHE_LOCAL`, though the verify job on a PR hits the real release API once a release exists.
- `lake-cache-publish` needs the `build` job's Actions cache saved for the same sha. If the build step succeeds but the save fails, publish fails with `fail-on-cache-miss`. This is safe behaviour.

## Expected conflicts with parallel PRs (#35, #37–#40)
This PR touches none of `scripts/debts.txt`, `Iut/Multiradial/ROADMAP.md` or `Iut.lean`. It conflicts with no listed PR on those files. Possible textual conflicts are limited to `README.md` (only if another PR edits the Validation section) and `.github/workflows/lean_action_ci.yml`.

## Summary for the manager (PR description)
Adds a downloadable lake build cache for agents. After a successful main build, CI packs `.lake/build` of iut and the 15 non-Mathlib packages (xz, split below 2 GiB, with traces) and publishes it as the prerelease `lake-cache-<sha256(lake-manifest.json+lean-toolchain)[:12]>`. It keeps the 2 newest other releases. Only the publish job has `contents: write`. `scripts/fetch-lake-cache.sh` runs `lake exe cache get`, downloads and extracts the release with curl (no token), and reports stale modules with `lake build --no-build`. The `mk_all --check` import-order check moves to `scripts/check_root_imports.sh`, which `.orchestra/validation.sh` and a new CI job both call. CI dry-run and verify are green on a fresh checkout. After merge, check that the first main run creates `lake-cache-75955910d30e` and that `lake-cache-verify --strict` passes.

VERDICT: APPROVE cf208904d52f89e972c59f9dd58601587bd6de00
