Independent review of lana-agents/iut PR #5 at 7f424aa

## Summary
The change is correct and safe to merge. One operational risk (thin time margin) and some post-merge steps are noted below. They don't block the merge.

## Checks
**Cache key and restore-keys.**
- The key is `lake-<os>-<hash(lake-manifest.json, lean-toolchain)>-<sha>`.
- The restore-keys are the same prefix without the sha, then `lake-<os>-`.
- The last fallback can restore a `.lake` from a different manifest or toolchain. This doesn't make the build wrong, because Lake decides what to rebuild from content/trace hashes, which include the toolchain and dependency revisions. A mismatched cache only costs time and space. The `lean-action` step still runs `lake exe cache get`, so Mathlib oleans are refreshed.
- The sha-suffixed key is unique per commit, so the restore step never hits it on a new commit. That means `cache-hit != 'true'` is true on essentially every run, and every run saves a new ~4.5 GB cache. That fits the "continue from the latest save" design.
- Cost: with the 10 GB repo cache quota, each save evicts older caches (LRU). This is harmless but churns. A concurrency group would help if many pushes land close together.

**Enforcement is unchanged.**
- The old workflow was `lean-action` with `build-args: --wfail` and defaults otherwise.
- `lakefile.toml` has no lintDriver or testDriver (no lint or test content, no Test/Lint files). So `lean-action`'s auto-detected lint and test steps had nothing to run, and disabling them drops no check.
- The new step is `lake build --wfail`, which is the same command with the same default targets (Iut, Iut4Sec1, Challenge, Solution). A Lean error or a warning under `--wfail` gives a non-zero exit, so the Build step fails and the job is red.

**`if: always()` on the save step.**
- It only decides whether the cache is saved. It does not change the job result.
- A failed, timed-out or cancelled Build step leaves the job conclusion failure or cancelled. Only the Save step itself runs regardless.
- The step-level `timeout-minutes: 320` marks the step failed, so the job is red. The job-level 350 leaves ~30 min for the save, which took ~1 to 2 min in the logs.
- One residual risk: if a cancelled or timed-out build is killed mid-compile, a partially written `.lake` is saved. Lake writes traces after outputs and re-checks them on the next run, and the passing runs were built on top of exactly such a cache. I see no correctness problem.

**The passing run built everything.**
- Run 48868166863 (pull_request) and run 48868157159 (push) both restored a cache from a previous run, ran `lake build --wfail`, and logged `Build completed successfully (12496 jobs).` The log has no `error:` lines.
- Both runs saved the cache afterwards: "Cache saved with key …-816b861a… (4.5 GB)" for the PR run, and "…-7f424aac…" for the push run.
- The build was `[12494/12496] … Iut.Reconstruction.Cusp.RouteBTate` then `[12495/12496] Built Iut`. 12496 jobs is more than the 12382 reported in the PR description, which is consistent with commits added since.

## Risks / things to note
1. **Thin margin.** In the PR run the Build step took ~318 min, against a 320 min step limit. It passed only just, although it started from a partial cache. The push run took 258 min. Another step timeout is plausible until a fully built cache exists. The design handles this, because each timed-out run saves progress and the next one continues, but several runs may be needed. After one fully green run, runs should be fast.
2. **Cache scope and eviction.** Caches are per-branch and are evicted after 7 days without access. `main` can't read the PR branch's cache. Pull requests can read `main`'s cache, so a warm `main` cache helps all future PRs. If `main` goes a week without a run, the cache expires and the warm-up repeats.

## After merging (manager actions)
- Trigger `main` runs right away: the push from the merge, then `workflow_dispatch` (or an empty commit) once it finishes or times out. Expect one or two red timed-out runs on `main` before the first green one. This is expected, not a regression.
- Avoid several concurrent runs of the same ref at the same time, since they would race to warm the cache. Consider adding a `concurrency` group in a follow-up.
- Make sure `main` is built at least once every ~6 days, for example with a scheduled workflow, so the cache doesn't expire.
- Optional follow-up: pin `actions/cache` and `lean-action` to specific versions, and bump the Node 20 actions (a deprecation warning is shown in the log).

VERDICT: APPROVE 7f424aac8e2ad1741c48544cb5b6c81aabaf230e
