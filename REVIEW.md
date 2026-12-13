Independent review of lana-agents/iut PR #12 at b50cad954df2f2bb3264194e4732078a960ab58d

Note: `git diff origin/main...FETCH_HEAD` shows extra Lean files only because the local `origin/main` ref is stale. Against the real base (ad998c8, upstream/main) the PR changes one file, `.github/workflows/lean_action_ci.yml`, by +13/-2 lines. I reviewed that diff. I did not run the workflow, and nothing else was built or tested.

- **Build ends itself:** `timeout --signal=TERM --kill-after=3m 300m lake build --wfail`. GNU timeout exits non-zero (124, or 137 after the KILL), so a timeout still fails the job. A lake failure propagates its own status. The command is not piped, so `pipefail` isn't needed. GitHub's default `bash -e` shell applies. GNU timeout also signals its own process group, so the lean children get the TERM.
- **Time limits:** inner timeout 300m plus 3m kill-after is 303m. The step backstop is 310m, above that. The job limit is 350m. That leaves about 40m for setup, the pkill step and the roughly 4.5 GB cache save, all inside GitHub's 360m hard limit.
- **Kill step:** it sits before the save, with `always()` and the same ref and cache-hit condition as the save. Both pkill calls end in `|| true`, and the last command is `sleep 10`, so the step exits 0 and can't spuriously fail the job. `pkill -f 'lake build'` can't match the step's own shell, because the run script lives in a file and its command line doesn't contain that text. `pkill -x lean` matches only exact process names.
- **Unchanged:** the triggers, push only on main, the weekly schedule, the concurrency group, the cache keys and restore-keys, the save-only-on-main condition, and the pinned action SHAs. The diff touches only the Build step and adds the kill step.
- **Description:** it matches the diff. There are no Lean changes, so there are no shell or axiom concerns.

Non-blocking: `pkill -x lean` could also kill an unrelated `lean` process, but a CI runner has none.

VERDICT: APPROVE b50cad954df2f2bb3264194e4732078a960ab58d
