# Resolution of the PR #7 merge conflict (wave1-t9-envf)

Merged `origin/main` (717635d) into `wave1-t9-envf` (4de265f) as merge commit 5520bab. No rebase, no force-push.

## Conflicted files
Only one file conflicted: `Iut.lean`, in the import list.
- PR side added `import Iut.Multiradial.MonoTheta.Env`.
- main side added `import Iut.Multiradial.LogLink.Local` (from #8/#9).
- Resolution: keep both, in alphabetical order (`LogLink.Local`, then `MonoTheta.Env`), directly before `Iut.Multiradial.PrimeStrip.Arc`.

## Auto-merged without conflict
`scripts/shell_lint_allowlist.txt` and the other main-side files (CI workflow, `PrimeStrip/*`, `Frobenioid/Tempered/*`, etc.) merged cleanly. The PR's 16 allowlist lines are unchanged. No Lean declarations were changed.

## Verification
- Local `lake build Iut.Multiradial.MonoTheta.Env Iut.HodgeTheater.TempEnv` did not finish in the sandbox time limit, so it was killed. There is no local build result.
- `scripts/shell_lint.sh --ratchet` could not run locally (it needs the built `Iut.olean`).
- Both checks rely on PR CI.
