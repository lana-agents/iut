Independent review of lana-agents/iut PR #20 at 8d19443ed99db2a12b7f51be14fbccfcd43fe17b

Scope: `git diff upstream/main FETCH_HEAD` (the PR is a single commit on top of main b832742; `origin/main` in the fork is stale, so the `origin/main...FETCH_HEAD` diff is huge and not the PR's real content). The real diff is 1 file, 1 line: `scripts/debts.txt`, `PivCountable 29 -> 35`.

Findings:
- No Lean files changed, so there is no `sorry`, `axiom` or `native_decide`, and no statement or build risk.
- `bash scripts/shell_lint.sh --debts` passes at the PR head ("named debts checked against scripts/debts.txt").
- The 6 occurrences beyond the old 29 all come from PR #14 (`Iut/Multiradial/PrimeStrip/PivBad.lean`, +232 lines): docstring mentions at lines 10, 14, 38, 198 and 203, plus line 222. Line 222 is the conclusion (`... : PivCountable D v := ...`) of `pivCountable_of_cofinal`. That theorem is a reduction that proves `PivCountable` from a cofinal sequence of pointed tempered objects, so it does not take `PivCountable` as a hypothesis. `git grep -w PivCountable` shows no new hypothesis occurrence. The only hypothesis occurrences are the existing pass-throughs (`hc : ... PivCountable D v` in ArcCor53, ArcRigid, Cor53Bij, OrbitIsoRecon, VdashRes and MonoAn), none of them in PivBad.
- The bump of 6 matches the diff exactly. The count is a line count that includes comments, so it does not mean 6 new debts. The PR only syncs the ratchet with merged #14, which landed after #15.
- Not checked: the PR description text, because my token cannot read it. The change itself is minimal and correct.

VERDICT: APPROVE 8d19443ed99db2a12b7f51be14fbccfcd43fe17b
