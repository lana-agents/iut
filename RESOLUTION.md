# PR #40 (mr15-layer-b) merge resolution

Merged `origin/main` (cf8dc5c) into `mr15-layer-b` (was 12d7263); merge commit 8cda83a. No rebase, no force-push.

## Conflicted files
- `Iut/Multiradial/ROADMAP.md`: both sides appended a bullet at the same spot (PR: MR15 Layer B; main: wave 10 track A). Kept both, with the PR's bullet first and main's after it.
- `scripts/debts.txt`: both sides edited the block after `LocalConstKummerAt`.
  - Took main's lines for `LocalConstKummer` (9 -> 21), `LocalConstKummerAt` (4 -> 5), the wave-10-A comment block, `LocalAbsGCConst` (8) and `LocalAbsGCConstAt` (4). The PR did not change those lines. Its side was main's old value.
  - Kept the PR's MR15 comment block and its lines `TempThetaAutLift` (10), `AutLiftsToEnv` (20) and `ThetaAutLift` (5).
  - `FISlim` 68 -> 72 merged cleanly; it is the PR's own change (pass-throughs and a docstring).

## Auto-merged, no conflict
`Iut.lean` (the new imports from main sit alongside the PR's `Env/Genuine` import) and `Plans/MR9Plan.md`.

## Debt counts
- No count was changed by this resolution.
- `scripts/shell_lint.sh --debts` exits 0 on the merged tree, so every count equals the lint's grep.
- `scripts/check_root_imports.sh` passes.
- The PR's own `FISlim` +4 was already justified in the file as pass-throughs and a docstring.
- No Lean declarations were touched.

## CI
See the PR; the Lean Action CI run on 8cda83a is recorded in the PR checks.
