# PR #55 (wp-b0b-theta-class) — merge of upstream/main (7d3c155)

Merge commit 9ba8b55 (no rebase, no force-push).

## Files that conflicted
Only `scripts/debts.txt` (two hunks). `Iut.lean`, `Plans/MR30Phase1.md`, the allowlist and the workflow merged automatically.

1. FISlim line: main's version (adds the "NOT a published statement … reduced to TempSlimPiX + PiYFIOpen" wording) kept; the PR side differed only by lacking that text. Count set in step below.
2. Comment appendix at the end: union — the PR's WP-B0a/B0b comment block, then main's WP-H2a / MR13 comments and the new `TempSlimPiX`, `PiYFIOpen` debt lines.

No Lean declaration was changed.

## Debt counts (`scripts/shell_lint.sh --debts`)
Only `FISlim` was flagged: 84 occurrences > recorded 78. Changed `FISlim 78 -> 84` (72 base + 6 from main's MR13 FISlimReduction.lean statements/docstrings + 6 from this PR line: the `hPY : Envelope.FISlim …` hypothesis pass-throughs in `MonoTheta/GenuineRigidity.lean` and docstrings). All extras are pass-throughs or documentation of the existing named hypothesis, no new consumers. An explanatory comment was appended to debts.txt.

## Checks
`shell_lint.sh --debts`, `shell_lint.sh --ratchet`, `check_root_imports.sh`: all exit 0 locally. CI status on the new head: see below / PR.
