# Resolution of PR #47 (wp-c-global-data) merge with main

Merge commit ad6536a (merge of upstream/main into 6461a1d; no rebase, no force-push).

## Conflicted files
- `scripts/debts.txt` only. Both sides appended after the `Phase1StripHyp` line: HEAD added the WP-C comment block
  (hDGC 348->356, hEl 37->44; wording "hold BY CONSTRUCTION" kept), main added `GkHomRankAt`, `DeltaHomRankEt`,
  the WP-S comment block and `AbsTopIIICor110h`. Resolution: union of both (conflict markers removed, nothing dropped).

## Auto-merged without conflict
`Iut.lean` (all imports from both sides), `Iut/Multiradial/ROADMAP.md`, `Plans/MR30Phase1.md`,
`scripts/shell_lint_allowlist.txt`.

## Checks
- `scripts/shell_lint.sh --debts`: passes (exit 0) after the merge, nothing flagged, so **no debt counts changed**.
- `scripts/check_root_imports.sh`: passes ("No update necessary").
- Pushed `scripts/debts.txt` contains no "are unconditional".
- No Lean declarations touched.
