# PR #165 (wp-gap4): merge of origin/main (929a007e, #163)

Merge commit 1ad872ed (no rebase, no force-push).

## Conflicts
Only `Plans/Phase1Status.md` (§6.1 history paragraph) conflicted. Resolution:
- kept main's updated WP-GAPJ sentence ("unchanged (regenerated at edc5c01: …; 32 → 33)"), then this PR's WP-GAP4 paragraph, ending with "expected unchanged (not regenerated at this PR; only the `max` of `Phase1Hyp` rises, 33 → 34)";
- main's §6.2 list of conjuncts now ends "`Thm311iiicLimV` (as of edc5c01)" (the review asked for this).

Auto-merged without conflict: `Plans/MR30Phase1.md`, `scripts/debts.txt` (both sides' comment lines and counts kept), `Plans/Phase1Closure.md` (identical to main).

## Debt counts
`scripts/shell_lint.sh --debts` flagged nothing after the merge, so no count was changed (Phase1Hyp 34, EtThCor219Cyc 58, as in the PR). No Lean files changed.
