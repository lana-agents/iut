# PR #170 merge resolution

Merged `upstream/main` (incl. #168, #169) into `wp-gap7` with a merge commit.

- Conflicted: `Plans/Phase1Status.md` only (one hunk near the "Conclusion, (i)" heading).
  Kept both sides: main's new "Not a hypothesis, the separate bundle" paragraph (WP-CYCR) and this PR's heading
  "four conjuncts since WP-GAP, #158; five since WP-GAP7, #170".
- Auto-merged without conflict: `Iut.lean`, `Iut/Multiradial/Thm311.lean`, `Plans/MR30Phase1.md`, `scripts/debts.txt`. `Plans/Phase1Closure.md` was not touched by the PR, so it is main's.
- Debts: `scripts/shell_lint.sh --debts` flagged nothing; no counts changed.
- No Lean declarations edited by hand.
