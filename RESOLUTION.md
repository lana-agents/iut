# PR #164 merge of main (#161 WP-DOV)
- Only conflict: `scripts/debts.txt` (EtThCor219Cyc line; main's version + comment kept, PR's 55 line dropped). Iut.lean, Plans/MR30Phase1.md auto-merged (union).
- `shell_lint.sh --debts` flagged EtThCor219Cyc 57 > 56. Extra lines are two docstring mentions of the existing hypothesis (Thm311iiicLim.lean, KummerLevel.lean), no pass-through. Set to 57, with a comment line.
- No Lean declarations changed.
