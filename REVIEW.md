# Delta review 2 of PR #47 (WP-C), head 89ad548655b6a879704b7574c55d1751f5f83e18

## Summary for the manager

Everything from the previous delta review is still done, with one exception.
The leftover comment in `scripts/debts.txt` has not been reworded, so the PR needs one more fix.

- **Merge of main:** correct. `89ad548` is a merge of `3589bab` and main (`1526b22`).
  Against its first parent, the only changes outside `references/` are main's:
  WP-A1 (LogShell), WP-H1 (DHT, Pull), `Plans/MR30Phase1.md`, `ROADMAP.md` and the
  debts counters. Both sides are kept in `scripts/debts.txt`, `Plans/MR30Phase1.md` and
  `Iut.lean`: the WP-C `Global/*` imports and the main imports are both there.
  The debts merge arithmetic is hDGC 356+4 = 360 and hEl 44+4 = 48. The merge adds those
  counts and a "Merge with main" comment line.
- **Checks:** `scripts/shell_lint.sh --debts` passes (rc 0) and `scripts/check_root_imports.sh`
  passes (rc 0). CI on 89ad548 is green: build and import-order pass, and the changes job
  passes. The lake-cache jobs are skipped.
- **Not fixed:** `git diff 3589bab 89ad548 -- scripts/debts.txt` contains no reworded line.
  `scripts/debts.txt:209` still reads
  `# Mmod.proj_map, MMOD_eq and Mmod.nonInterference are unconditional.`
  It is identical to its text at `3589bab`. The merge commit message says the comment was
  reworded, but the content was not changed. The docstrings in `Global/Mod.lean` and
  `Global/NumberField.lean` say "by construction ... not a proof of the coricity", so this
  comment contradicts them.
- **Fix needed:** reword line 209, for example "Mmod.proj_map, MMOD_eq and Mmod.nonInterference
  hold by construction (no hypotheses; they are not proofs of the coricity of IUT I Ex. 5.1 (v) /
  IUT III Thm 3.11 (iii)(d))." Only comment text changes, so the debts counts are unaffected.

VERDICT: CHANGES NEEDED
