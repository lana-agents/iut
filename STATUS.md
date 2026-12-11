# IUT III Thm 3.11 (MR30) — status refresh, 2026-12-11

**Preliminary version.** Four survey passes are still running: iut MR0–MR11, iut MR12–MR30, the dependency repos, and the shell list. This file will be replaced by the full report. It will have the per-milestone table, the shell list, the critical path and the next wave.

## Facts established so far
- iut `upstream/main` = `a6f2bed` (2026-12-06). There are 358 commits since 2026-10-16. `Iut/` now has ~232 k lines of Lean; the roadmap counted ~84 k.
- Commits by milestone tag since 2026-10-16:
  - MR9: 120
  - MR18: 38
  - MR14: 27
  - MR17 and MR19: 22 each
  - MR15 and MR21: 15 each
  - MR8: 14
  - MR20: 11
  - MR10 and MR22: 10 each
  - MR13: 6
  - MR11: 3
  - MR3 and MR16: 1 each
  - none for the other milestones
- Shell-lint allowlist (`scripts/shell_lint_allowlist.txt`) entries by tag:

  | tag | entries |
  |---|---|
  | `shell` | 32 |
  | `statement` | 60 |
  | `def` | 1053 |
  | `baseline` | 689 |

  The 4 `SemistableReduction.TateS6.*` shells come from the tfg pin (MR13 step 7).
- **CI:** the last four `main` runs (2026-11-22 to 2026-12-06) were all *cancelled* (timeout). PR #5 (`fix-ci-timeout`) is in progress; its 2026-12-10 runs failed and its 2026-12-11 runs are running.
- Dependency repos with recent pushes: elliptic-curves, formal-schemes and tate-curves-theta (2026-12-11), tfg (2026-12-06). These have had no push since October: padic-hodge (2026-10-19), weil-curves (10-18), local-class-field-theory (10-17), oka (10-18) and pi1 (10-26). **padic-hodge is not in iut's lake-manifest.**
