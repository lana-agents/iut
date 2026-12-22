Delta review of lana-agents/iut PR #46 at d8d2ad2dc7fe0b489b3ea7571645336ccf5b5167 (previous review saw b2a6da6)

## Required change (previous review)
1. [CombGC] added or "Missing: none" replaced — DONE (both):
   - `references/combgc.pdf` (valid PDF, 928 KB) and `combgc.txt` (7812 lines); text starts with the Hoshi–Mochizuki title, and contains Prop 1.5 etc.
   - README row: abbrev. [CombGC], 2012-08-30 (page date; paper says "Revised December 28, 2011"), source "Combinatorial Anabelian Topics I.pdf" — matches the review's requirement.
   - "Missing: none." replaced by an honest "Not included: [GenEll], [NodNon], [QuCnf], [Lang] and André's paper" note.
   - Minor remark (not blocking): the paper's own text cites it as [CmbGC]; ROADMAP's [CombGC] is the README abbreviation, fine.

## Other checks
- `git diff b2a6da6..d8d2ad2`: exactly 3 files — README.md (+2/−1), combgc.pdf, combgc.txt. Nothing else changed.
- No merge: d8d2ad2 is a single commit on b2a6da6; merge-base with main is cf8dc5c, so no shared files were touched (PR only touches `references/`).
- `scripts/shell_lint.sh --debts`: passes ("named debts checked"). `scripts/check_root_imports.sh`: passes ("No update necessary").
- CI on d8d2ad2: build success, import-order success, changes success; lake-cache jobs skipped (as before).

## Summary for the manager
Adds 17 Mochizuki-group papers (PDF + text extract each) to `references/`, with `references/README.md` giving title, date, source file and ROADMAP abbreviation, including [CombGC] (Hoshi–Mochizuki, 2012-08-30). The README states honestly that [GenEll], [NodNon], [QuCnf], [Lang] and André's paper are not included. Only `references/` changes; no Lean code. CI is green; shell_lint --debts and check_root_imports pass.

VERDICT: APPROVE d8d2ad2dc7fe0b489b3ea7571645336ccf5b5167
