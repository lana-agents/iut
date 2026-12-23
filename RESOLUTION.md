# PR #55 (wp-b0b-theta-class) — conflict resolution

PR #55 is stacked: its base branch is `wp-b0-genuine-env` (PR #51, WP-B0a), not `main`. The conflict GitHub reported was against that base, so two merge commits were made (no rebase, no force-push):

1. `9ba8b55`: merge of `upstream/main` (7d3c155).
2. `0e1ff01`: merge of `wp-b0-genuine-env` (eaf317f, #51's current head).

## Files that conflicted
**Merge 1 (main):** only `scripts/debts.txt`, two hunks. `Iut.lean`, `Plans/MR30Phase1.md`, the allowlist and the workflow merged automatically.
- FISlim line: kept main's version (it adds the "NOT a published statement … reduced to TempSlimPiX + PiYFIOpen" wording).
- Comment appendix: union. The PR's WP-B0a/B0b comment block, then main's WP-H2a/MR13 comments and the `TempSlimPiX`, `PiYFIOpen` lines.

**Merge 2 (#51 head):**
- `Iut/Multiradial/MonoTheta/Genuine.lean`: add/delete conflict. This PR moved ~150 lines (the named debts and their consequences) to `GenuineRigidity.lean`, while #51 still has them in `Genuine.lean` (its only new change there is rewrapping one docstring line of `etThCor219Cyc_of`). Kept this branch's file (the declarations live in `GenuineRigidity.lean`; no declaration changed). The rewrap is not needed: the corresponding docstring is in `GenuineRigidity.lean`, which was already built green.
- `scripts/debts.txt`: kept this branch's lines (#51 still has the old `EtThCor218i`/`EtThCor218`/`EtThCor219`/`EtThCor219Cyc` lines that this PR consolidated into `EtThCor219` 16 and `EtThCor219Cyc` 8).
- `scripts/shell_lint_allowlist.txt` auto-merged, but the six Theater HT/DHT entries then appeared twice (main already had them); I removed the duplicates. Net diff of the allowlist against main is empty.

No Lean declaration was changed.

## Debt counts
`scripts/shell_lint.sh --debts` flagged only `FISlim` after merge 1: 84 > 78. Set `FISlim 78 -> 84` (72 base + 6 from main's MR13 `FISlimReduction.lean`, statements/docstrings of the reduction + 6 from this PR line: the `hPY : Envelope.FISlim …` hypothesis pass-throughs and docstrings in `MonoTheta/Genuine*.lean`). All the extras are pass-throughs or documentation of the existing named hypothesis, no new consumers. A comment explaining this was appended to `debts.txt`. After merge 2 `--debts` still passes and `check_root_imports.sh` passes.

`shell_lint.sh --ratchet` cannot be run locally here (it needs a built `Iut`); it is run by CI (the Shell lint step).

## CI
See the PR; result on head 0e1ff01 is recorded at the end of this file.

## CI result
Lean Action CI run 51255651711 on head 0e1ff01: success (56m54s), including the Shell lint step. PR #55 reports MERGEABLE.
