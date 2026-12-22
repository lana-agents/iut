# PR #45 (wp-a2-arch-logshells): merge of main, resolution note

Merged `upstream/main` (cf8dc5c) into `wp-a2-arch-logshells` (c601149) with a merge commit (no rebase, no force-push). The branch still contained the pre-squash commits of #38, so two files conflicted as add/add.

| File | Conflict | Resolution |
|---|---|---|
| `Iut/Multiradial/Main.lean` | add/add (pre-squash vs squashed #38) | Took main's version. Re-applied this PR's changes: `import Iut.Multiradial.PrimeStrip.VdashGroupoid`, and removal of the `namespace PrimeStrip … end PrimeStrip` groupoid section. The removed block was checked to be identical to the one in `VdashGroupoid.lean`, except main's added "Caveat H5" line. That line was moved into the groupoid docstring in `VdashGroupoid.lean`. The module docstring of `Main.lean` keeps main's own H5 sentence (it describes what is genuine in the skeleton), so it exists in both places. |
| `Plans/MR30Phase1.md` | add/add | Took main's version, re-applied this PR's 8-line WP-A2 status block. |
| `Iut/Multiradial/ROADMAP.md` | both appended at the end | Union: main's wave 10 entries (tracks A, B, C), then this PR's WP-A2 entry. |
| `scripts/debts.txt` | content | Took main's version. This PR changes nothing in `debts.txt` relative to its base (verified by diff), so main's file is already the union. |
| `Iut.lean` | none (auto-merged) | Both imports present; `scripts/check_root_imports.sh` passes. |

## Debt counts
No count changed. `scripts/shell_lint.sh --debts` passes on the merged tree without edits, so no pass-through or documentation recount was needed.

## Checks
- `scripts/fetch-lake-cache.sh`, then `lake build Iut.Multiradial.Main Iut.Multiradial.PrimeStrip.ArcLogShell`: success.
- `scripts/shell_lint.sh --debts`, `scripts/check_root_imports.sh`: pass.
- No Lean declaration changed beyond the Main.lean/VdashGroupoid move already in the PR and the H5 docstring line.
