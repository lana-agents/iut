# PR #167 (wp-gap5): merge of origin/main (b0184948)

Merge commit (no rebase, no force-push). Conflicted files: `Plans/MR30Phase1.md`, `Plans/Phase1Status.md`. Both were resolved by keeping both sides.

- `Plans/MR30Phase1.md` (§3.2 table): the WP-CYCR row and the WP-GAP5 row both stay. Only the §6.x appendix conflicted. Main's "Step 6 (WP-CYCR)" comes first, then this PR's "Step 7 (WP-GAP5)".
- `Plans/Phase1Status.md` (§6.1): main's WP-CYCR paragraph comes first, then the WP-GAP5 paragraph. The (ii).17 item and the "seven parts" remark for (iii) both stay. §1.2 and §1.3 auto-merged.
- Auto-merged without conflict: `Iut.lean` (the import `Kummer.Thm311iiicCyc` is added next to this PR's `PacketLogLinkBorel` import), `Iut/Multiradial/Thm311.lean`, `scripts/debts.txt` (main's recounts, for example Phase1Hyp 49 and EtThCor219Cyc 68, plus the new `Phase1HypCyc` line).
- No Lean declarations were changed.
- Projections: `thm311_cyc` uses `(thm311 h).2.2.2.2.2 v hv hY` and then `.2.2.2.2.2.2`. `Thm311ii` is a single conjunct of `thm311`, so the new (ii).17 changes no (iii) index. The projection is unchanged.
- Debt counts: `scripts/shell_lint.sh --debts` reports no mismatch after the merge, so no count was changed by this resolution. The only count changes in `debts.txt` are the ones that came in from main.
