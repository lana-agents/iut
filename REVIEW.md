Independent review of lana-agents/iut PR #21 at d07a5d91e246a258858564ec9637ac8d0782f692

Second-round review. I reviewed the whole diff `origin/main...d07a5d9`; main is now 15b5803, after #24. It contains:
- the three new files `Iut/Multiradial/LogLink/{Prop12Borel,Arc,Column}.lean`;
- 3 root imports;
- one ROADMAP Appendix C entry;
- the word "admit" changed to "carry" in two docstrings.

I also read the fix commits `668dd8a..d07a5d9` in full.

## Items from round 1
1. **Merge main, keep both Appendix C entries.** Done at the time: `d07a5d9` merges main 12ad5ce, and the PR's MR26c entry sits next to the MR9 R8b, MR23c and MR10 T7 entries, with all entries kept. **However, #24 (15b5803, T6c) was merged after that.** It also adds an Appendix C entry at the same spot, so the PR is again `CONFLICTING`/`DIRTY` on GitHub. `git merge-tree --write-tree origin/main d07a5d9` shows one content conflict in `Iut/Multiradial/ROADMAP.md`: the MR20 H3 `V^bad` (T6c) entry against the MR26 step 3 entry. It is trivial to fix by keeping both. `Iut.lean` auto-merges.
2. **`logColumnKv` duplicate.** Fixed. It is now `abbrev logColumnKv : LogColumn (Kv D v) := Iut.LogLink.LogColumn.taut (Kv D v)`, and `Column.lean` imports `Iut.LogLink.Lattice`. The module doc, the docstring and the ROADMAP entry all say that it is the tautological column of the model layer and "not a second column". Nothing outside `Column.lean` refers to it.
3. **Local `closedBall_eq_of_mem`.** Fixed. The local lemma is removed, and all 4 uses now call Mathlib's `IsUltrametricDist.closedBall_eq_of_mem`.

## 1. Shells / trust escapes
- The added lines contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `unsafe`.
- No new hypotheses stand in for results. As in round 1:
  - `μ (closedBall 0 1) ≠ ⊤` is the same finiteness assumption as `logLink_prop12_ix`;
  - `logLink_arc` is `rfl` and is labelled as a debt.
- `scripts/debts.txt` is unchanged.

## 2. Statements
Unchanged since round 1, where they were judged sound:
- `logLink_prop12_iii_borel` is a genuine Borel extension, proved via a π-system of closed balls plus Lusin–Souslin.
- `logLink_prop12_vii_kummer` is correctly scoped to the Kummer part, modulo `2πiℤ`.
- `image_iter_subset_logIterSet` is a genuine induction.

The fix commits only touch the items above and a line wrap.

## 3. Build
PR CI run 50532829191 (Lean Action CI, `lake build --wfail`) on head `d07a5d9` concluded **success**:
- ✔ Built `Iut.Multiradial.LogLink.Arc`, `.Prop12Borel` and `.Column`;
- "Build completed successfully (12524 jobs)".

I did not build locally.

## 4. PR description
It is accurate, with one exception: the `Column.lean` paragraph does not say that `logColumnKv` is an `abbrev` for `Iut.LogLink.LogColumn.taut`, and its heading ("the model layer reads the genuine log-links") should be qualified accordingly. This is not blocking. The summary below can be used.

## 5. Conventions / duplication
No remaining duplicates found. Keeping `closedBall_subset_of_inter`, which is close to Mathlib's `closedBall_subset_trichotomy`, was accepted in round 1.

## Accurate summary (for the PR description)
- **Proved:**
  - Prop 1.2 (iii) at `V^non` for all Borel sets of deep units (`logLink_prop12_iii_borel`). It uses general ultrametric lemmas: `isPiSystem_posClosedBalls`, `borel_eq_generateFrom_posClosedBalls`, `map_restrict_eq_of_isometryOn` and `measure_image_of_isometryOn`. The assumptions are a translation-invariant `μ` and `μ(𝒪_{K_v}) ≠ ⊤`.
  - The Kummer-structure part of Prop 1.2 (vii) at `V^arc` on genuine F-prime-strips: `logLink_prop12_vii_kummer` (`ArchPolyIso`, log-shell preserved, logs correspond modulo `2πiℤ`) and `exp_neg_log_kummerRead`.
  - `logColumnKv v`, an `abbrev` for the tautological column `LogColumn.taut (K_v)`. Its links followed by `ι` are the genuine log-links of `logIter P` at every level (`logColumnKv_link`), and its iterates lie in `logIterSet` (`image_iter_subset_logIterSet`, `image_iter_subset_logShell`).
- **Remaining:**
  - `logLink P` is `P`-independent at `V^non` (MR21 Kummer data), and so `logColumnKv` is too.
  - The archimedean log-link Frobenioid (Def 1.1 (ii), MR10), so (vii) beyond the Kummer structures.
  - Shells #15, #16 and #18.
- **Validation:** CI green at `d07a5d9` (run 50532829191). This needs a re-merge with main 15b5803 (ROADMAP conflict only), and CI must be re-checked on the new head.

## Required changes
1. Merge current `main` (15b5803, after #24) and resolve the `Iut/Multiradial/ROADMAP.md` Appendix C conflict by keeping **both** the MR20 H3 `V^bad` (T6c) entry and the MR26 step 3 entry. Confirm that CI is green on the new head. No other changes are needed: items 2 and 3 of round 1 are fixed, and nothing else blocks approval.

VERDICT: CHANGES NEEDED
