Independent review of lana-agents/iut PR #21 at 668dd8a267d516c325909e9ec98c9cf0b7b3f8bf

Reviewed the whole diff `origin/main...668dd8a` (main = 104e940): the new files `Iut/Multiradial/LogLink/{Prop12Borel,Arc,Column}.lean`, the 3 imports in `Iut.lean`, one ROADMAP Appendix C entry, and the word "admit" changed to "carry" in two docstrings (`BelyiSpecPadic.lean`, `DecompIso.lean`, for `audit_trust.sh`).

## 1. Shells / trust escapes
- No `sorry`, `admit`, `axiom` or `native_decide` in the new files. No new structures with Prop fields, and no new debts.
- Hypotheses:
  - `logLink_prop12_iii_borel` assumes `μ (closedBall 0 1) ≠ ⊤` and `[μ.IsAddLeftInvariant]`. This is the same finiteness assumption as `logLink_prop12_ix` on main, and it is genuinely needed (it is not a stand-in for something to prove).
  - The `MeasurableSet A` and `A ⊆ deep units` hypotheses are part of the statement.
  - The Arc lemmas take only `ψ, ψ'` with `IsIso` proofs and a point `p`. These are the choices whose indeterminacy is being described.
- Things that are true by definition, and are presented honestly:
  - `logLink_arc` is `rfl` and is labelled as a debt.
  - `logColumnKv_link` is `taut_toFun_eq_logLink` (main, #18) applied to `logIter P n`. Its content comes from `logLink` being `P`-independent at `V^non`. The PR and the module doc say so ("tautological links").

## 2. Statements
- **Prop12Borel.lean.** The proofs are real:
  - The π-system of positive-radius closed balls generates Borel (`borel_eq_generateFrom_of_subbasis`).
  - `ext_of_generate_finite` gives `map_restrict_eq_of_isometryOn`, with a careful case split (ball containing / inside / disjoint from `closedBall b ρ`).
  - The image version uses Lusin–Souslin (`MeasurableSet.image_of_continuousOn_injOn`).

  `logLink_prop12_iii_borel` really extends #18's ball version of Prop 1.2 (iii) to all Borel sets of deep units. The label is fine.
- **Arc.lean.** `logLink_prop12_vii_kummer` is correctly scoped as "the Kummer part of (vii)":
  - The transition between readings through `ψ, ψ'` is `id` or `conj` (from `Ell.ellEquiv_trans_eq`). It is packaged as an `ArchPolyIso` element preserving `closedBall 0 π`.
  - The unit logs lie in the shell.
  - The logs correspond modulo `2πiℤ`. This is correct; it is *not* an exact equality, because `log ∘ conj ≠ conj ∘ log` on the negative real axis.
  - `−1` is induced by inversion.

  It does not claim the archimedean log-link Frobenioid of Def 1.1 (ii), and the module docs record that as `TODO(MR26)/TODO(MR10)`. No mislabelling found.
- **Column.lean.** `image_iter_subset_logIterSet` is a genuine (small) induction. `logColumnKv` is weak, but this is disclosed (see item 2 of the required changes for the duplication).

## 3. Build
PR CI run 49715972111 (Lean Action CI, `lake build --wfail`) on head `668dd8a` concluded **success**:
- ✔ for `Iut.Multiradial.LogLink.Arc`, `.Prop12Borel`, `.Column`, `Iut.Reconstruction.Cusp.BelyiSpecPadic` and `Thm19.DecompIso`;
- "Build completed successfully (12516 jobs)".

I did not build locally.

**However, the PR no longer merges cleanly into current main (104e940, after #22).** `git merge-tree --write-tree origin/main 668dd8a` reports a content conflict in `Iut/Multiradial/ROADMAP.md`, because both #22 and this PR append an entry to the end of Appendix C. `Iut.lean` and `BelyiSpecPadic.lean` auto-merge.

## 4. PR description
The description is accurate: it covers what is proved, what remains (logLink `P`-independent at `V^non`; no arch log-link Frobenioid; shells #15, #16, #18 stand) and the validation. The phrase "the model layer reads the genuine log-links" slightly oversells `Column.lean`: `logColumnKv` is literally the tautological column. The body does say "uses tautological links and identity Kummer isomorphisms", though.

## 5. Conventions / duplication
- `logColumnKv v` is definitionally `Iut.LogLink.LogColumn.taut (Kv D v)`, which already exists (`Iut/LogLink/Lattice.lean:83`, "tautological local vertical line"). This is a new duplicate definition.
- `Iut.Multiradial.LogLink.closedBall_eq_of_mem` (Prop12Borel.lean) has the same statement as Mathlib's `IsUltrametricDist.closedBall_eq_of_mem` (Mathlib/Topology/MetricSpace/Ultra/Basic.lean:96).
- `closedBall_subset_of_inter` is close to Mathlib's `IsUltrametricDist.closedBall_subset_trichotomy`, but it has a different, convenient form. Keeping it is acceptable.

## Accurate summary
- **Proved:**
  - Prop 1.2 (iii) at `V^non` for all Borel sets of deep units (`logLink_prop12_iii_borel`), and the general ultrametric measure-transport lemmas.
  - The Kummer-structure part of Prop 1.2 (vii) at `V^arc` on genuine F-prime-strips (`logLink_prop12_vii_kummer`, `exp_neg_log_kummerRead`).
  - The tautological model column at `K_v` agrees with the genuine log-links, and its iterates lie in `logIterSet` (`image_iter_subset_logIterSet`, `image_iter_subset_logShell`).
- **Remaining:**
  - `P`-dependence of `logLink` at `V^non` (MR21 Kummer data).
  - The archimedean log-link Frobenioid (Def 1.1 (ii), MR10); (vii) beyond the Kummer structures.
  - Shells #15, #16, #18.
- **Validation:** CI green at head `668dd8a`; it conflicts with current main in ROADMAP.md.

## Required changes
1. Rebase or merge onto current `main` (104e940) and resolve the `Iut/Multiradial/ROADMAP.md` Appendix C conflict with #22: keep both entries.
2. Remove the duplicate `logColumnKv`. Either define it as `Iut.LogLink.LogColumn.taut (Kv D v)` (an `abbrev`, so the docstring and debt note can stay), or use `LogColumn.taut` directly in `logColumnKv_link` and `image_iter_subset_logIterSet`.
3. Drop the local `closedBall_eq_of_mem` and use Mathlib's `IsUltrametricDist.closedBall_eq_of_mem` (same statement).

VERDICT: CHANGES NEEDED
