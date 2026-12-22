Independent review of lana-agents/iut PR #39 at 78c9080b1c36fbc915cc0c1f4bee6ac956eb4785

Reviewed: all of `git diff origin/main...pr39`. That is 16 files, +168/−75, merge base cf8dc5c.

## 1. Shells and trust escapes: none found
- The diff adds no `sorry`, `admit`, `axiom`, `native_decide` or `opaque`.
- `OrbicurveCores.canLift27` is a theorem of orbicurve-cores at the existing pin d08559e. It is `hemiCoreTransfer U2.canLift27C`, in `Genuine/Final.lean`. I grepped the whole package tarball at that rev: it has no sorry, admit, native_decide or axiom. The pin is unchanged (no manifest diff).
- **`hcore` is really discharged.** `orbicurveData`, `localThetaData`, `EllipticCurveData.thetaData` and `Tripod.thetaDataOf` now take `hj : ∀ c ∈ excJ, E.j ≠ c`. They derive the core condition inside, through `hasCoreUniversally_of_j`, which is now universe-polymorphic. `hj` is the genuine hypothesis of [CanLift] Prop 2.7 / IUT IV Cor 2.2: finitely many `j` are excluded. It is not a stand-in.
  - `HasCoreUniversally` no longer occurs as a hypothesis anywhere. The only remaining occurrences are its definition, `CoreOfJ`, and the contrapositive lemma in `Tripod/Core.lean:74`.
  - `grep -rnw hcore Iut` is empty. Four of the old 28 lines were unrelated local names, and they were renamed.
  - The tripod's excluded set (`excCore`, `CoreFinitenessHyp`) is now "exceptional j". Its finiteness is still a theorem: `coreFiniteness` got simpler.
- **`IsThetaRootModel` is refined, not discharged.** The debt line stays, relabelled to MR13/MR14, and the PR says so.

## 2. Are the statements the right ones?
I read [EtTh] Def 2.1 and 2.5 in the kurims PDF.
- **Def 2.1.** Take a quotient `Π^ell_X ↠ Q ≅ ℤ/ℓ`, where `Δ^ell_X = E[ℓ]`. It must be surjective on `Δ^ell_X` and trivial on the cusp decomposition group `D_x`. `X̲ → X` is the cover with group `Q`.
- **Def 2.5(i), type (1, ℤ/ℓℤ).** The quotient must also factor through the graph quotient `Π_X ↠ Ẑ`, which comes from `Π^tp_X ↠ ℤ`. The {±1}-splitting clause only concerns the `_Θ` variants.
- **How the record model reads it.** In the record model, `(E, ℓ, M, ±)` stands for `X_M = (E/M) ∖ (E[ℓ]/M)` with group `E[ℓ]/M` (`Model.lean`). So "Q factors through the graph character `[u] ↦ n mod ℓ`" means exactly `M = μ_ℓ = graphLine`.
- **The new definition** is `IsTypeOneEllTors ℓ X ∧ X.M = S.graphLine ℓ`. It adds `pm = false`, `M ≤ E(k)[ℓ]` and `|E(k)[ℓ]| = ℓ²` to the old alias. It is a faithful reading of Def 2.5(i) in the record model, and it is **not weakened**.
  - It is in fact slightly *stronger* than Def 2.1: it requires the full ℓ-torsion to be rational, where Def 2.1 only needs the cusps of `X̲` to be rational. That holds in the IUT setting, `K = F(E[ℓ])`.
  - It is proved for the existence data: `localThetaRoot`, from `TateFamily.torsion_surj`.
- **What is missing** is the form on the genuine tempered π₁. The PR does not claim it, and ROADMAP MR1's "Done when" is explicitly marked as not met.
- **`IsThetaRootModel_iff_EtTh`** is a short rewrite through the existing `TateStructure.resid_ker`. It is a fine convenience lemma. But its name is exactly the ROADMAP MR1 "Done when" target (`IsThetaRootModel_iff_EtTh : … ↔ EtTh.IsType1EllTorsPm …` on genuine π₁), and it is not that statement. See required change 1.

## 3. Build
- CI run 51007037383 on exactly 78c9080 is green. The build reports "Build completed successfully (12626 jobs)", with ✔ for `Iut.Anabelian.CoreOfJ`, `Iut.Anabelian.Existence` and `Iut.Concrete.Existence`. The import-order check also passed.
- The PR merges cleanly into the current main 8e1ce40, which now includes PR #40.
- `scripts/shell_lint.sh --debts` passes on the PR head and on the merge with main.
- I could not run `check_root_imports.sh` locally because a package clone was refused. The CI import-order job covers it.
- The comparator is unchanged: `git diff origin/main...pr39 -- Comparator CheckDecls.lean` is empty.

## 4. Description, debts and ROADMAP
- **Counts check out.** `hcore` goes from 28 to 0 and its line is deleted. `IsThetaRootModel` goes from 4 to 8. I counted the 8 `grep -w` lines: 2 in LocalConditions, 1 in Basic, 4 in Local.lean, 1 in Existence. No new consumer.
- **The shell table is honest.** Row #39 is struck. Row #37 is "refined" and moved to MR13/MR14, with the reason given.
- **The ROADMAP is not fully consistent.** The MR1 milestone section (§6, "MR1 — Genuine initial Θ-data": Content, Done when, "Shells #6, #37, #38, #39 are gone", Status) still says MR1 removes #37 on genuine objects. No MR13/MR14 entry takes over the item either. Moving it from MR1 to MR13/MR14 is a scope decision for the manager. It must be visible where the milestones are defined.
- **The PR body is accurate.** It says "The final status will be in the last commit message", but the last commit message (78c9080) is only "ROADMAP: shell table rows …".
- **Small inconsistencies.** The progress note and debts comments are dated 2026-12-21, the table rows 2026-12-22. The progress note in Appendix C sits after the wave-10 notes. Neither is required.

## 5. Conventions and duplication
- No duplicate declarations. `localThetaRoot` reuses `localType`, and `isTypeOneZModPM_of_isThetaRootModel` is the bridge lemma.
- The allowlist retag `bad_theta_model: shell → def` is reasonable: it is no longer a copy of `bad_type`, and the remaining weakness is tracked by the debt line.
- Naming: theorems about a Prop should start lower-case (`isThetaRootModel_…`). The bridge lemma already does; the iff lemma does not.

## Required changes
1. Rename `Orbicurve.IsThetaRootModel_iff_EtTh`, for example to `isThetaRootModel_iff_resid_ker`, and update its references in Local.lean, debts.txt, ROADMAP and Plans. The current name is the ROADMAP MR1 "Done when" theorem name for the genuine-π₁ statement, which this lemma is not. It is also upper-case, against the naming convention.
2. Update the ROADMAP MR1 milestone section (§6) to say that the genuine tempered-π₁ form of `IsThetaRootModel` (shell #37) is moved to MR13/MR14. Adjust "Content" and "Done when" ("Shells #6, #37, #38, #39 are gone"), and add the item to the MR13 or MR14 entry.
3. In the docstrings of `IsThetaRootModel` and the `Local.lean` module, stop attributing `|E(k)[ℓ]| = ℓ²` to [EtTh] Def 2.1. Say that the record model requires the full ℓ-torsion to be rational, which is stronger than Def 2.1, where only the cusps of `X̲` are rational, and is satisfied for `K = F(E[ℓ])`.
4. Make the final commit message the final status (what is proved, what remains, the debt counts), as the manager reads it from there.

## Summary for the manager
Suggested final PR description:

> **MR1: `hcore` discharged; `IsThetaRootModel` = [EtTh] Def 2.5(i)/2.1 in the record model (genuine-π₁ form moved to MR13/MR14).**
> - **`hcore`, shell #39: removed (debt 28 → 0).**
>   - `AdmissiblePrimeData.orbicurveData`/`localThetaData`, `EllipticCurveData.thetaData` and `Tripod.thetaDataOf` take `hj : ∀ c ∈ AffOrbicurve.excJ, E.j ≠ c`, the hypothesis of [CanLift] Prop 2.7.
>   - They derive the core condition of IUT I Def 3.1(d) with `hasCoreUniversally_of_j`, now universe-polymorphic via `OrbicurveCores.canLift27.{u}` (a theorem; pin unchanged).
>   - The tripod's excluded set is "exceptional j"; its finiteness is still proved (`coreFiniteness`).
> - **`IsThetaRootModel`, shell #37: refined, not discharged.**
>   - It is now `IsTypeOneEllTors ℓ X ∧ X.M = S.graphLine ℓ`: the cover `X̲ → X` has group `E[ℓ]/M`, and that group is the graph quotient mod ℓ. This is [EtTh] Def 2.5(i) with Def 2.1 in the record model `(E, ℓ, M, ±)`. The record model also requires `E[ℓ] ⊆ E(k)`, which is stronger than Def 2.1 and holds for `K = F(E[ℓ])`. Before, it was an alias of `IsTypeOneZModPM`.
>   - The graph-character form (kernel of `TateStructure.resid`) is a lemma.
>   - It is proved for the existence data (`localThetaRoot`).
>   - Still open, now under MR13/MR14: the form on the genuine tempered π₁ (`Π^tp_X ↠ ℤ`, `Δ^ell_X ≅ E[ℓ]`). The debt line `IsThetaRootModel` stays (4 → 8 lines, no new consumer).
> - The ROADMAP "Done when" of MR1 is therefore not fully met.
> - The comparator (`Comparator/`, `CheckDecls.lean`) is unchanged. No sorry, axiom or native_decide. CI is green; `shell_lint --debts` passes.

VERDICT: CHANGES NEEDED
