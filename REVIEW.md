# Delta review of PR #39 (MR1) at 91ea73c9b65a85f00a78734cbb58e63265cbe564

## Required changes from the previous review
1. **Rename** `Orbicurve.IsThetaRootModel_iff_EtTh` → `Orbicurve.isThetaRootModel_iff_resid_ker`: done. The only remaining mentions of the old name are in ROADMAP.md (MR1 "Done when" and the MR14 "Item moved from MR1" entry), where it correctly names the future genuine-π₁ theorem. Docs and debts.txt use the new name.
2. **ROADMAP MR1 section**: done. The content line now says record model (`IsTypeOneEllTors ∧ M = graphLine`), and the genuine tempered-π₁ form (shell #37) is moved to MR13/MR14. "Done when" is rewritten and honest. The MR14 entry gained an "Item moved from MR1" bullet. Shells #6, #38, #39 are gone and #37 is refined.
3. **Docstrings**: done. `|E(k)[ℓ]| = ℓ²` is no longer attributed to Def 2.1. The module docstring and the `IsThetaRootModel` docstring say it is a record-model strengthening (Def 2.1 only requires rational cusps), satisfied for `K = F(E[ℓ])`. The remaining long line was wrapped in 91ea73c.
4. **Final status in a commit message**: present in ed4176a (hcore discharged, IsThetaRootModel refined, tempered form moved to MR13/MR14). 91ea73c is only a docstring wrap and restates it.

## Other checks
- Fixer commits (6c928d3, ed4176a, 91ea73c) touch only Local.lean (docstrings and the renamed theorem), ROADMAP.md, Plans/MultiradialTarget.md and debts.txt. No other behavioural change.
- Merge f8dfac7 (origin/main b01db78) kept both sides. Against the main parent the diff is only the PR content. Against the PR parent it is only main's new files (ArcLogShell, VdashGroupoid, Env/Genuine, Main.lean trimming, scripts, plans). The new `debts.txt` lines from both sides are present.
- `scripts/shell_lint.sh --debts`: passes. `scripts/check_root_imports.sh`: passes.
- Comparator (`Comparator/`, `CheckDecls.lean`): no diff vs origin/main.
- No `sorry`, axiom or `native_decide` in `Iut/Anabelian/Local.lean`.
- CI on 91ea73c: `build` (pass), `import-order` (pass), `changes` (pass). The lake-cache jobs were skipped by design. All green.
- Note: main has since advanced (dbc8912, #42). I did not check for conflicts with it.

## Summary for the manager
**MR1 (genuine initial Θ-data).**
- **Discharged:** shell #39 (`hcore`). `orbicurveData`, `localThetaData`, `EllipticCurveData.thetaData` and `Tripod.thetaDataOf` now take `hj : ∀ c ∈ excJ, E.j ≠ c`. The core condition is derived via `hasCoreUniversally_of_j` (from `OrbicurveCores.canLift27`, a theorem). Debt `hcore`: 28 → 0 lines. Shells #6 and #38 (`decomp := decompGroup`, `decomp_eq`) are also gone.
- **Refined, not discharged:** shell #37. `IsThetaRootModel ℓ X S := IsTypeOneEllTors ℓ X ∧ X.M = S.graphLine ℓ` ([EtTh] Def 2.5(i) + Def 2.1 in the record model), with `Orbicurve.isThetaRootModel_iff_resid_ker` (kernel of the graph character `resid`). The record model additionally needs full ℓ-torsion rational, which is stronger than Def 2.1. It is proved for the existence data (`localThetaRoot`). The debt line `IsThetaRootModel` stays at 8 lines.
- **Not done (moved to MR13/MR14):** the form on the genuine tempered π₁ (`Π^tp_X ↠ ℤ`, `Δ^ell_X ≅ E[ℓ]`). The original MR1 "Done when" is therefore only partly met.
- Comparator unchanged; lints and CI are green.

VERDICT: APPROVE 91ea73c9b65a85f00a78734cbb58e63265cbe564
