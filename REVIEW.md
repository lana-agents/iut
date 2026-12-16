Independent review of lana-agents/iut PR #22 at dc53735e45c88f08cb497d2163a5b5ccfb7c2b3a

Reviewed: `git diff origin/main...dc53735` (main = e69516b), 11 files, +636/−17. This covers
`Iut.lean`, `PrimeStrip/{FieldLiftNF,QbarExtension,PFixedField}.lean`,
`Cusp/BelyiSpecPadic.lean`, `Thm19/DecompIsoPadic.lean`, ROADMAP, MR9Plan, the lakefile and manifest, and `scripts/debts.txt`.
I also checked the curves-jacobian diff `c3fe84d..fead165`.

## Summary (accurate as of dc53735)

**Proved (sorry-free, no new axioms):**
- The cj pin goes to fead165. The cj diff only adds `Cusp/BelyiDataBaseChange.lean` and `Cusp/GaloisSubcover.lean` and extends
  `Cusp/BelyiCuspSpecPadic.lean`. Its only deletions are one docstring paragraph. cj's manifest is unchanged. There is no `sorry`, `admit`, `axiom` or `native_decide` in cj at fead165. `hasGaloisBelyiData_bcExt_numberField` is a real
  proof (it goes through `hasGaloisBelyiData_bcExt` and the NF `hasGaloisBelyiData`).
- `ptDecompsNF`: the decomposition groups at the cusps of the subcurves `(U_{X₀})_K`, centred on `U`. These are the points over closed
  points of `X₀`, i.e. the NF-points. `ptDecompsNF_subset` gives `ptDecompsNF ⊆ ptDecompsBelyi`, and the four `map_mem_ptDecomps_*_numberField` / `_oncePunctured`
  corollaries are [AbsTopIII] Thm 1.9 (a) functoriality at the NF-points with no Galois Belyi
  premise. The remaining inputs are `BelyiCuspSpecPadic` / `hDGCp` (MR7, a registered debt) and `E.Ψ₂Sq.Splits`, which is IUT's
  rational `E[2]` assumption.
- `QbarExtension.lean` (Mathlib only):
  - `dense_qbar`: `\bar{ℚ}` is dense in `\bar{ℚ}_p`.
  - `exists_continuous_extension`: a continuous automorphism of `\bar{ℚ}` extends to a continuous automorphism of `\bar{ℚ}_p`. The proof goes through `ℂ_p`, uniform extension, normality and bijectivity of algebraic endomorphisms.

  Both are genuine and correctly stated.
- `FieldLiftNF.lean`:
  - `fieldLift_iff_fieldLiftNF` is proved in both directions, with real content in the `←` direction (the continuous extension).
  - `FieldLiftNFOf.comp`, `fieldLiftNF_iff_fieldLiftEt` (`v ∉ V^bad`), `fieldLiftNF_of_fieldLiftEt_bad` (`v ∈ V^bad`, with
  `TempAutExtends`), `pFixedLift_of_fieldLiftEt` and `tauLift_of_fieldLiftEt` are all proved.

**Remaining (open, registered as debts):** `FieldLiftEt D v` (all `v`), plus `TempAutExtends (Xv D v)` at `V^bad`.
Hence `FieldLift`, `FieldLiftNF`, `PFixedLift` and `TauLift` are still open. The PR says so clearly and does not claim
otherwise. The (a)–(e) plan in MR9Plan "Wave 3" is a reasonable account of what remains.

**Validation:**
- PR CI run 49718160160 on dc53735 is **success**. It runs `lake build --wfail` and ends with "Build completed successfully (12518 jobs)",
  and every changed module (QbarExtension, PFixedField, FieldLiftNF, BelyiSpecPadic, DecompIsoPadic) shows ✔.
  The earlier run on 935783d failed; the fixup commit dc53735 addressed it.
- `scripts/shell_lint.sh --debts` passes on the PR with no "spread" or "shrank" messages, so the recorded maxima match exactly.
- The PR's Validation section is stale; the CI result above supersedes it.

## Checks

1. **Shells and trust escapes.** None added: no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe` in the diff.
   - The new Props (`FieldLiftNF`, `FieldLiftEt`, `TempAutExtends`) are defined statements. They are used only as premises of
     proved reductions and are recorded in `debts.txt`.
   - Nothing is presented as a theorem when it is true by definition, with one exception. `fieldLiftNF_iff_fieldLiftEt` is
     definitional (`Iff.rfl` after unfolding `if_neg`). The PR and docstring state this honestly ("At `v ∉ V^bad` it *is*
     `FieldLiftNF D v`").
2. **`HasGaloisBelyiData`: genuinely discharged, not renamed.**
   - The 11 remaining occurrences are in the definitions `BelyiCuspSpecPadic` and `ptDecompsBelyi` (quantifier restrictions of the
     generic statements for arbitrary curves over `K/ℚ_p`) and in docstrings. No theorem takes it as an argument, and the same holds on main.
   - The actual gap, the IUT case of opens defined over a number field, is now closed by cj's theorem. Removing the debt line is justified.
   - The next gap, that `Φ` maps NF-points to NF-points, is listed as remaining item (b).
3. **New debts: genuine reductions?**
   - `FieldLiftNF` is equivalent to `FieldLift`, and the equivalence is proved. The extension direction is genuine
     progress on Cor 1.10 (h). The PR describes it as "equivalent", not as a discharge.
   - `FieldLiftEt` is literally `FieldLiftNF` at `v ∉ V^bad` (a relabel, stated as such).
   - At `V^bad` it is a real change of the statement, from tempered `Π_v` to profinite `π₁(X̲_v)`. The implication
     `FieldLiftEt ∧ TempAutExtends → FieldLiftNF` is proved.
   - `TempAutExtends` is a correct mathematical statement, because `tempToEtale` is the comparison to the profinite completion
     (`Anabelian/Tempered.lean`) in characteristic 0. It is not vacuous, and it is not a disguised `FieldLift`.
   - So this is one open problem (`FieldLiftEt`) plus one smaller tfg fact. The extra debt lines for the
     equivalent names (`FieldLift` 20, `FieldLiftNF` 22) are conclusions and premises of the proved reductions, not new
     consumers, as the `debts.txt` comment says.
4. **Debt counts.** They are exact (lint passes, no "shrank"):
   - `PFixedLift` 11→15 and `TauLift` 13→17: the new reduction theorems.
   - `hDGCp` 15→17: `map_mem_ptDecomps_completionAt_oncePunctured`.
   - `FieldLift` 10→20.
   - New entries: `FieldLiftNF` 22, `FieldLiftEt` 8, `TempAutExtends` 7.

   Honest.
5. **Statements are faithful.**
   - `FieldLiftNFOf` gives the compatibility `τ₀(π g · x) = π(σ g) · τ₀ x` on `\bar{ℚ}`, with continuity in the subspace
     topology. This matches Thm 1.9 (e) together with the Cor 1.10 (h) continuity.
   - `exists_continuous_extension` is the right extension statement.

## Non-blocking remarks

- `Cusp/BelyiSpecPadic.lean`: the docstrings of `belyiCuspSpecPadic` (l.115) and `belyiCuspSpecPadic_completionAt`
  (l.133) still say "`HasGaloisBelyiData` (TODO(MR9))". Item 2 of the module docstring still says "Recorded in
  `scripts/debts.txt`", which is no longer true. The appended "Discharged" paragraph mitigates this. A follow-up could reword these as
  "a restriction of the generic statement; discharged at NF-points by `ptDecompsNF_subset`".
- `PrimeStrip.qbarRestrict` (`FieldLiftNF.lean`) is a special case of the existing
  `Iut.HodgeTheater.qbarRestrict` (`HodgeTheater/DStarConj.lean:234`, which works for any `Ω₁ ≃+* Ω₂`). Since they live in different namespaces there is no clash.
  A later cleanup could reuse the general version, or move it to a shared file, instead of duplicating it.
- Nothing downstream consumes the NF-point functoriality yet. It becomes useful once item (b)/(c) is done.

VERDICT: APPROVE dc53735e45c88f08cb497d2163a5b5ccfb7c2b3a
