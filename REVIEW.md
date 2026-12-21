Delta review (round 2) of lana-agents/iut PR #33 at d6809bbc0d888179f6561a28b426ce473377afa6

Reviewer: independent agent (orchestra). Previous review: `reviews/iut-pr33` at 99d26ba. It approved the mathematics
and asked for one change: the import order in `Iut.lean`.
Delta reviewed: `git diff 99d26ba d6809bbc0d888179f6561a28b426ce473377afa6` is one commit
("Fix Iut.lean import order; track CanLift27ArithNonCM debt; state hj rests on it"). It touches 3 files, +8/−3:
`Iut.lean`, `Plans/MR9Plan.md`, `scripts/debts.txt`.

## 1. Import order: fixed
- `Iut.lean`: `import Iut.Reconstruction.Cusp.HemiArithGen` now comes before `…Cusp.HemiCoreBaseChange`, just after
  `…Cusp.GaloisConj`. Nothing else in the file changed.
- I ran the validation's import check on a worktree at d6809bb. For each root file, I removed the 6-line copyright
  header and ran `lake exe mk_all --lib <lib> --git --check`, as `.orchestra/validation.sh` does.
  - `Iut`: "No update necessary", rc 0.
  - `Iut4Sec1`: "No update necessary", rc 0.
  - Both headers have the standard form. I restored the files afterwards, and the worktree was clean.

## 2. `CanLift27ArithNonCM` tracking: exact count, lint passes, text accurate
- New line in `scripts/debts.txt`: `CanLift27ArithNonCM	4	pi1	[CanLift] Prop 2.7 (two non-CM exceptional j), via hj`.
  It has the 4-column TAB format and a 3-line comment block above it.
- The count is exact. `grep -rw --include='*.lean' -- CanLift27ArithNonCM Iut Iut4Sec1 | wc -l` gives **4** at
  d6809bb:
  - `DStarCore.lean`: 2 lines (the docstring and the binder `h27a` of `j_notMem_excJ`).
  - `LocalCoreExtend.lean`: 1 docstring line.
  - `LocalCoreSelfComm.lean`: 1 docstring line.
- `scripts/shell_lint.sh --debts` passes ("named debts checked against scripts/debts.txt").
- The lint really parses the new line. When I set the value to 5 temporarily, it reported "debt CanLift27ArithNonCM
  shrank: 4 lines < recorded 5", so 4 is the exact value, not just an upper bound.
- Accuracy of the text:
  - "UNPROVED, statement-only pi1 hypothesis": correct. In pi1 at the pinned rev ed24c6c (same rev as
    `lake-manifest.json`), `Pi1/Orbicurve/EllipticArith.lean` has `def CanLift27ArithNonCM : Prop`, and its module
    docstring says "The statements are not proved here".
  - "pre-existing since MR8": correct. It entered `DStarCore.lean` in 5fcb558 "MR8 (round 41): PIN BUMP pi1 ed24c6c;
    h27a = pi1's CanLift27ArithNonCM (j_notMem_excJ)". Main has 2 occurrences, and the PR's two new docstring lines
    give 4.
  - "Needed for `hj` … via `DStarCore.j_notMem_excJ`" and "removed by: pi1 (dependency)": correct.
- `Plans/MR9Plan.md` (wave 8 track A entry): the "At v" bullet and the "Debts" bullet now say that
  `CanLift27ArithNonCM` is an unproved pi1 statement, that `hj` for initial Θ-data rests on it, and that it is listed
  in `scripts/debts.txt`. The text is accurate.
- This closes non-blocking follow-up 1 of the previous review: debts.txt plus MR9Plan record the statement, as the
  task allows ("debts.txt and/or ROADMAP/MR9Plan").
- **Non-blocking nit:** `Iut/Multiradial/ROADMAP.md` was not touched.
  - Its wave 8 track A entry (line 987) still says only "`DStarCore.j_notMem_excJ` derives it from pi1's named
    `CanLift27ArithNonCM`", without "unproved".
  - Its Table D summary (line 967) does not list the new debts.txt name. That list is already incomplete (for
    example `hDGCp`, `PivAutExtends`), so this is not a regression.
  - A one-word "(unproved)" could be added when merging with #32, which edits ROADMAP anyway.
- Minor and not blocking: the debts.txt comment's ASCII "Theta-data" is fine as is.

## 3. No Lean statement or proof changed
- `git diff 99d26ba d6809bb -- '*.lean' ':!Iut.lean'` is empty. The only Lean change is the swapped import line in
  `Iut.lean`.

## 4. CI: green
- Check run "build", workflow "Lean Action CI" (`.github/workflows/lean_action_ci.yml`), run 50694063455 on head_sha
  d6809bbc0d888179f6561a28b426ce473377afa6: status completed, conclusion **success**.

## Required changes
None.

## Summary for the manager (usable as final PR description)

**Wave 8 track A: `PivCoreSelfComm` discharged; `PivAutExtends` proved from `hDGCp` and the j-condition**

Proved (no sorry/axiom/native_decide; CI `lake build --wfail` is green on d6809bb; the `mk_all --check` import check
passes):
- [AbsTopII] Cor 3.3 (i) for C = [(E ∖ {O})/±1] over any field K of characteristic 0 with slim G_K: π₁(C) is
  self-commensurating over G_K (`HemiGen.hemi_selfCommG`, transported to iut's `prCore` as
  `PrimeStrip.selfComm_prCore`). Inputs: the existence half of the rel-isom-DGC over finite extensions of K, and
  j(E) ∉ excJ.
- New generic files:
  - `Cusp/CoverIsoDGCGen.lean`: Lemma G over K.
  - `Cusp/HemiArithGen.lean`: generic copies of curves-jacobian's NumberField-only Hemi layer (Π_X ↪ Π_C, Δ_C slim,
    [−1] as conjugation).
  - `Cusp/HemiSelfCommGen.lean`: Π_C slim; `hemi_selfCommG`.
- At v:
  - `relIsomDGC_finite_of_padic`: hDGCp ⇒ the rel-isom-DGC over every finite extension of K_v.
  - `j_Xv_notMem`.
  - **`pivCoreSelfComm_of_hDGCp : hDGCp → hj → PivCoreSelfComm D v`**.
  - `pivAutExtends_of_hDGCp`.
  - `fieldLiftEtAlg_of_autPreservesNFPoints_hj(_good)`: `FieldLiftEtAlg D v` without the input `PivAutExtends`.

Hypotheses:
- `hDGCp`: the existing MR7 debt (existence half of the rel-isom-DGC over finite extensions of ℚ_p), used only in
  that form.
- `hj : ∀ c ∈ excJ, j(E_F) ≠ c`: the IUT I Def 3.1 j-condition. It is an explicit hypothesis in the same form as in
  MR8 (`DStarCore`, `AutCK`, `HemiSelfComm`).
  - For initial Θ-data, `DStarCore.j_notMem_excJ` proves it for j = 0, 1728 directly. For the two non-CM exceptional
    j, it uses pi1's `AffOrbicurve.CanLift27ArithNonCM`.
  - **That pi1 statement is unproved**: it is a statement-only debt of the dependency, pre-existing since MR8.
  - This PR now tracks it as a named debt in `scripts/debts.txt` (`CanLift27ArithNonCM`, 4 lines, removed by pi1),
    and `Plans/MR9Plan.md` states that `hj` for initial Θ-data rests on it.

Debts:
- `PivCoreSelfComm` is discharged and its line is removed.
- `PivAutExtends` keeps its line (24), because the wave 5–7 reductions still take it as a hypothesis. It is now a
  theorem from hDGCp + hj.
- Newly tracked, not new: `CanLift27ArithNonCM` (pi1, 4).
- Pass-through count increases: hDGCp 31→52, hDGC 326→343 (the generic "over finite extensions of K" form),
  FieldLiftEtAlg 15, DeltaCharacteristic 37, DeltaCharacteristicEt 12, AutPreservesNFPointsAt 7, LocalNFStageConjAt 7.

Still open on this path: `DeltaCharacteristicEt` at V^bad, `AutPreservesNFPoints`, `LocalNFStageConj`,
`FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift`.

Expected conflicts with #32: ROADMAP/Plans/MR9Plan.md and scripts/debts.txt. They are textual only; recount the
debts after merging.

Non-blocking follow-up: derive `CoverIsoDGC`/`hemi_selfComm` from the generic versions, to remove about 400
duplicated lines.

VERDICT: APPROVE d6809bbc0d888179f6561a28b426ce473377afa6
