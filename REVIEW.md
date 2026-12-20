Independent review of lana-agents/iut PR #33 at 99d26ba4ea0c1c6dd50056b4658fd06b36d8b73e

Reviewer: independent agent (orchestra). Diff reviewed: `git diff origin/main...pr33` with main = 03605fb (merge base),
10 files, +1254/−18: new `Cusp/CoverIsoDGCGen.lean`, `Cusp/HemiArithGen.lean`, `Cusp/HemiSelfCommGen.lean`,
`PrimeStrip/LocalCoreSelfComm.lean`; docstrings in `LocalCoreExtend.lean`/`LocalCoverIndex.lean`; `Iut.lean`,
ROADMAP, MR9Plan, debts.txt. (Note: the `FETCH_HEAD`-against-a-stale-`origin/main` diff shows 66 files / 12k lines;
that is only an out-of-date local main, not the PR.)

## 1. Shells / trust escapes — none found
- No `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by`, `unsafe` in added lines.
- No new structure fields. The only theorem hypotheses in the new files are `hDGC` (generic files), `hDGCp` and `hj`
  (at `v`), plus the pre-existing debt inputs passed through in `fieldLiftEtAlg_of_autPreservesNFPoints_hj(_good)`.
- `pivCoreSelfComm_of_hDGCp … : PivCoreSelfComm D v` concludes exactly the definition
  `PivCoreSelfComm D v := ExtendAut.SelfComm (prCore (Xv D v).E)`; nothing is true by definition.

### On `hj : ∀ c ∈ excJ, D.E.j ≠ c` (question 1)
- It is an honest, explicit hypothesis in the long-established MR8 form: the identical binder occurs 32 times on
  main (`DStarCore`, `DStarCKu`, `DStarConj`, `DStarDescent`, `AutCK`, `HemiSelfComm`, `HemiCoreBaseChange`, …). It is
  not a new Prop-valued debt alias.
- **But it is not free for initial Θ-data.** `DStarCore.j_notMem_excJ` is a theorem only *modulo* its argument
  `h27a : AffOrbicurve.CanLift27ArithNonCM`. In pi1 (`Pi1/Orbicurve/EllipticArith.lean`) that is a `def … : Prop`
  whose module docstring says "The statements are not proved here": it is an **unproved named statement (a debt) of
  the dependency pi1**. The cases j = 0, 1728 are proved (`jMod_ne`); only the two non-CM exceptional values need it.
- Tracking: `CanLift27ArithNonCM`/`h27a` has **no line in iut's `scripts/debts.txt`** and is not mentioned in ROADMAP;
  it is listed only in STATUS.md's dependency table ("`CanLift27Arith{CM,NonCM}` statements only"). This gap is
  pre-existing (MR8), not introduced here, so I do not block on it; but the PR text ("derives it from pi1's named
  statement `CanLift27ArithNonCM`") should say plainly that this statement is unproved. The summary below does.
- The proof genuinely needs it: `hemiCore_eq_or_eq_neg_sections` ([CanLift] Prop 2.7, C is a K-core) uses `hj`; and
  the docstring correctly warns that `PivCoreSelfComm` can fail for exceptional j.

## 2. Statements faithful
- `relIsomDGC_finite_of_padic` (question 2): `ForallMLF p P := ∀ L [Field L] [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L], P L`
  (cj `LocAn/ExistsAssembly.lean:99`). The proof builds the ℚ_p-algebra structure on M through K, gets
  `FiniteDimensional ℚ_[p] M` by `Module.Finite.trans`, and applies `hDGCp M`. `RelIsomDGC.Exists M` depends only on
  the field M (and a Prop-valued `CharZero`). So it reads out exactly the existence half over finite extensions of
  K_v. That is an instance of hDGCp, not a strengthening. The `hDGCp` binder has the same form as main's 4 existing
  at-v uses.
- `CoverIsoDGCGen` (question 3): a diff against `CoverIsoDGC.lean` (after removing the `_gen` suffix) shows that only
  `[NumberField _]` is replaced by `[CharZero _] [FiniteDimensional K _] [IsSlimGk _ Ω]`, and
  `hDGC : ∀ k [NumberField k], …` by `hDGC : ∀ M / K finite, …`. The proofs are the same, and the shared lemmas are
  imported, not copied.
- `HemiArithGen`: hypotheses are only the section instances `[CharZero K]`, `[IsSlimGk K Ω']`, alg-closed Ω'. No
  `(h… : …)` arguments at all. Statements: `hemi_arith_orbiEmbG` (open, normal, index 2), `isSlim_ker_hemiPrCG`,
  `hemiInvG_conj`: the faithful generic forms of cj/iut's NF versions.
- `HemiSelfCommGen.hemi_selfCommG : SelfComm (hemiPrK E)` from `hDGC` + `hj`; `isSlim_hemiPiC` is proved from Δ_C slim
  + G_K slim (`slim_G`). The proof follows `HemiSelfComm.hemi_selfComm` step by step (I diffed it). Transport to
  iut's `prCore` (`selfComm_prCore_of_hemi`) goes along the topological isomorphism `genuinePi1HemiEtaleEquiv` and
  `AlgEquiv.autCongr (kbarHemi E)`, with the compatibility `hemiPrK ∘ e = autCongr ∘ prCore` proved
  (`hemiPrK_genuinePi1HemiEtaleEquiv`). Correct.
- `j_Xv_notMem`: `(Xv D v).E = D.E.map (F → K_t → K_v)` and `map_j`: correct and non-degenerate.

## 3. Build
- **BLOCKER: the repo validation (`.orchestra/validation.sh`) fails at its first step.** The import check
  (`lake exe mk_all --lib Iut --git --check` on `Iut.lean` without its header) reports *"The file 'Iut.lean' is out of
  date: run `lake exe mk_all --git` to update it"*. Cause: in `Iut.lean` the PR inserts
  `import Iut.Reconstruction.Cusp.HemiArithGen` *after* `…Cusp.HemiCoreBaseChange` (line 551). Sorted order needs it
  *before* (`HemiA… < HemiC…`). Main `03605fb` passes the same check ("No update necessary"). I swapped lines
  550/551 in a scratch worktree, and the check then passes. `Iut4Sec1.lean` passes. `shell_lint.sh --ratchet` passes
  at head. The PR's GitHub CI does not run this import check, which is why it is green.
- PR CI run 50685478746 on **head 99d26ba** (the commit message still says "pending"; it has since finished):
  conclusion **success**, `lake build --wfail`, ✔ CoverIsoDGCGen, HemiArithGen, HemiSelfCommGen, LocalCoreSelfComm;
  "Build completed successfully (12559 jobs)".
- `scripts/shell_lint.sh --debts` passes locally at head.

## 4. Debt counts (question 4), recounted with `git grep -cw` at main 03605fb vs 99d26ba
| name | main | PR | debts.txt |
|---|---|---|---|
| PivCoreSelfComm | 6 (line) | 10 occurrences, **line removed** | — |
| PivAutExtends | 19 | 24 | 24 |
| hDGC | 326 | 343 | 343 |
| hDGCp | 31 | 52 | 52 |
| FieldLiftEtAlg | 12 | 15 | 15 |
| DeltaCharacteristic | 36 | 37 | 37 |
| DeltaCharacteristicEt | 11 | 12 | 12 |
| AutPreservesNFPointsAt | 5 | 7 | 7 |
| LocalNFStageConjAt | 5 | 7 | 7 |
- The remaining `PivCoreSelfComm` occurrences: the def, docstrings, the new theorem's conclusion, and the
  pre-existing reductions `pivAutExtends_of_core`/`pivAutExtends_of_selfComm` taking it as a hypothesis. That is
  fine now that it is a theorem. There is no other consumer.
- hDGC +17 are the generic `∀ M / K finite` hypotheses of the new generic files. They are weaker than or equal to the
  old use and are discharged at v from hDGCp. hDGCp +21 are hypotheses and docstrings at v. These are pass-throughs,
  not consumers of a stronger form. The other increases are the two `_hj` pass-through theorems.

## 5. Conventions / duplication
- `HemiArithGen` (~350 lines) copies cj NF-only sections, because cj cannot be edited from iut. This is acceptable
  and documented. **Non-blocking follow-up:** `CoverIsoDGC.lean` and `HemiSelfComm.hemi_selfComm` (both in iut)
  could now be derived from the `_gen`/`G` versions, removing about 400 duplicated lines; and the cj Hemi layer
  could be generalised upstream.
- **Non-blocking follow-up:** add a debts.txt line (or ROADMAP open-inputs entry) for pi1's
  `CanLift27ArithNonCM` (`h27a`), which the `hj` hypotheses rest on for initial Θ-data.
- Expected conflicts with PR #32 (wave 8 track B), checked with `git merge-tree`: textual only, in `ROADMAP.md`,
  `Plans/MR9Plan.md` and `scripts/debts.txt`. #32 changes no debt counts (its debts.txt edit is a comment next to
  the `PivCoreSelfComm` line, which this PR deletes: keep the deletion and #32's reworded comment). Recount after
  the merge.

## 6. PR description
The PR body is stale ("work in progress, nothing proved yet"). The last commit message is accurate except that (a)
its CI line is outdated (CI is now green on 99d26ba), and (b) it does not say that `CanLift27ArithNonCM` is unproved.
Use the text below.

## Required changes

1. `Iut.lean`: move `import Iut.Reconstruction.Cusp.HemiArithGen` to just before
   `import Iut.Reconstruction.Cusp.HemiCoreBaseChange` (just after `…Cusp.GaloisConj`), or regenerate it with
   `lake exe mk_all --git` and keep the copyright header. Then re-run `.orchestra/validation.sh` (its import check
   fails at 99d26ba). The mathematical content is approved as is. After this one-line fix, a re-review only needs to
   confirm the diff and a green validation and CI.

## Summary for the manager (usable as final PR description)

**Wave 8 track A: `PivCoreSelfComm` discharged; `PivAutExtends` proved from `hDGCp` and the j-condition**

Proved (no sorry/axiom/native_decide; CI `lake build --wfail` green on 99d26ba):
- [AbsTopII] Cor 3.3 (i) for C = [(E ∖ {O})/±1] over any field K of characteristic 0 with slim G_K: π₁(C) is
  self-commensurating over G_K (`HemiGen.hemi_selfCommG`, transported to iut's `prCore` as
  `PrimeStrip.selfComm_prCore`). Inputs: the existence half of the rel-isom-DGC over finite extensions of K, and
  j(E) ∉ excJ. New generic files: `Cusp/CoverIsoDGCGen.lean` (Lemma G over K), `Cusp/HemiArithGen.lean` (generic
  copies of curves-jacobian's NumberField-only Hemi layer: Π_X ↪ Π_C, Δ_C slim, [−1] as conjugation),
  `Cusp/HemiSelfCommGen.lean` (Π_C slim; `hemi_selfCommG`).
- At v: `relIsomDGC_finite_of_padic` (hDGCp ⇒ the rel-isom-DGC over every finite extension of K_v),
  `j_Xv_notMem`, **`pivCoreSelfComm_of_hDGCp : hDGCp → hj → PivCoreSelfComm D v`**, `pivAutExtends_of_hDGCp`, and
  `fieldLiftEtAlg_of_autPreservesNFPoints_hj(_good)` (`FieldLiftEtAlg D v` without the input `PivAutExtends`).

Hypotheses:
- `hDGCp`: the existing MR7 debt (existence half of the rel-isom-DGC over finite extensions of ℚ_p), used only in
  that form.
- `hj : ∀ c ∈ excJ, j(E_F) ≠ c`: the IUT I Def 3.1 j-condition, an explicit hypothesis in the same form as in MR8
  (`DStarCore`, `AutCK`, `HemiSelfComm`). For initial Θ-data, `DStarCore.j_notMem_excJ` proves it for j = 0, 1728
  and, for the two non-CM exceptional j, from pi1's `AffOrbicurve.CanLift27ArithNonCM`. **That pi1 statement is
  unproved** (a statement-only debt of the dependency) and has no line in `scripts/debts.txt`. This is pre-existing
  from MR8.

Debts:
- `PivCoreSelfComm` is discharged and its line is removed.
- `PivAutExtends` keeps its line (24), because the wave 5–7 reductions still take it as a hypothesis. It is now a
  theorem from hDGCp + hj.
- No new named debt.
- Pass-through count increases: hDGCp 31→52, hDGC 326→343 (the generic "over finite extensions of K" form),
  FieldLiftEtAlg 15, DeltaCharacteristic 37, DeltaCharacteristicEt 12, AutPreservesNFPointsAt 7, LocalNFStageConjAt 7.

Still open on this path: `DeltaCharacteristicEt` at V^bad, `AutPreservesNFPoints`, `LocalNFStageConj`,
`FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift`.

Expected conflicts with #32: ROADMAP.md, Plans/MR9Plan.md and scripts/debts.txt. They are textual only; recount the
debts after merging.

Non-blocking follow-ups:
1. Add a debts.txt/ROADMAP entry for `CanLift27ArithNonCM` (`h27a`).
2. Derive `CoverIsoDGC`/`hemi_selfComm` from the generic versions, to remove the duplication.

Required changes (repeated):
1. Fix the import order in `Iut.lean` (`Cusp.HemiArithGen` must come before `Cusp.HemiCoreBaseChange`). The
   validation's `mk_all --check` fails at 99d26ba.

VERDICT: CHANGES NEEDED
