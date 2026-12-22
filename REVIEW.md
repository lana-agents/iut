# Delta review of PR #35 after conflict resolution (a4fcb10 → bb0ebb5)

## Delta findings

- `bb0ebb5` is a merge of main (`3cc0f46`) into the previously approved `a4fcb10`.
- **Lean declarations.** `git diff 3cc0f46 bb0ebb5` (PR vs main) touches only Iut.lean, ROADMAP.md, MR9Plan.md, debts.txt,
  `LocalAbsGCConst.lean`, `ConstKummerConj.lean`. The added/removed lines of the non-debts part equal the PR's own diff
  against the merge base `c09a0bb` line for line; the Lean files are identical to the PR's. No Lean declaration lost or changed,
  and main's #36/#37 files (DeltaCharEt, LocalNFDescent, DecompIsoAutGen) and CI/scripts are untouched.
- **Iut.lean**: main's DeltaCharEt, LocalNFDescent, DecompIsoAutGen imports and the PR's LocalAbsGCConst, ConstKummerConj
  imports all present. `scripts/check_root_imports.sh` passes (exit 0).
- **ROADMAP / MR9Plan**: only additions relative to main (no `-` lines in MR9Plan; one `+` bullet in ROADMAP); tracks A, B, C all kept.
- **debts.txt**: main's lines (hDGC 348, hDGCp 60, DeltaCharacteristic 40, FieldLiftEtAlg 18, DeltaCharacteristicEt 21, AutPreservesNFPoints(At), GkHomRank*, DeltaHomRankEt) kept;
  PR's changes on top: LocalNFStageConj 12→16, At 12→13, LocalConstKummer 9→21, At 4→5, new LocalAbsGCConst 8 / At 4, plus one explanatory comment.
  The resolver's recount is consistent with the PR's pre-merge extras (+4, +1, +12, +1).
  `scripts/shell_lint.sh --debts` passes (exit 0) at bb0ebb5.
- **CI** on bb0ebb5: check-runs `changes`, `import-order`, `build` success (run 50941561606); lake-cache-* jobs skipped (as expected on a PR).
  I did not recompile locally: no Lean source differs from the approved, CI-green state beyond main's own merged content.

## Summary for the manager (usable as the final PR description)

Wave 10 track A of the `FieldLiftEtAlg` chain (MR9). This PR reduces `LocalConstKummer` to a published theorem.
That is a reduction, not a discharge.

**New named debt** `LocalAbsGCConst p k E₀` (+ `LocalAbsGCConstAt D v`), in `PrimeStrip/LocalAbsGCConst.lean`.
For the Δ-preserving, NF-point permuting automorphisms αX of the Galois model of `(E₀ ∖ {O})_k` (`k/ℚ_p` finite,
`E₀` over a number field), there is a field automorphism `s` of `k̄` with `s(g·z) = αX(g)·s(z)`. This is the
constant-field part of the absolute p-adic Grothendieck conjecture for hyperbolic curves of Belyi type:
Mochizuki, *Absolute anabelian cuspidalizations of proper hyperbolic curves*, J. Math. Kyoto Univ. 47 (2007).
In the author's revised version this is Cor 2.12, with Def 2.9 and Rem 2.13.2 (genus ≤ 1 over a number field ⇒
Belyi type). In the journal numbering it is Cor 2.3, Def 2.3 and Rem 31. `(E₀ ∖ {O})_k` is even of strictly Belyi
type, via `E ∖ E[2]`. The new debt is not formally weaker than `LocalConstKummer`: the content moved into the
published theorem. It is not proved here.

**Proved** (no sorry/axiom/native_decide):
- New generic file `Thm19/ConstKummerConj.lean`, for a field automorphism `s` of `k̄` compatible with αX:
  - `gkConj` (`ψ = s(·)s⁻¹` on `G_k`, with `piToGk_gkConj`);
  - `kbarMuAut` and `zHatConj` (`s` on `μ_n` and on `Ẑ(1)`, αX-equivariant);
  - `mk_eq_one_of_isMulCoboundary_proj` and `eq_of_map_proj` (`H¹(Π_U, Ẑ(1))` is detected on the `μ_n` components);
  - **`constH1Iso_kummerMapZHat_const`** (`constH1Iso αX ψ χ` maps `κ_K(c)` to `κ_{ψ(K)}(s c)`, by explicit Kummer
    cocycles);
  - `ratClosureRestrict`, `kummerConstCompatConst_of_kbarConj` and **`exists_constKummer_of_kbarConj`** (the
    conclusion of `LocalConstKummer`).
- In `PrimeStrip/LocalAbsGCConst.lean`: **`localConstKummer_of_localAbsGCConst`**,
  `localNFStageConj_of_localAbsGCConst` (directly, by restricting `s` to Q̄), and both forms at `v`.

**Debts.**
- None discharged.
- Added: `LocalAbsGCConst` (8) and `LocalAbsGCConstAt` (4).
- Count changes: `LocalConstKummer` 9 → 21, `LocalConstKummerAt` 4 → 5, `LocalNFStageConj` 12 → 16,
  `LocalNFStageConjAt` +1. All of these are conclusions and docstrings, not consumers. After the merge with main (#36, #37),
  `LocalNFStageConjAt` is 13 (main's 12 plus the PR's +1).
- Still open on the `FieldLiftEtAlg` path: `AutPreservesNFPoints(At)`, `DeltaCharacteristicEt` at V^bad,
  `LocalAbsGCConst(At)`, `hDGCp`, `hj`.
- Cor 2.12 needs no NF-point premise. A debt without that premise would also give `LocalNFConj` directly and bypass
  `AutPreservesNFPoints`. That is left to the lead.

**Checks.**
- CI green on `bb0ebb5` (run 50941561606, all checks); `--debts` lint and root-import check pass locally.

VERDICT: APPROVE bb0ebb578e8accefcb0121da48074cf728dedf9e
