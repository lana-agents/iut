Independent review of lana-agents/iut PR #32 at 58aeee29aa153053d484f64f5b2cea402c38a02a

Scope: all of `git diff origin/main...58aeee2` (19 files, +1041/−44; main = cd1f07c, which includes #33 and is an
ancestor of the head). The PR body is stale. I reviewed against the final status in the head commit message.

## 1. Shells and trust escapes: none found
- No `sorry`, `admit`, `axiom`, `native_decide`, `opaque` or `implemented_by` on any added line. The build runs
  with `warn.sorry = false`, so I checked this with grep, not with the build.
- No new structure fields. The new `def`s that are Props (`MapsNFDecomps`, `StageConjEquivariant`,
  `KummerConstCompat`) are used only as hypotheses of generic transfer theorems. That is legitimate there: they are
  the properties being transported, not results that should have been proved.
- The only new hypotheses standing in for unproved content are the named debts `LocalNFConstKummer` and its `At`
  alias. Both are tracked in `scripts/debts.txt`.
- `StagePadic.lean` takes **no** debt hypotheses: no `hDGCp`, no rel-isom-DGC. Everything is proved from main's
  `jacDivFree_padic` and the new `jacDivFree_padicExt'`. The only extra input is `htf : IsTorallyKummerFaithful k`
  in `exists_kummerMapZHat_eq_of_isNFKummerTest_padic`. It is redundant, since it is provable (for `k : Type` by
  the new `isTorallyKummerFaithful_of_finite_padic`; the lemma is stated universe-polymorphically, hence the
  explicit argument), and it is not a debt. The citation [AbsTopIII] Prop 1.8 (i) / Thm 1.9 (d) "at one stage" is
  accurate. So are Prop 1.6 (ii) for `U_K` and [GalSect] Thm 1.3 (i) / [LocAn] Thm C for rational points of `U`
  and of `U_K`.

## 2. Statements
- **Generalisations (RecOrd, TripleIso, RecPoints, OrdMatch, RecTripleIso, NFConstEquiv, GalEquiv,
  KummerRangeG.ofG_kummerMapZHat):** `[NumberField k]` is replaced by `[Fact (IsTorallyKummerFaithful k)]`. Main
  already has the instance `fact_isTorallyKummerFaithful_numberField` (NFTransition.lean:596), so number-field
  callers are unaffected. Each instance is strictly weaker than `NumberField`, and no conclusion changed.
  - In CycloBridge and AutConj (Bridge/Iso), `[NumberField K]` becomes
    `[CharZero K] [IsSlimGk K Ω] (+ [CycNoExponent K Ω 3] in AutConj, omitted where unused)`.
  - All three classes have number-field instances in curves-jacobian: `isSlimGk_numberField` and
    `cycNoExponent_numberField`.
  - The `@isoOfAutX`/`@gkIso_isoOfAutX` call sites were adjusted by two `_`.
  - Nothing is weakened, and no instance is required that is unavailable at the call sites. The green
    `lake build --wfail` confirms this for every caller.
- **NFTestTransport, NFConstQbar, NFConjAssembly:** the proofs are genuine (I read them in full).
  - `coe_galois_of_kummerConstCompat` really carries out the `nfConst_galois` argument: two applications of
    `ofG_stageConj_eq`, then `kummerNF_injective`.
  - **Removed argument `z`:** harmless. It was an unused explicit `algebraicClosure ℚ _` argument that appeared
    in no hypothesis and not in the conclusion. Its only caller passed `_`. The statement is otherwise identical.
- **`LocalNFConstKummer`:** its premise is verbatim that of `LocalNFStageConj`; only the conclusion `NFConj …` is
  replaced. It is not vacuous and not trivially satisfiable:
  - Taking `H = 1` fails `KummerConstCompat`, because `kummerNF` is injective.
  - Taking `H = id` would need lifts of `αX(q)` acting like those of `q` at a stage.
  - It is the local analogue of the global data (`h1LimCycloEquiv` with `h1Congr_stageConj`, and `nfRingEquiv` on
    the constants), so it is plausible.
  - `localNFStageConj_of_localNFConstKummer`, `localNFConstKummer_of_ringEquiv` and the `At` transport are proved.
  - The honest scope ("content MOVED, not formally weaker") is stated consistently in the module doc, the
    debts.txt comment, the ROADMAP and the MR9Plan.

## 3. Build
- Head 58aeee2 is an empty commit: its tree 8137487 is identical to the tree of 0298358.
- CI run 50729730561 on 0298358 finished **success** with `lake build --wfail` ("Build completed successfully
  (12564 jobs)"). It built all five new modules (NFTestTransport, StagePadic, NFConstQbar, NFConjAssembly,
  LocalNFConstKummer).
- The CI run on the head itself (50743945806) was still in progress when this review was written. Its tree is
  identical, so it builds the same code.

## 4. Debts, imports, merge
- `scripts/shell_lint.sh --debts` passes on the head. Recounted by hand with `grep -rw` over Iut:
  - `LocalNFConstKummer`: 6
  - `LocalNFConstKummerAt`: 3
  - `LocalNFStageConj`: 11 (was 10)
  - `LocalNFStageConjAt`: 8 (was 7)

  All four match `debts.txt`, and the +1s are the two new reduction conclusions.
- `lake exe mk_all --lib Iut --git --check` on Iut.lean minus its 6-line header: "No update necessary". I ran this
  locally; CI does not run it.
- Merge of #33: main cd1f07c is an ancestor of the head. Among the files #33 touched, the PR changes only Iut.lean
  (+5 imports), ROADMAP.md, MR9Plan.md and debts.txt, and none of these changes removes #33 content.
  - The ROADMAP entry for #33 gains ", which is **UNPROVED** in pi1: a statement-only hypothesis, tracked in
    `debts.txt`" about `CanLift27ArithNonCM`. This is deliberate (merge commit message) and matches main's
    debts.txt.
  - The #31 wording/count fixes in ROADMAP/MR9Plan/debts.txt match my #31 review: `LocalNFConj` 12→14 comes from
    the wording-fix docstrings, `PivAutExtends` is 17→19.

## 5. Description and conventions (non-blocking nits)
- a. The PR body on GitHub is stale ("work in progress"). Replace it with the summary below.
- b. The ROADMAP wave 8 B entry still contains the first-session sentence "**Not proved:** … the constants on
  `\bar{ℚ}` …". The continuation then proves the constants steps (`qbarRestrict`, `nfConst_galois`/`kbarRestrict`
  analogues). Likewise, item 3 (C) of the MR9Plan "What remains" survey is now largely done. Wording could be
  updated in a follow-up.
- c. `Iut.Reconstruction.Thm19.qbarRestrict` (NF-portion isos) shares its name with
  `Iut.Multiradial.PrimeStrip.qbarRestrict` and `HodgeTheater.qbarRestrict`. These are different maps, so this is
  not duplication, but a call site needed full qualification.
- d. The StagePadic lemmas have no callers yet (infrastructure for the local chain), as the description says.

## Summary for the manager (usable as the final PR description)

**Wave 8 track B (MR9, `FieldLiftEtAlg` critical path): `LocalNFStageConj` reduced to the new named debt
`LocalNFConstKummer`; nothing discharged.**

Proved (sorry/axiom-free, no new hypotheses besides the new named debt):
- `Thm19/NFTestTransport.lean` (generic, char 0): `MapsNFDecomps`, `restrictTrivAt_h1Congr`,
  `restrictNontrivAt_h1Congr`, `isNFKummerTest_h1Congr` (the NF-Kummer test of [AbsTopIII] Prop 1.8 (i) is
  carried along `h1Congr`), `exists_pow_eq_kummer_h1Congr`.
- `Thm19/StagePadic.lean`: Jacobian inputs of the stages over finite extensions of ℚ_p. No debt inputs (no
  `hDGCp`).
  - `jacDivFree_padicExt'`, `jacDivFree_padic_intermediate`, `isKummerFaithfulJac_stage_curve_padic`
  - `eta_eq_one_iff_principal_constExt_padic` (Prop 1.6 (ii) for `U_K`)
  - `placeOfF_eq_of_range_decompToPi_le_conj_padic`, `placeOfF_eq_of_ratSectionGk_conj_constExt_padic`
    ([GalSect] Thm 1.3 (i) / [LocAn] Thm C)
  - `exists_kummerMapZHat_eq_of_isNFKummerTest_padic` (Prop 1.8 (i) with Thm 1.9 (d) at one stage)
- Generalisations, with no statement weakened and number-field callers unaffected via the existing instances
  `fact_isTorallyKummerFaithful_numberField`, `isSlimGk_numberField` and `cycNoExponent_numberField`:
  - the generic sections of RecOrd, TripleIso, RecPoints, OrdMatch, RecTripleIso, NFConstEquiv, GalEquiv and
    `ofG_kummerMapZHat` now need only a torally Kummer-faithful `k`;
  - CycloBridge (`bridgeIso`, `gkIso`, `cycloIso`) and AutConj (`isoOfAutX`) hold over char-0 `K` with slim `G_K`.
- `Thm19/NFConstQbar.lean`: `constQ`, `qbarRestrict` (ring isos of NF-portions restrict to Q̄, any base field).
- `Thm19/NFConjAssembly.lean` (generic, torally Kummer-faithful `k`):
  - `StageConjEquivariant`, `KummerConstCompat`;
  - `coe_galois_of_kummerConstCompat` and `exists_qbarConj_of_kummerConstCompat` (the `nfConst_galois` /
    `kbarRestrict` steps for one curve, constants in Q̄);
  - `kummerConstCompat_qbarRestrict`, `isTorallyKummerFaithful_of_finite_padic`, `qbarKbarEquiv`.
- `PrimeStrip/LocalNFConstKummer.lean`: `localNFStageConj_of_localNFConstKummer`,
  `localNFConstKummer_of_ringEquiv`, `localNFStageConjAt_of_localNFConstKummerAt`.

New named debt `LocalNFConstKummer p k E₀` (and `LocalNFConstKummerAt D v`):
- **Premise:** every Δ-preserving, NF-point-permuting automorphism αX of the Galois model of (E₀ ∖ {O})_k, with
  k/ℚ_p finite. This is the premise of `LocalNFStageConj`.
- **Conclusion:** there exist a map H of lim_V H¹(Π_V, Ẑ(1)) intertwining the stage conjugations along αX, and
  σ ∈ Aut(Q̄) with κ(σc) = H(κc) on algebraic numbers.
- It implies `LocalNFStageConj` but is **not** formally weaker: the content of the local lift data,
  `h1LimCycloEquiv` and the local `RecTripleIso` moved into it.

Debts (lint exact):
- added: `LocalNFConstKummer` 6, `LocalNFConstKummerAt` 3
- changed: `LocalNFStageConj` 10→11, `LocalNFStageConjAt` 7→8 (conclusions of the reductions)
- none discharged
- still open: `LocalNFStageConj` (now a conclusion of `LocalNFConstKummer`), `AutPreservesNFPoints` (+At),
  `FieldLiftEtAlg`, `FieldLift`, `PFixedLift`, `TauLift`

Also included:
- the #31 documentation fixes (debts.txt merge comment, Wave 7 counts, duplicated ROADMAP phrase);
- a merge of main (#33), whose ROADMAP entry now notes that pi1's `CanLift27ArithNonCM` is unproved.
- In the last round, an unused explicit argument `z` was dropped from `coe_galois_of_kummerConstCompat`;
  the statement is otherwise unchanged.

CI: `lake build --wfail` green on 0298358 (run 50729730561), whose tree is identical to the head 58aeee2.
`mk_all --check` passes (run locally).

VERDICT: APPROVE 58aeee29aa153053d484f64f5b2cea402c38a02a
