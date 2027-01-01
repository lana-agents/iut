/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.DivLineDecomp
import Iut.EtaleTheta.GaussPointAction
import Iut.Multiradial.MonoTheta.ThetaRootV
import Iut.Multiradial.PrimeStrip.XvTorsion
import Iut.Util.SkipPremiseIndex

/-!
# `DecompOrdV` is proved: the decomposition group of the Gauss point (MR30 Phase I, WP-DOV)

WP-DLO (`MonoTheta/DivLineDecomp.lean`) reduced the last unpublished input of the
cyclotomic-rigidity chain to the named statement `DecompOrdV hv`: some valuation subring `V'` of
`Ω_v` over `O_v` such that for every `j` some `h ∈ geomDecomp (DGv D v) V'` moves `Q_{N_j}` by a
point of additive order `≥ N_j` (`N_j = 2(j+1)`). This file **proves** it (`decompOrdV`), with no
named hypothesis, so `DecompOrdV` is no longer a debt.

## The construction (`EtaleTheta/Gauss*.lean`, `Util/Gauss*.lean`, `Util/SpectralClosure.lean`)

* `C = GC K_v`: the completion of `Frac(K̄_v[w^ℚ])` for the Gauss norm `‖∑ a_r w^r‖ = max ‖a_r‖`
  (multiplicative: `GaussAlg.gauss_mul`); `K̄_v` carries the spectral norm.
* `K_v(E) → C`: evaluation at the point `P₀` of `E(C)` whose coordinates in the Tate model
  `C_v • E = E_q` are `(X(w), Y(w))` (tate-curves-theta's Tate parametrisation); injective because
  `X(w)` is transcendental over `K_v` (`transcendental_X`: `‖X(w) − w/(1−w)²‖ ≤ ‖q‖ < 1` while
  `w/(1−w)²` is at distance `≥ 1` from `K̄_v`). In the language of Berkovich spaces: `P₀` is the
  generic point of the Gauss circle `|u| = 1` of the skeleton of `E_v^{an} = 𝔾_m^{an}/q^ℤ` (this
  description is not formalised; only the construction is).
* `ι : Ω_v → C̄` extends it; **`V' = Vg = ι⁻¹(spectral unit ball of C̄)`**, over `O_v`.
* For `N > 0`: a character `χ_N : ℚ → μ_∞(K̄_v)` with `χ_N(1) = 1`, `χ_N(1/N)` primitive (Baer's
  criterion), the isometric automorphism `σ_N : w^r ↦ χ_N(r) w^r` of `C` (fixing `K̄_v` and `w`,
  hence `ι(K_v(E))`), its extension `σ̄_N` to `C̄` (isometric for the spectral norm), and the
  pull-back **`h_N ∈ Aut(Ω_v/K_v(E))`** with `ι ∘ h_N = σ̄_N ∘ ι` (`GaussPoint.hAut`).
* `h_N` preserves `V'`, fixes `K̄_v`, and `ι(h_N(Q_n) − Q_n)` is the point of the Tate point of
  `χ_N(1/n)` (`iotaP_divCoc`: `ι(Q_n) = R + T` with `R` the Tate point of `w^{1/n}`, `T`
  `n`-torsion with coordinates in `K̄_v`); so `h_N(Q_N) − Q_N` has order exactly `N`
  (`addOrderOf_divCoc`), and `h_N(Q_ℓ) − Q_ℓ` is the point of `χ_N(1/ℓ) ∈ μ_ℓ(K_v)`, which lies in
  `M = μ_ℓ` (the graph line; `IsThetaRootModel`, a condition of the Θ-data at `v ∈ V^bad`), so
  `h_N ∈ H` of `X̲_v` (`galHom_hK_mem_Hgp`).

**Inputs actually used** (of `D` and `v`): `K_v` (complete, `‖2‖ = 1`: the residue
characteristic at `v ∈ V^bad` is odd), the curve `E_v = (Xv D v).E` with its Tate structure
`tateS hv` (`t`, `C_v`, `hC`, and the pinning `iso_x`, `iso_y` of the uniformisation, only to
identify `M` with Tate points), `ℓ = (Xv D v).level`, `M = (Xv D v).M` with `M = graphLine ℓ` and
`|M| = ℓ`. No fibre functor, tempered group, `η`, or named hypothesis. The valuation `V'` and the
elements `h_N` are constructed by choices (`IsAlgClosed.lift`, `IsAlgClosure.equiv`, Baer
extension); the statement does not depend on them.

**Consequences** (pass-through, no new debt): `divLineOrdV` (`DivLineOrdV` from `PivCountable`,
`PivGalSurj`), `thetaCommTempV_of_pi`, `etThCor219Cyc_thetaClassV_of_pi`.
-/

open CategoryTheory TemperedFundamentalGroups TemperedFundamentalGroups.Kummer Pi1.Orbifold
  AffOrbicurve KummerTheory KummerTheory.Curve WeierstrassCurve TateCurvesTheta

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField
  Iut.Anabelian Iut.Anabelian.Genuine Iut.EtaleTheta.DivCocycle Iut.EtaleTheta.GaussPoint
  Iut.EtaleTheta.GaussTate

attribute [local instance low] Classical.propDecidable

/-! ### The generic statement -/

section Generic

variable {k : Type} [NontriviallyNormedField k] [CompleteSpace k] [IsUltrametricDist k]
  [CharZero k] (h2 : ‖(2 : k)‖ = 1) (t : TateParameter k) {E : WeierstrassCurve k}
  {Cv : VariableChange k} (hC : Cv • E = t.tateCurve) [E.IsElliptic]

/-- **The geometric decomposition group of the Gauss valuation** (proved, generic): `Vg` lies over
the unit ball of `k`, and for every `N > 0` some `h ∈ geomDecomp Vg` of `(E, ℓ, M, false)` moves
`Q_N` by a point of order `N`, provided every `ℓ`-th root of unity of `K̄` comes from `k` (`hμ`)
and `M` contains the points of the Tate points of `μ_ℓ(k)` (`hM`). -/
theorem exists_geomDecomp_gauss {ℓ : ℕ} (hℓ : 0 < ℓ) (M : AddSubgroup E.toAffine.Point)
    (hμ : ∀ z : (KBar k)ˣ, z ^ ℓ = 1 →
      ∃ ζ : kˣ, Units.map (algebraMap k (KBar k)).toMonoidHom ζ = z)
    (hM : ∀ ζ : kˣ, ζ ^ ℓ = 1 → ∃ T ∈ M, pointMap E (algebraMap k (GC k)) T =
      (PsiA hC (GC k)).symm
        (tpA t (tame_GC k h2) (Units.map (algebraMap k (GC k)).toMonoidHom ζ))) :
    ∃ V' : ValuationSubring (Ω E), (∀ a : k, algebraMap k (Ω E) a ∈ V' ↔ ‖a‖ ≤ 1) ∧
      ∀ N : ℕ, 0 < N → ∃ h : geomDecomp (galoisData E ℓ M false) V',
        N ≤ addOrderOf (divCoc E N ((h : (galoisData E ℓ M false).H) :
          Ω E ≃ₐ[K₀ k (xG E)] Ω E)) := by
  refine ⟨Vg h2 t hC, mem_Vg_algebraMap h2 t hC, fun N hN => ?_⟩
  have hH : hK h2 t hC hN ∈ (galoisData E ℓ M false).H :=
    Subgroup.mem_comap.2 (galHom_hK_mem_Hgp h2 t hC hN hℓ M hμ hM)
  have hfix : hK h2 t hC hN ∈ fixRGal (galoisData E ℓ M false) := by
    refine Subgroup.mem_iInf.2 fun r => ?_
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
    exact TateChar.fix_R_of_mem_HL (galoisData E ℓ M false) hH r
  have hdec : hK h2 t hC hN ∈ decompGal (Vg h2 t hC) := fun x => hN_mem_Vg_iff h2 t hC hN x
  have hker : (⟨hK h2 t hC hN, hH⟩ : (galoisData E ℓ M false).H) ∈
      (hToGk (galoisData E ℓ M false)).ker := by
    rw [MonoidHom.mem_ker]
    refine AlgEquiv.ext fun x => (algebraMap (kbar k (Ω E)) (Ω E)).injective ?_
    rw [algebraMap_hToGk_apply, AlgEquiv.one_apply]
    exact hN_fix_integral h2 t hC hN ((mem_algebraicClosure_iff').1 x.2)
  refine ⟨⟨⟨hK h2 t hC hN, hH⟩, Subgroup.mem_inf.2
    ⟨Subgroup.mem_comap.2 (Subgroup.mem_inf.2 ⟨hfix, hdec⟩), hker⟩⟩, ?_⟩
  exact (addOrderOf_divCoc h2 t hC hN).ge

end Generic

/-! ### Instantiation at `v ∈ V^bad` -/

section Genuine

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-- `K_v` as a nontrivially normed field (`0 < ‖q_v‖ < 1`); not an instance. -/
abbrev kvNT : NontriviallyNormedField (Kv D v) :=
  NontriviallyNormedField.ofNormNeOne ⟨((tateS hv).t.q : Kv D v), (tateS hv).t.q.ne_zero,
    (tateS hv).t.norm_lt_one.ne⟩

lemma norm_eq_one_of_pow_eq_one {K : Type*} [NormedField K] {u : K} {n : ℕ} (hn : 0 < n)
    (h : u ^ n = 1) : ‖u‖ = 1 := by
  have h' : ‖u‖ ^ n = 1 := by rw [← norm_pow, h, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h'

lemma M_eq_graphLine : (Xv D v).M = (tateS hv).graphLine (Xv D v).level := by
  have h := (isThetaRootModel_Xv hv)
  rw [h.1.2.1]
  exact h.2

/-- **`μ_ℓ(K̄_v)` comes from `K_v`** (proved: the graph line `M` has `ℓ` elements and is the image
of `μ_ℓ(K_v)`, so `μ_ℓ(K_v)` has `≥ ℓ`, hence exactly `ℓ` elements). -/
theorem mu_Xv : letI := kvNT hv
    ∀ z : (KBar (Kv D v))ˣ, z ^ (Xv D v).level = 1 →
      ∃ ζ : (Kv D v)ˣ, Units.map (algebraMap (Kv D v) (KBar (Kv D v))).toMonoidHom ζ = z := by
  letI := kvNT hv
  intro z hz
  set ℓ := (Xv D v).level
  have hℓ : 0 < ℓ := level_pos_Xv
  haveI : NeZero ℓ := ⟨hℓ.ne'⟩
  -- `μ_ℓ(K_v) ↠ M`
  let f : rootsOfUnity ℓ (Kv D v) → (Xv D v).M := fun ξ =>
    ⟨(tateS hv).ofUnit (ξ : (Kv D v)ˣ), by
      rw [M_eq_graphLine hv]
      exact ⟨ξ, (mem_rootsOfUnity _ _).1 ξ.2, rfl⟩⟩
  have hf : Function.Surjective f := by
    rintro ⟨P, hP⟩
    rw [M_eq_graphLine hv] at hP
    obtain ⟨u, hu, rfl⟩ := hP
    exact ⟨⟨u, (mem_rootsOfUnity _ _).2 hu⟩, rfl⟩
  have h1 : ℓ ≤ Nat.card (rootsOfUnity ℓ (Kv D v)) := by
    have := Nat.card_le_card_of_surjective f hf
    rwa [card_M_Xv] at this
  let g := restrictRootsOfUnity (algebraMap (Kv D v) (KBar (Kv D v))) ℓ
  have hg : Function.Injective g := fun a b hab => by
    apply Subtype.ext
    apply Units.map_injective (algebraMap (Kv D v) (KBar (Kv D v))).injective
    exact congrArg Subtype.val hab
  have h2 : Nat.card (rootsOfUnity ℓ (KBar (Kv D v))) ≤ Nat.card (rootsOfUnity ℓ (Kv D v)) :=
    (card_rootsOfUnity ..).trans h1
  obtain ⟨ξ, hξ⟩ := (hg.bijective_of_nat_card_le h2).2 ⟨z, (mem_rootsOfUnity _ _).2 hz⟩
  exact ⟨ξ, congrArg Subtype.val hξ⟩

/-- A unit of norm `1` of `K_v` in `q^ℤ` is `1`. -/
lemma offOrbit_of_pow_eq_one {ζ : (Kv D v)ˣ} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1)
    (hζ1 : ζ ≠ 1) : ∀ m : ℤ, (((tateS hv).t.q : Kv D v)) ^ m * (ζ : Kv D v) ≠ 1 := by
  intro m hm
  have hn1 : ‖(ζ : Kv D v)‖ = 1 := norm_eq_one_of_pow_eq_one hn (by
    rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one])
  have hq := (tateS hv).t.norm_lt_one
  have hq0 := (tateS hv).t.norm_q_pos
  have hnorm : ‖((tateS hv).t.q : Kv D v)‖ ^ m = 1 := by
    have := congrArg norm hm
    rwa [norm_mul, norm_zpow, hn1, mul_one, norm_one] at this
  have hm0 : m = 0 := by
    rcases lt_trichotomy m 0 with h | h | h
    · have : 1 < ‖((tateS hv).t.q : Kv D v)‖ ^ m := one_lt_zpow_of_neg₀ hq0 hq h
      linarith
    · exact h
    · have : ‖((tateS hv).t.q : Kv D v)‖ ^ m < 1 := zpow_lt_one₀ hq0 hq h
      linarith
  rw [hm0, zpow_zero, one_mul] at hm
  exact hζ1 (Units.ext hm)

set_option maxHeartbeats 800000 in
-- unifying the generic normed-field objects with those of `K_v` is slow
/-- **The Tate points of `μ_ℓ(K_v)` lie in `M`** (proved): `T = S.ofUnit ζ` is in the graph line
`M`, and its coordinates in the Tate model are `(X(ζ), Y(ζ))` (the pinning of the Tate structure
`iso_x`, `iso_y`), which base change to the coordinates of the Tate point of `ζ` over `C`. -/
theorem tatePts_Xv : letI := kvNT hv
    ∀ ζ : (Kv D v)ˣ, ζ ^ (Xv D v).level = 1 → ∃ T ∈ (Xv D v).M,
      pointMap (Xv D v).E (algebraMap (Kv D v) (GC (Kv D v))) T =
        (PsiA (tateS hv).hC (GC (Kv D v))).symm (tpA (tateS hv).t
          (tame_GC (Kv D v) (norm_two_Kv hv))
          (Units.map (algebraMap (Kv D v) (GC (Kv D v))).toMonoidHom ζ)) := by
  letI := kvNT hv
  intro ζ hζ
  have hℓ : 0 < (Xv D v).level := level_pos_Xv
  refine ⟨(tateS hv).ofUnit ζ, ?_, ?_⟩
  · rw [M_eq_graphLine hv]
    exact ⟨ζ, hζ, rfl⟩
  apply (PsiA (tateS hv).hC (GC (Kv D v))).injective
  rw [AddEquiv.apply_symm_apply]
  by_cases hζ1 : ζ = 1
  · subst hζ1
    rw [TateStructure.ofUnit_one, map_one, tpA_one]
    exact AddEquiv.map_zero _
  have hoff := offOrbit_of_pow_eq_one hv hℓ hζ hζ1
  set f := algebraMap (Kv D v) (GC (Kv D v))
  have hζ' : Units.map f.toMonoidHom ζ ∉ ((tateS hv).t.baseChange (GC (Kv D v))).qpowers := by
    rw [mem_qpowers_of_norm_one]
    · intro h
      apply hζ1
      apply Units.map_injective f.injective
      rw [h, map_one]
    · change ‖f (ζ : Kv D v)‖ = 1
      rw [norm_algebraMap']
      exact norm_eq_one_of_pow_eq_one hℓ (by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one])
  have hx := (tateS hv).iso_x ζ hoff
  have hy := (tateS hv).iso_y ζ hoff
  change xCoord (tateS hv).C ((tateS hv).ofUnit ζ) = _ at hx
  change yCoord (tateS hv).C ((tateS hv).ofUnit ζ) = _ at hy
  have hne : (tateS hv).ofUnit ζ ≠ 0 := by
    intro h0
    rw [← TateStructure.ofUnit_one (tateS hv), TateStructure.ofUnit_eq_iff] at h0
    obtain ⟨m, hm⟩ := h0
    have := congrArg Units.val hm
    rw [Units.val_one, Units.val_mul, Units.val_zpow_eq_zpow_val] at this
    exact hoff m this.symm
  generalize hP : (tateS hv).ofUnit ζ = P at hx hy hne
  rcases P with _ | ⟨x, y, h⟩
  · exact absurd rfl hne
  refine eq_of_ptXY' ?_ ?_ ?_
  · rw [AddEquiv.map_eq_zero_iff, tpA_eq_zero_iff]
    exact ⟨fun h' => absurd h' (Affine.Point.some_ne_zero _), fun h' => absurd h' hζ'⟩
  · rw [ptX_PsiA, ptX_tpA _ _ hζ']
    change vcX _ (f x) = _
    rw [← TateParameter.algebraMap_X, ← hx]
    change _ = f (vcX _ x)
    simp only [vcX, map_div₀, map_sub, map_pow, VariableChange.map_r, VariableChange.map_u,
      Units.coe_map, MonoidHom.coe_coe]
    rfl
  · rw [ptY_PsiA, ptY_tpA _ _ hζ']
    change vcY _ (f x) (f y) = _
    rw [← TateParameter.algebraMap_Y, ← hy]
    change _ = f (vcY _ x y)
    simp only [vcY, map_div₀, map_sub, map_mul, map_pow, VariableChange.map_r,
      VariableChange.map_s, VariableChange.map_t, VariableChange.map_u, Units.coe_map,
      MonoidHom.coe_coe]
    rfl

set_option maxHeartbeats 800000 in
-- unifying the generic normed-field objects with those of `K_v` is slow
/-- **`DecompOrdV` holds** (proved; WP-DOV): the valuation ring `Vg` of the Gauss point and the
automorphisms `h_N` (`exists_geomDecomp_gauss`). No named hypothesis. -/
theorem decompOrdV : DecompOrdV hv := by
  letI := kvNT hv
  obtain ⟨V', hV', h⟩ := exists_geomDecomp_gauss (norm_two_Kv hv) (tateS hv).t (tateS hv).hC
    level_pos_Xv (Xv D v).M (mu_Xv hv) (tatePts_Xv hv)
  refine ⟨V', ?_, fun j => h _ (Nat.mul_pos two_pos j.succ_pos)⟩
  ext a
  rw [ValuationSubring.mem_comap, hV', mem_canonical_iff]

/-! ### Consequences (pass-through) -/

/-- **`DivLineOrdV` from the `Π_v` inputs alone** (proved: `divLineOrdV_of_decomp`, `decompOrdV`).
Inputs: `PivCountable D v`, `PivGalSurj D v` (Phase I debts of `Π_v`, used only to obtain some
change of base point `η` to `Vg`). -/
theorem divLineOrdV (hc : PivCountable D v) (hs : PivGalSurj D v) : DivLineOrdV hv :=
  divLineOrdV_of_decomp hc hs (decompOrdV hv)

include hv in
/-- **`ThetaCommTempV` without `DecompOrdV`** (proved reduction; not a proof of [EtTh]
Prop. 2.12(i)). Inputs: `NikolovSegalLCSClosed` (published), `DeltaXTwoGenEtV`, `PivCountable`,
`PivGalSurj` (Phase I debts of `Π_v`). -/
theorem thetaCommTempV_of_pi (hNS : NikolovSegalLCSClosed.{0}) (h2 : DeltaXTwoGenEtV D v)
    (hc : PivCountable D v) (hs : PivGalSurj D v) : ThetaCommTempV D v :=
  thetaCommTempV_of_decomp (hv := hv) hNS h2 hc hs (decompOrdV hv)

/-- **`EtThCor219Cyc` at the theta class without `DecompOrdV`** (a reduction, not a proof of
[EtTh] Cor. 2.19(i)). Remaining inputs: `ThetaYddCompatV` (proved by `thetaYddCompatV`),
`TempSlimPiX` (published), `PivCountable`, `PivGalSurj`, `NikolovSegalLCSClosed`,
`DeltaXTwoGenEtV`. -/
theorem etThCor219Cyc_thetaClassV_of_pi {N : ℕ} [NeZero N] (h : ThetaYddCompatV hv)
    (hPX : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v))
    (hc : PivCountable D v) (hs : PivGalSurj D v) (hNS : NikolovSegalLCSClosed.{0})
    (h2 : DeltaXTwoGenEtV D v) : EtThCor219Cyc hv N (thetaClassV hv N h) :=
  etThCor219Cyc_thetaClassV_of_decomp h hPX hc hs hNS h2 (decompOrdV hv)

end Genuine

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
