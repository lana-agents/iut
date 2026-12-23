/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.PUStage
import Iut.Reconstruction.Thm19.NFStage

/-!
# The Jacobian inputs of the stages over finite extensions of `ℚ_p` (MR9 wave 8)

The stages of the colimit of [AbsTopIII] Thm 1.9 (d) (`Topics in Absolute Anabelian Geometry
III.txt` l.2158–2178) are curves `U_K` over finite extensions `K` of the base field `k`. Over a
number field `k` the Jacobian inputs of the stages (`⋂_N N · J(K) = 0`, Kummer-faithfulness of the
Jacobian, [AbsTopIII] Prop 1.6 (ii) for `U_K`) are `jacDivFree_numberField'`,
`isKummerFaithfulJac_stage_curve_numberField` and `eta_eq_one_iff_principal_constExt`
(`Thm19/StageJac.lean`, `Thm19/PUStage.lean`). Here the same for `k` a finite extension of `ℚ_p`
(IUT's `K_v`), the local NF-stage chain of `PrimeStrip/LocalNFStage.lean`:

* **`jacDivFree_padicExt'`**: `⋂_N N · J(K) = 0` for every finite extension `K` of `ℚ_p` over `k`
  (curves-jacobian `jacDivFree_of_properSpace` on a proper model of `K`, `JacDivFree.of_ext'`);
* **`isKummerFaithfulJac_stage_curve_padic`**: every stage of the Galois model of a curve over a
  finite extension of `ℚ_p` with a rational point is Kummer-faithful for its Jacobian;
* **`eta_eq_one_iff_principal_constExt_padic`**: [AbsTopIII] Prop 1.6 (ii) for `U_K`, `K` finite
  over `k`, the input `hEta` of `h1Congr_mem_PU` (`P_V` along stage isomorphisms) at the local
  stages;
* **`placeOfF_eq_of_range_decompToPi_le_conj_padic`**,
  **`placeOfF_eq_of_ratSectionGk_conj_constExt_padic`**: [GalSect] Thm 1.3 (i) / [LocAn] Thm C
  for rational points of `U` and of `U_K` (points are determined by the conjugacy classes of
  their decomposition groups / sections), the input of the point matching of the Cor 3.8 lifts
  (`samePt_of_arithDecomp_conj`);
* **`exists_kummerMapZHat_eq_of_isNFKummerTest_padic`**: [AbsTopIII] Prop 1.8 (i) and Thm 1.9 (d)
  at one stage over `k/ℚ_p` (a class of `P_U` passing the NF-Kummer test is, up to a positive
  multiple and a Kummer class from the base field, the Kummer class of a nonconstant NF-rational
  unit).
-/

open CategoryTheory AlgebraicGeometry Pi1 Pi1.Orbifold KummerTheory KummerTheory.Curve
  AffOrbicurve WeilCurves.FunctionField CurvesJacobian CurvesJacobian.Kummer CurvesJacobian.Cusp
  CurvesJacobian.LocAn Belyi Belyi.Anabelian

universe u

noncomputable section

namespace Iut.Reconstruction.Thm19

section Ext

variable {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsCurveOver k X] {σ : Spec (CommRingCat.of k) ⟶ X}
  {hσ : σ ≫ (X ↘ Spec (CommRingCat.of k)) = 𝟙 (Spec (CommRingCat.of k))}

variable (X σ hσ) in
/-- **`⋂_N N · J(K) = 0` for a finite extension `K` of `ℚ_p`** over `k` (the analogue of
`jacDivFree_numberField'`). -/
theorem jacDivFree_padicExt' (p : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Algebra k K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] : JacDivFree X σ hσ K := by
  obtain ⟨L, _, _, _, ⟨f⟩⟩ := Padic.exists_localField_of_finiteDimensional p K
  letI : Algebra K L := f.toAlgebra
  letI : Algebra k L := ((algebraMap K L).comp (algebraMap k K)).toAlgebra
  haveI : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact JacDivFree.of_ext' K L (jacDivFree_of_properSpace X σ hσ L)

end Ext

section Curve

variable (k : Type u) [Field k] [CharZero k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsCurveOver k X] [IsIntegral X] {τ : X.functionField} (hτ : Transcendental k τ)
  [IsGalois (K₀ k (coordT τ)) (FFClosure X)]
  (σ : Spec (CommRingCat.of k) ⟶ X)
  (hσ : σ ≫ (X ↘ Spec (CommRingCat.of k)) = 𝟙 (Spec (CommRingCat.of k)))
  (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]

attribute [local instance] CurvesJacobian.isFunctionField_F

include p in
/-- **`⋂_N N · J(K) = 0` for a finite extension `K` of a finite extension `k` of `ℚ_p`**, `K`
inside `K(X)^alg`. -/
theorem jacDivFree_padic_intermediate (K : IntermediateField k (FFClosure X))
    [FiniteDimensional k K] : JacDivFree X σ hσ K := by
  letI : Algebra ℚ_[p] K := ((algebraMap k K).comp (algebraMap ℚ_[p] k)).toAlgebra
  haveI : IsScalarTower ℚ_[p] k K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional ℚ_[p] K := Module.Finite.trans k K
  exact jacDivFree_padicExt' X σ hσ p K

include σ hσ p in
/-- **Every stage of the Galois model of a curve over a finite extension of `ℚ_p` is
Kummer-faithful for its Jacobian** (`⋂_N N · J(K) = 0` over the finite extension `K` of the
stage; the analogue of `isKummerFaithfulJac_stage_curve_numberField`). -/
theorem isKummerFaithfulJac_stage_curve_padic [IsAlgClosed (FFClosure X)]
    [CharZero (FFClosure X)] (s : StageIdx (curveGaloisData k hτ)) :
    IsKummerFaithfulJac s.data :=
  isKummerFaithfulJac_stage s
    (isDivFreeOver_curve k hτ σ hσ s.K (jacDivFree_padic_intermediate k σ hσ p s.K))

include σ hσ p in
/-- **[AbsTopIII] Prop 1.6 (ii) for `U_K`, `K` finite over a finite extension `k` of `ℚ_p`**
(`X` with a `k`-rational point): a degree-`0` divisor `∑ nᵢ xᵢ` on `K`-rational points is
principal iff `η_D = 1` (the analogue of `eta_eq_one_iff_principal_constExt`). -/
theorem eta_eq_one_iff_principal_constExt_padic [CharZero (FFClosure X)]
    (K : IntermediateField k (FFClosure X)) [FiniteDimensional k K]
    (f : RatPoint (constExt K (curveGaloisData k hτ)) →₀ ℤ) (hf : (f.sum fun _ m => m) = 0) :
    eta f = 1 ↔ ratDivF f ∈ principal K (F (constExt K (curveGaloisData k hτ))) := by
  set φ := fBcConstExt (curveGaloisData k hτ) K
  have hφ := fBcConstExt_tr k hτ K
  exact eta_eq_one_iff_principal
    (isKummerFaithfulJac_constExt K
      (isDivFreeOver_curve k hτ σ hσ K (jacDivFree_padic_intermediate k σ hσ p K)))
    (exists_nsmul_eq_of_tr φ (kbarConstExt K) hφ fun N hN y hy => by
      obtain ⟨w, hw⟩ := exists_nsmul_eq_jacPsi k hτ σ hσ hN.ne' ⟨y, hy⟩
      exact ⟨w, congrArg Subtype.val hw⟩)
    (fun N _ => weilDual_bijective_of_tr φ (kbarConstExt K) hφ
      (weilPairing_nondegenerate_baseChange k hτ))
    (fun N _ => finite_picTorsion_of_tr φ (kbarConstExt K) hφ N) f hf

set_option synthInstance.maxHeartbeats 400000 in
-- `Inv` on the quotient group `Π_U` is found slowly
include σ hσ p in
/-- **[GalSect] Thm 1.3 (i) for rational points of `U` over a finite extension of `ℚ_p`** (the
analogue of `placeOfF_eq_of_range_decompToPi_le_conj`): if the decomposition group `D_y` of
`y ∈ U(k)` lies in a conjugate `γ D_x γ⁻¹` of that of `x ∈ U(k)`, then `x = y`. -/
theorem placeOfF_eq_of_range_decompToPi_le_conj_padic (hg : CurvesJacobian.curveGenus k X ≠ 0)
    {x y : RatPoint (curveGaloisData k hτ)} (hx : coordT τ ∈ x.A) (hy : coordT τ ∈ y.A)
    (γ : Pi (curveGaloisData k hτ))
    (h : ∀ d ∈ (decompToPi (curveGaloisData k hτ) y.A).range,
      ∃ d' ∈ (decompToPi (curveGaloisData k hτ) x.A).range, d = γ * d' * γ⁻¹) :
    placeOfF x = placeOfF y := by
  obtain ⟨δ, hδ, hconj⟩ := exists_conj_of_forall_exists'
    (piToGk (curveGaloisData k hτ)) (ratSectionGk x rfl hx) (ratSectionGk y rfl hy)
    (piToGk_ratSectionGk x hx) (piToGk_ratSectionGk y hy) γ (fun g ↦ by
      obtain ⟨d', hd', he⟩ := h _ (ratSectionGk_mem_range y hy g)
      obtain ⟨g', rfl⟩ := exists_ratSectionGk_eq x hx hd'
      exact ⟨g', he⟩)
  exact placeOfF_eq_of_ratSectionGk_conj_curve k hτ σ hσ (jacDivFree_padic X σ hσ p)
    (genus_baseChange_ne_zero_of_curveGenus k hτ hg) rfl hx hy hδ hconj

set_option synthInstance.maxHeartbeats 400000 in
-- `Inv` on the quotient group `Π_{U_K}` is found slowly
include σ hσ p in
/-- **[LocAn] Thm C (profinite) for rational points of `U_K`**, `K` finite over a finite
extension `k` of `ℚ_p` (the analogue of `placeOfF_eq_of_ratSectionGk_conj_constExt`): rational
points of `U_K` with `Δ_{U_K}`-conjugate sections of `Π_{U_K} → G_K` are equal. -/
theorem placeOfF_eq_of_ratSectionGk_conj_constExt_padic [CharZero (FFClosure X)]
    (K : IntermediateField k (FFClosure X)) [FiniteDimensional k K]
    (hg : CurvesJacobian.curveGenus k X ≠ 0)
    {x y : RatPoint (constExt K (curveGaloisData k hτ))} (hx : coordT τ ∈ x.A)
    (hy : coordT τ ∈ y.A) {δ : Pi (constExt K (curveGaloisData k hτ))}
    (hδ : δ ∈ (piToGk (constExt K (curveGaloisData k hτ))).ker)
    (h : ∀ g, ratSectionGk y (constExt_HL_eq_curve k hτ K) hy g =
      δ * ratSectionGk x (constExt_HL_eq_curve k hτ K) hx g * δ⁻¹) :
    placeOfF x = placeOfF y := by
  set φ := fBcConstExt (curveGaloisData k hτ) K
  have hφ := fBcConstExt_tr k hτ K
  refine placeOfF_eq_of_ratSectionGk_conj
    (isKummerFaithfulJac_constExt K
      (isDivFreeOver_curve k hτ σ hσ K (jacDivFree_padic_intermediate k σ hσ p K)))
    (exists_nsmul_eq_of_tr φ (kbarConstExt K) hφ fun N hN y hy => by
      obtain ⟨w, hw⟩ := exists_nsmul_eq_jacPsi k hτ σ hσ hN.ne' ⟨y, hy⟩
      exact ⟨w, congrArg Subtype.val hw⟩)
    (fun N _ => weilDual_bijective_of_tr φ (kbarConstExt K) hφ
      (weilPairing_nondegenerate_baseChange k hτ))
    (fun N _ => finite_picTorsion_of_tr φ (kbarConstExt K) hφ N)
    (by
      rw [← genus_eq_of_tr φ (kbarConstExt K) hφ]
      exact genus_baseChange_ne_zero_of_curveGenus k hτ hg)
    (constExt_HL_eq_curve k hτ K) hx hy hδ h


include σ hσ p in
/-- **[AbsTopIII] Prop 1.8 (i) and Thm 1.9 (d), one stage, over a finite extension of `ℚ_p`**
(the analogue of `exists_kummerMapZHat_eq_of_isNFKummerTest_numberField`; `k` torally
Kummer-faithful): if `η ∈ P_U` passes the test of Prop 1.8 (i), there are `M > 0`, a nonconstant
NF-rational unit `w` and `b ∈ k^×` with `η^M = κ_U(w)`, and as soon as `b` has an `M`-th root in
`k`, `η` is the Kummer class of an `M`-th root of `w`. -/
theorem exists_kummerMapZHat_eq_of_isNFKummerTest_padic [CharZero (FFClosure X)]
    [IsAlgClosed (FFClosure X)] (htf : IsTorallyKummerFaithful k)
    (N : NFModel (curveGaloisData k hτ))
    (η : ContH1 (Pi (curveGaloisData k hτ)) (ZHatOne (F (curveGaloisData k hτ)) (FFClosure X)))
    (hη : η ∈ PU (curveGaloisData k hτ)) (htest : IsNFKummerTest N rfl η) :
    ∃ M : ℕ, 0 < M ∧ ∃ (w : units (curveGaloisData k hτ)) (b : kˣ),
      η ^ M = kummerMapZHat (curveGaloisData k hτ) w ∧
      w ∉ Set.range (constUnit (curveGaloisData k hτ)) ∧
      N.IsNFFunction ((w : (F (curveGaloisData k hτ))ˣ) : F (curveGaloisData k hτ)) ∧
      ∀ β : kˣ, β ^ M = b → ∃ v : units (curveGaloisData k hτ),
        η = kummerMapZHat (curveGaloisData k hτ) v ∧ v ^ M = w := by
  obtain ⟨M, hM, w, hw, hwc, hwNF⟩ :=
    (isNFKummerTest_iff_curve N htf σ hσ k (jacDivFree_padic X σ hσ p) η hη).1 htest
  obtain ⟨u, b, -, hb⟩ := exists_kummerMapZHat_eq_of_pow_eq
    (isKummerFaithfulJac_curveGaloisData_of_ext k hτ σ hσ k (jacDivFree_padic X σ hσ p))
    (mem_range_of_isAlgebraic_F k hτ) hη hM hw
  exact ⟨M, hM, w, b, hw, hwc, hwNF, hb⟩

end Curve

end Iut.Reconstruction.Thm19
