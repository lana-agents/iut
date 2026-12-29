/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TemperedLevelGalois
import Iut.EtaleTheta.ThetaClassPull
import Iut.EtaleTheta.ThetaYddChi
import Iut.EtaleTheta.ThetaYddLevel
import Iut.Util.SkipPremiseIndex

/-!
# `ThetaYddCompat` from the graph character and the square root of `x − X(s)` (WP-YDD)

The compatibility `ThetaYddCompat … P` (`ι(P) ⊆ Π^tp_Ÿ = Π^tp_Y ∩ Π^tp_{L 0}`, MR14's
`piYddotX` of the chosen theta system, `ThetaClassPull.lean`) **holds** for every subgroup `P` of
`Π^tp_X̲` that

* lies in the kernel of the graph character `χ` of the Tate data `tateDataCover` of `X̲` in the
  coordinates of `C` (`C • E = E_q`), and
* fixes a square root `γ` of `x − X(s)` (`x` the coordinate of `C • E`, `s² = q`), in the sense
  that every lift `σ ∈ H_X̲` of the image of an element of `P` in `Π_X̲` fixes `γ`.

**`thetaYddCompat_of`** (proved). The proof: `ι(P) ⊆ Π^tp_Y` by naturality of the graph character
(`comap_iota_piY`, `ThetaYddChi.lean`); `Π^tp_Y ⊆ Π^tp_{K(E_{q²})}` (MR14's `zM`, the input
`(Z_0)`, proved); the lift `φσφ⁻¹` of `ι(γ)` (`tempToPi_iota`) fixes `K(E_{q²})` and `φ(γ)`, a
square root of `τ − X(s)`, hence fixes `L_{[2]} = mulByNField 2` (`fix_mulByNField_two`,
`ThetaYddLevel.lean`), which contains `L 0` (`thetaSys_L0`); by the tempered Galois
correspondence (`mem_range_muL_iff`) `ι(γ)` lies in `Π^tp_{L 0}`.

Inputs actually used (honesty requirement (1)): of the chosen theta system only `L 0 ≤ K(E_q[2])`
(`thetaSys_L0`); of `P` only the two displayed properties.
-/

universe u

open WeierstrassCurve AffOrbicurve Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.Kummer KummerTheory KummerTheory.Curve

noncomputable section

namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

open CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian IsLocalRing
  CurvesJacobian.Kummer TateCurvesTheta Anabelian Anabelian.Genuine CurvesJacobian
  CurvesJacobian.Cusp Iut.Reconstruction.HemiGenuine

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

set_option maxHeartbeats 2000000 in
-- the chosen system and the transports are slow to unify (not a loop)
/-- **`ThetaYddCompat` holds for every `P ⊆ Ker χ` fixing `√(x − X(s))`** (see the module
docstring). -/
theorem thetaYddCompat_of (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (hχ : P ≤ (TateObject.character (A := (galoisData E ℓ M false).A)
      (tateDataCover h12 hs hO ℓ M hC) V hV).ker)
    {γV : Ω E} (hγV : γV ^ 2 = xMod E C - algebraMap K (Ω E) (t.X s))
    (hε : ∀ γ ∈ P, ∀ σ : (galoisData E ℓ M false).H,
      (σ : KummerTheory.Curve.Pi (galoisData E ℓ M false)) = tempToPi _ O V hV γ →
        (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) γV = γV) :
    ThetaYddCompat h2 h12 hs hO hgp hC hV P := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  intro γ hγ
  -- the `Π^tp_Y`-half
  have hY : iota hgp hC O hV γ ∈ TateObject.piY (A := (dataX t.tateCurve).A)
      (tateDataX O hO hs h12) (valX hC (V := V))
      (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) := by
    have h := hχ hγ
    rw [← comap_iota_piY h12 hs hO hgp hC hV] at h
    exact h
  refine ⟨hY, ?_⟩
  -- a lift of `ι γ`
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (tempToPi _ O V hV γ)
  have hι := tempToPi_iota hgp hC O hV γ σ hσ
  refine (mem_range_muL_iff (transcendental_tau t.tateCurve) (hemiL_open t)
    (thetaSysL h2 h12 hs O hO 0) (thetaSysL_open h2 h12 hs O hO 0) O _ _ _).2
    ⟨⟨_, galConj_mem hgp hC σ⟩, hι.symm, ?_⟩
  -- the lift fixes `K(E_{q²})`
  have hQ : (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
      (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E)) ∈ (levelQN h2 h12 hs 0).fixingSubgroup :=
    (mem_range_muL_iff_forall (transcendental_tau t.tateCurve) (hemiL_open t) _
      (isOpen_levelQN h2 h12 hs 0) O _ _ _).1
      (zM h2 h12 hs O hO _ _ 0 hY) ⟨_, galConj_mem hgp hC σ⟩ hι.symm
  -- and `φ(γV)`, a square root of `τ − X(s)`
  have hw : omegaEquiv hC γV ^ 2 =
      coordT (xN t.tateCurve) - algebraMap K (FFClosure (curveE t.tateCurve)) (t.X s) := by
    rw [← map_pow, hγV, map_sub, omegaEquiv_xMod, AlgEquiv.commutes]
  have hσw : galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
      (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) (omegaEquiv hC γV) = omegaEquiv hC γV := by
    rw [galConjMul_apply]
    change omegaEquiv hC ((σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E)
      ((omegaEquiv hC).symm (omegaEquiv hC γV))) = _
    rw [AlgEquiv.symm_apply_apply, hε γ hγ σ hσ]
  have hfix := fix_mulByNField_two h2 h12 hs _ hQ hw hσw
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz =>
    hfix z (thetaSys_L0 h2 h12 hs O hO hz)

section Level0

open WeierstrassCurve.Affine.CoordinateRing TateParameter

/-- **`φ₂(√([2]^*x − X(s))) ∈ L 0`**: the level `L 0` of the chosen system is
`K(τ)(φ₂ x, φ₂ y)` (`thetaSys_explicit` and `levelCoords_zero`), and `sqrtTT` is a rational
function of `x, y`. -/
theorem sqrtTT_mem_L0 :
    mulByNEmb t.tateCurve 2 (TwoTors.sqrtTT t.tateCurve.toAffine (t.X s)) ∈
      thetaSysL h2 h12 hs O hO 0 := by
  obtain ⟨gX, gY, Fθ, hL0, -, hval⟩ := thetaSys_explicit h2 h12 hs O hO 0
  have hlc := eq_levelCoords h2 h12 hs 0 (gX := gX) (gY := gY)
    (fun u hu h4 => ⟨(hval u hu h4).1, (hval u hu h4).2.1⟩)
  obtain ⟨hgX, hgY⟩ := levelCoords_zero h2 h12 hs
  have hm42 := mulByNEmb_comp_pb_mul (E := t.tateCurve) (m := 2) 2
  have hx : mulByNEmb t.tateCurve 2 (genX t.tateCurve.toAffine) ∈ thetaSysL h2 h12 hs O hO 0 := by
    rw [hL0]
    refine IntermediateField.subset_adjoin _ _ ⟨gX, Or.inl rfl, ?_⟩
    rw [hlc.1, hgX]
    exact DFunLike.congr_fun hm42 _
  have hy : mulByNEmb t.tateCurve 2 (genY t.tateCurve.toAffine) ∈ thetaSysL h2 h12 hs O hO 0 := by
    rw [hL0]
    refine IntermediateField.subset_adjoin _ _ ⟨gY, Or.inr rfl, ?_⟩
    rw [hlc.2, hgY]
    exact DFunLike.congr_fun hm42 _
  have hc : ∀ c : K, algebraMap K (FFClosure (curveE t.tateCurve)) c ∈
      thetaSysL h2 h12 hs O hO 0 := fun c =>
    IntermediateField.algebraMap_mem (thetaSysL h2 h12 hs O hO 0)
      (⟨algebraMap K _ c, IntermediateField.algebraMap_mem _ c⟩ : K₀ K (coordT (xN t.tateCurve)))
  have h2m : (2 : FFClosure (curveE t.tateCurve)) ∈ thetaSysL h2 h12 hs O hO 0 := by
    have h := hc 2
    rwa [map_ofNat] at h
  simp only [TwoTors.sqrtTT, map_div₀, map_sub, map_pow, map_add, map_mul, map_ofNat,
    AlgHom.commutes]
  exact div_mem (sub_mem (pow_mem (sub_mem hx (hc _)) 2) (hc _)) (add_mem (mul_mem h2m hy) hx)

include h2 h12 hs in
/-- `φ₂(sqrtTT)² = τ − X(s)`. -/
theorem sqrtTT_sq_tau :
    mulByNEmb t.tateCurve 2 (TwoTors.sqrtTT t.tateCurve.toAffine (t.X s)) ^ 2 =
      coordT (xN t.tateCurve) - algebraMap K (FFClosure (curveE t.tateCurve)) (t.X s) := by
  have h2K : (2 : K) ≠ 0 := two_ne_zero
  have hsn : s ∉ t.qpowers := by simpa using pm_s_notMem hs 1 (by simp)
  have hss : s * s ∈ t.qpowers := ⟨1, by
    change t.q ^ (1 : ℤ) = s * s
    rw [zpow_one, ← hs, sq]⟩
  have hoff : OffOrbit t s := fun n hn => hsn ((t.mem_qpowers_iff s).2 ⟨n, hn⟩)
  have hP : t.tateCurve.toAffine.Equation (t.X s) (-t.X s / 2) :=
    tate_Y_twoTors t h2 h12 hsn hss ▸ tateEquation h12 hoff
  rw [← map_pow, TwoTors.sqrtTT_sq (tateCurve_a₁ t) (tateCurve_a₂ t) (tateCurve_a₃ t) h2K hP,
    map_sub, AlgHom.commutes, ← pb_two_genX h2K, ← AlgHom.comp_apply, mulByNEmb_comp_pb,
    embE_genX]

set_option maxHeartbeats 2000000 in
-- as `thetaYddCompat_of`
/-- **The converse direction**: if `ι(γ) ∈ Π^tp_Ÿ`, every lift `σ` of the image of `γ` fixes a
square root of `x − X(s)` (its conjugate `φσφ⁻¹` fixes `L 0 ∋ φ₂(sqrtTT)`, `sqrtTT_mem_L0`). -/
theorem lift_fix_of_iota_mem (γ : TempPi (galoisData E ℓ M false) O V hV)
    (hγ : haveI := thetaSysL_fact h2 h12 hs O hO
      haveI := thetaSysL_etale h2 h12 hs O hO
      iota hgp hC O hV γ ∈ piYddotX (valX hC (V := V))
        (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) (tateDataX O hO hs h12)
        (thetaSysL_open h2 h12 hs O hO))
    {γV : Ω E} (hγV : γV ^ 2 = xMod E C - algebraMap K (Ω E) (t.X s))
    (σ : (galoisData E ℓ M false).H)
    (hσ : (σ : KummerTheory.Curve.Pi (galoisData E ℓ M false)) = tempToPi _ O V hV γ) :
    (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) γV = γV := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  have hι := tempToPi_iota hgp hC O hV γ σ hσ
  have hfix := (mem_range_muL_iff_forall (transcendental_tau t.tateCurve) (hemiL_open t)
    (thetaSysL h2 h12 hs O hO 0) (thetaSysL_open h2 h12 hs O hO 0) O _ _ _).1 hγ.2
    ⟨_, galConj_mem hgp hC σ⟩ hι.symm
  have hw' := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hfix _
    (sqrtTT_mem_L0 h2 h12 hs hO)
  have hw : omegaEquiv hC γV ^ 2 =
      mulByNEmb t.tateCurve 2 (TwoTors.sqrtTT t.tateCurve.toAffine (t.X s)) ^ 2 := by
    rw [sqrtTT_sq_tau h2 h12 hs, ← map_pow, hγV, map_sub, omegaEquiv_xMod, AlgEquiv.commutes]
  have hσw : galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
      (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) (omegaEquiv hC γV) = omegaEquiv hC γV := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hw with h | h
    · rw [h]
      exact hw'
    · rw [h, map_neg]
      exact congrArg Neg.neg hw'
  rw [galConjMul_apply] at hσw
  apply (omegaEquiv hC).injective
  have e : (omegaEquiv hC).toRingEquiv.symm (omegaEquiv hC γV) = γV :=
    (omegaEquiv hC).symm_apply_apply γV
  rw [e] at hσw
  exact hσw

end Level0

end Iut.EtaleTheta.CoordChange

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
