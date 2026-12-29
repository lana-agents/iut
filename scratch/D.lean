import Iut.EtaleTheta.TateCoordChange
import Iut.EtaleTheta.MulByNTorsion
import Iut.Cor312.ThetaData.VariableChangePoint

open WeierstrassCurve Polynomial

noncomputable section

universe u

namespace Iut.EtaleTheta.CoordChange

open Anabelian Anabelian.Genuine CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp
  Belyi Belyi.Anabelian Iut.Reconstruction.HemiGenuine

attribute [local instance low] Classical.propDecidable

lemma pointCongr_some' {L : Type*} [Field L] {W W' : WeierstrassCurve L} (h : W = W') {x y : L}
    (hn : W.toAffine.Nonsingular x y) :
    ∃ hn', pointCongr h (Affine.Point.some x y hn) = Affine.Point.some x y hn' := by
  subst h; exact ⟨hn, rfl⟩

section Transport

variable {K : Type u} [Field K] [CharZero K] {E E' : WeierstrassCurve K} [E.IsElliptic]
  [E'.IsElliptic] {C : VariableChange K} (hC : C • E = E')

local notation "Ω'" => FFClosure (curveE E')
local notation "Pt'" => Affine.Point (E'.toAffine.baseChange Ω')

omit [CharZero K] [E.IsElliptic] [E'.IsElliptic] in
lemma vc_map_eq : (C.map (algebraMap K (Ω E))) • (E⁄(Ω E)) = E'.map (algebraMap K (Ω E)) := by
  rw [← hC]
  exact WeierstrassCurve.map_variableChange _ _ _

/-- **The transport `E(Ω(E)) → E'(Ω')`**: the change of variables `C` (`vcEquiv`) followed by
`omegaEquiv`. -/
def transPt : (E⁄(Ω E)).toAffine.Point →+ Pt' :=
  (Affine.Point.map (W' := E'.toAffine) (omegaEquiv hC).toAlgHom).comp
    ((pointCongr (vc_map_eq hC)).toAddMonoidHom.comp
      (vcEquiv (C.map (algebraMap K (Ω E))) (E⁄(Ω E))).toAddMonoidHom)

lemma transPt_injective : Function.Injective (transPt hC) := by
  intro P Q h
  have h1 := Affine.Point.map_injective (W' := E'.toAffine) (omegaEquiv hC).toAlgHom h
  exact (vcEquiv _ _).injective ((pointCongr (vc_map_eq hC)).injective h1)

lemma transPt_some {x y : Ω E} (h : (E⁄(Ω E)).toAffine.Nonsingular x y) :
    ∃ h', transPt hC (Affine.Point.some x y h) = Affine.Point.some
      (omegaEquiv hC ((x - algebraMap K (Ω E) C.r) / algebraMap K (Ω E) (C.u : K) ^ 2))
      (omegaEquiv hC ((y - algebraMap K (Ω E) C.t - algebraMap K (Ω E) C.s *
        (x - algebraMap K (Ω E) C.r)) / algebraMap K (Ω E) (C.u : K) ^ 3)) h' := by
  obtain ⟨h₁, e₁⟩ := pointCongr_some' (vc_map_eq hC) ((nonsingular_vc _ _ x y).mp h)
  refine ⟨?_, ?_⟩
  · exact (E'.toAffine.map_nonsingular (omegaEquiv hC).injective _ _).mpr h₁
  · change Affine.Point.map (W' := E'.toAffine) (omegaEquiv hC).toAlgHom
      (pointCongr (vc_map_eq hC) (vcPoint _ _ (Affine.Point.some x y h))) = _
    rw [vcPoint_some, e₁]
    rfl

/-- **Equivariance of the transport**: `σ` on `E(Ω(E))` corresponds to `φσφ⁻¹` on `E'(Ω')`. -/
lemma transPt_act (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) (P : (E⁄(Ω E)).toAffine.Point) :
    transPt hC (Genuine.act E (galHom E σ) P) =
      CurvesJacobian.Cusp.act E' (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ)
        (transPt hC P) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · have hg : ∀ z : Ω E, galHom E σ z = σ z := fun z => galEquiv_symm_apply E σ z
    have hσ : Genuine.act E (galHom E σ) (Affine.Point.some x y h) =
        Affine.Point.some (σ x) (σ y)
          ((hg x) ▸ (hg y) ▸ (E⁄(Ω E)).toAffine.map_nonsingular
            (galHom E σ).injective x y |>.mpr h) := by
      rw [Genuine.act_some]
      congr 1 <;> simp [hg]
    obtain ⟨h₁, e₁⟩ := transPt_some hC h
    obtain ⟨h₂, e₂⟩ := transPt_some hC
      ((hg x) ▸ (hg y) ▸ (E⁄(Ω E)).toAffine.map_nonsingular (galHom E σ).injective x y |>.mpr h)
    rw [hσ, e₂, e₁]
    change _ = Affine.Point.map (W' := E'.toAffine) (resK E' _) _
    rw [Affine.Point.map_some, Affine.Point.some.injEq]
    simp only [AlgHom.restrictScalars_apply, AlgEquiv.coe_algHom, galConjMul_apply]
    constructor
    · simp only [AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.symm_toRingEquiv,
        AlgEquiv.symm_apply_apply]
      rw [map_div₀, map_sub, map_pow, fix_algebraMap, fix_algebraMap]
    · simp only [AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.symm_toRingEquiv,
        AlgEquiv.symm_apply_apply]
      rw [map_div₀, map_sub, map_sub, map_mul, map_sub, map_pow, fix_algebraMap, fix_algebraMap,
        fix_algebraMap, fix_algebraMap]

/-- **The transport of the generic point** is MR14's generic point `P_X` of `E'`. -/
lemma transPt_genericPoint : transPt hC (Genuine.genericPoint E) = ptX E' := by
  obtain ⟨h₁, e₁⟩ := transPt_some hC (nonsingular_generic E)
  rw [Genuine.genericPoint, e₁, ptX]
  change _ = Affine.Point.some _ _ _
  rw [Affine.Point.some.injEq]
  refine ⟨?_, ?_⟩
  · change omegaEquiv hC (xMod E C) = _
    rw [omegaEquiv_xMod]
    exact (embE_genX E').symm
  · change omegaEquiv hC (yMod E C) = _
    rw [omegaEquiv_yMod]
    rw [yG, hemiOmegaEquiv_algebraMap]
    rfl

/-- **The transport of a rational point** is the rational point of `C • E = E'`. -/
lemma transPt_base (P : E.toAffine.Point) :
    transPt hC (Genuine.base E P) =
      Iut.Anabelian.pointMap E' (algebraMap K Ω') (pointCongr hC (vcEquiv C E P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · obtain ⟨h₁, e₁⟩ := transPt_some hC ((E.toAffine.map_nonsingular
      (algebraMap K (Ω E)).injective x y).mpr h)
    obtain ⟨h₂, e₂⟩ := pointCongr_some' hC ((nonsingular_vc C E x y).mp h)
    change transPt hC (Affine.Point.some _ _ _) = _
    rw [e₁, vcEquiv_apply, vcPoint_some, e₂, Iut.Anabelian.pointMap_some,
      Affine.Point.some.injEq]
    simp only [← map_sub, ← map_pow, ← map_div₀, ← map_mul, AlgEquiv.commutes]
    exact ⟨rfl, rfl⟩

/-- `φσφ⁻¹` fixes the rational points of `E'(Ω')`. -/
lemma act_pointMap (τ : Ω' ≃ₐ[K₀ K (coordT (xN E'))] Ω') (P : E'.toAffine.Point) :
    CurvesJacobian.Cusp.act E' τ (Iut.Anabelian.pointMap E' (algebraMap K Ω') P) =
      Iut.Anabelian.pointMap E' (algebraMap K Ω') P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · change Affine.Point.map (W' := E'.toAffine) (resK E' τ) (Affine.Point.some _ _ _) = _
    rw [Affine.Point.map_some, Iut.Anabelian.pointMap_some, Affine.Point.some.injEq]
    exact ⟨(resK E' τ).commutes x, (resK E' τ).commutes y⟩

/-- **The transport step**: if `φσφ⁻¹` moves MR14's division point `ptM ℓ` by the rational point
of `P₀ ∈ E(K)` and the `ℓ`-torsion of `E'(Ω')` is rational, then `σ` moves `Q_ℓ` (`divSys`) by
`P₀`. (Another `ℓ`-division point of the generic point differs from `ptM ℓ` by a rational
`ℓ`-torsion point, which `φσφ⁻¹` fixes.) -/
theorem act_Qpt_sub_of {σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E} (hσ : σ ∈ (dataXG E).HL) {ℓ : ℕ}
    [NeZero ℓ]
    (hrat : ∀ T : Pt', ℓ • T = 0 → ∃ P : E'.toAffine.Point,
      T = Iut.Anabelian.pointMap E' (algebraMap K Ω') P) {P₀ : E.toAffine.Point}
    (hcore : CurvesJacobian.Cusp.act E' (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ)
        (ptM E' ℓ) - ptM E' ℓ = transPt hC (Genuine.base E P₀)) :
    Genuine.act E (galHom E σ) (Qpt E ℓ) - Qpt E ℓ = Genuine.base E P₀ := by
  set σ' := galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ with hσ'
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have heff : effLevel ℓ = ℓ := by unfold effLevel; rw [if_neg (NeZero.ne ℓ)]
  have hQ : ℓ • Qpt E ℓ = Genuine.genericPoint E := by
    have h := (compatible_divSys_of_charZero E).2 ℓ 1 hℓ one_pos
    rw [mul_one, (compatible_divSys_of_charZero E).1] at h
    rw [Qpt, heff]; exact h
  have hσL : ∀ z ∈ (hemiData E').L, σ' z = z := fun z hz =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp ((mem_HL_iff hC σ).mp hσ) z hz
  -- `T = φ(Q_ℓ) - ptM ℓ` is rational `ℓ`-torsion
  set T := transPt hC (Qpt E ℓ) - ptM E' ℓ with hT
  have hTt : ℓ • T = 0 := by
    rw [hT, smul_sub, ← map_nsmul, hQ, transPt_genericPoint, nsmul_ptM, sub_self]
  obtain ⟨P, hP⟩ := hrat T hTt
  have hfixT : CurvesJacobian.Cusp.act E' σ' T = T := by rw [hP, act_pointMap]
  apply transPt_injective hC
  rw [map_sub, transPt_act, ← hcore]
  have e : transPt hC (Qpt E ℓ) = ptM E' ℓ + T := by rw [hT]; abel
  rw [e, map_add, hfixT]
  abel

end Transport

end Iut.EtaleTheta.CoordChange
