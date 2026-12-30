import Iut.EtaleTheta.TateCoordChange
import Iut.EtaleTheta.MulByNTorsion
import Iut.Cor312.ThetaData.VariableChangePoint

open WeierstrassCurve Polynomial

noncomputable section

universe u

namespace Iut.EtaleTheta.CoordChange

open Anabelian Anabelian.Genuine CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp
  Belyi Belyi.P1 Belyi.Anabelian Iut.Reconstruction.HemiGenuine AffOrbicurve Pi1.Orbifold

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

include hC in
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
  have e : transPt hC (Affine.Point.some x y h) =
      Affine.Point.map (W' := E'.toAffine) (omegaEquiv hC).toAlgHom
        (Affine.Point.some _ _ h₁) := by
    change Affine.Point.map (W' := E'.toAffine) (omegaEquiv hC).toAlgHom
      (pointCongr (vc_map_eq hC) (vcPoint _ _ (Affine.Point.some x y h))) = _
    rw [vcPoint_some, e₁]
    rfl
  rw [e]
  exact ⟨_, rfl⟩

/-- **Equivariance of the transport**: `σ` on `E(Ω(E))` corresponds to `φσφ⁻¹` on `E'(Ω')`. -/
lemma transPt_act (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) (P : (E⁄(Ω E)).toAffine.Point) :
    transPt hC (Genuine.act E (galHom E σ) P) =
      CurvesJacobian.Cusp.act E' (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ)
        (transPt hC P) := by
  rcases P with _ | ⟨x, y, h⟩
  · change transPt hC (Genuine.act E _ 0) = CurvesJacobian.Cusp.act E' _ (transPt hC 0)
    simp only [map_zero] <;> rfl
  · have hg : ∀ z : Ω E, galHom E σ z = σ z := fun z => galEquiv_symm_apply E σ z
    obtain ⟨h₃, e₃⟩ : ∃ h', Genuine.act E (galHom E σ) (Affine.Point.some x y h) =
        Affine.Point.some (galHom E σ x) (galHom E σ y) h' := ⟨_, rfl⟩
    obtain ⟨h₁, e₁⟩ := transPt_some hC h
    obtain ⟨h₂, e₂⟩ := transPt_some hC h₃
    rw [e₃, e₂, e₁]
    obtain ⟨h₄, e₄⟩ : ∃ h', CurvesJacobian.Cusp.act E'
        (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ) (Affine.Point.some _ _ h₁) =
        Affine.Point.some (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ
          (omegaEquiv hC ((x - algebraMap K (Ω E) C.r) / algebraMap K (Ω E) (C.u : K) ^ 2)))
          (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ
          (omegaEquiv hC ((y - algebraMap K (Ω E) C.t - algebraMap K (Ω E) C.s *
            (x - algebraMap K (Ω E) C.r)) / algebraMap K (Ω E) (C.u : K) ^ 3))) h' := ⟨_, rfl⟩
    rw [e₄]
    refine some_ext ?_ ?_
    · rw [galConjMul_apply]
      try simp only [hg]
      change _ = omegaEquiv hC (σ ((omegaEquiv hC).symm (omegaEquiv hC _)))
      have hx : σ ((x - algebraMap K (Ω E) C.r) / algebraMap K (Ω E) (C.u : K) ^ 2) =
          (σ x - algebraMap K (Ω E) C.r) / algebraMap K (Ω E) (C.u : K) ^ 2 := by
        rw [map_div₀, map_sub, map_pow, fix_algebraMap, fix_algebraMap]
      rw [AlgEquiv.symm_apply_apply, hx]
    · rw [galConjMul_apply]
      try simp only [hg]
      change _ = omegaEquiv hC (σ ((omegaEquiv hC).symm (omegaEquiv hC _)))
      have hy : σ ((y - algebraMap K (Ω E) C.t - algebraMap K (Ω E) C.s *
          (x - algebraMap K (Ω E) C.r)) / algebraMap K (Ω E) (C.u : K) ^ 3) =
          (σ y - algebraMap K (Ω E) C.t - algebraMap K (Ω E) C.s *
          (σ x - algebraMap K (Ω E) C.r)) / algebraMap K (Ω E) (C.u : K) ^ 3 := by
        rw [map_div₀, map_sub, map_sub, map_mul, map_sub, map_pow, fix_algebraMap, fix_algebraMap,
          fix_algebraMap, fix_algebraMap]
      rw [AlgEquiv.symm_apply_apply, hy]

/-- **The transport of the generic point** is MR14's generic point `P_X` of `E'`. -/
lemma transPt_genericPoint :
    transPt hC (Genuine.genericPoint E) = CurvesJacobian.Cusp.ptX E' := by
  obtain ⟨h₁, e₁⟩ := transPt_some hC (nonsingular_generic E)
  obtain ⟨h₂, e₂⟩ : ∃ h', CurvesJacobian.Cusp.ptX E' = Affine.Point.some
      (embE E' (WeierstrassCurve.Affine.CoordinateRing.genX E'.toAffine))
      (embE E' (WeierstrassCurve.Affine.CoordinateRing.genY E'.toAffine)) h' := ⟨_, rfl⟩
  rw [Genuine.genericPoint, e₁, e₂]
  refine some_ext ?_ ?_
  · change omegaEquiv hC (xMod E C) = _
    rw [omegaEquiv_xMod]
    exact (embE_genX E').symm
  · change omegaEquiv hC (yMod E C) = _
    rw [omegaEquiv_yMod, yG, hemiOmegaEquiv_algebraMap]
    rfl

/-- **The transport of a rational point** is the rational point of `C • E = E'`. -/
lemma transPt_base (P : E.toAffine.Point) :
    transPt hC (Genuine.base E P) =
      Iut.Anabelian.pointMap E' (algebraMap K Ω') (pointCongr hC (vcEquiv C E P)) := by
  rcases P with _ | ⟨x, y, h⟩
  · change transPt hC (Genuine.base E 0) =
      Iut.Anabelian.pointMap E' (algebraMap K Ω') (pointCongr hC (vcEquiv C E 0))
    simp only [map_zero] <;> rfl
  · obtain ⟨h₅, e₅⟩ : ∃ h', Genuine.base E (Affine.Point.some x y h) =
        Affine.Point.some (algebraMap K (Ω E) x) (algebraMap K (Ω E) y) h' := ⟨_, rfl⟩
    obtain ⟨h₁, e₁⟩ := transPt_some hC h₅
    obtain ⟨h₂, e₂⟩ := pointCongr_some' hC ((nonsingular_vc C E x y).mp h)
    obtain ⟨h₆, e₆⟩ : ∃ h', Iut.Anabelian.pointMap E' (algebraMap K Ω')
        (Affine.Point.some (vcX C x) (vcY C x y) h₂) =
        Affine.Point.some (algebraMap K Ω' (vcX C x)) (algebraMap K Ω' (vcY C x y)) h' :=
      ⟨_, rfl⟩
    rw [e₅, e₁, vcEquiv_apply, vcPoint_some, e₂, e₆]
    refine some_ext ?_ ?_
    · rw [vcX, map_div₀, map_sub, map_pow, AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes]
      simp [map_div₀, map_sub, map_pow]
    · rw [vcY, map_div₀, map_sub, map_sub, map_mul, map_sub, map_pow, AlgEquiv.commutes,
        AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes, AlgEquiv.commutes,
        AlgEquiv.commutes]
      simp [map_div₀, map_sub, map_pow, map_mul]

/-- `φσφ⁻¹` fixes the rational points of `E'(Ω')`. -/
lemma act_pointMap (τ : Ω' ≃ₐ[K₀ K (coordT (xN E'))] Ω') (P : E'.toAffine.Point) :
    CurvesJacobian.Cusp.act E' τ (Iut.Anabelian.pointMap E' (algebraMap K Ω') P) =
      Iut.Anabelian.pointMap E' (algebraMap K Ω') P := by
  rcases P with _ | ⟨x, y, h⟩
  · rfl
  · obtain ⟨h₆, e₆⟩ : ∃ h', Iut.Anabelian.pointMap E' (algebraMap K Ω')
        (Affine.Point.some x y h) =
        Affine.Point.some (algebraMap K Ω' x) (algebraMap K Ω' y) h' := ⟨_, rfl⟩
    obtain ⟨h₇, e₇⟩ : ∃ h', CurvesJacobian.Cusp.act E' τ (Affine.Point.some _ _ h₆) =
        Affine.Point.some (τ (algebraMap K Ω' x)) (τ (algebraMap K Ω' y)) h' := ⟨_, rfl⟩
    rw [e₆]
    exact e₇.trans (some_ext ((resK E' τ).commutes x) ((resK E' τ).commutes y))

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
