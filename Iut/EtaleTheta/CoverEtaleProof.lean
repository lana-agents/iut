/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaRootTemp
import Iut.EtaleTheta.MulByNGalois
import Iut.Util.SkipPremiseIndex
import EllipticCurves.Torsion.TwoTorsionOrder
import EllipticCurves.Torsion.DivisionPolynomialEval

/-!
# The genuine cover `X̲ → X` is finite étale (WP-CEV)

Setting (generic): an elliptic curve `E` over a field `K` of characteristic `0`, the genuine model
curve `X̲ = (E, ℓ, M, false)` and `X = E ∖ {O}` of `Anabelian/Genuine` (`galoisData E ℓ M false`,
`dataXG E = galoisData E 1 ⊥ false`), with `hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false` (the cover
`X̲ → X`). This file **proves** `CoverEtale E hgp` (`EtaleTheta/ThetaRootTemp.lean`): the map of
coordinate rings `R_X → R_X̲` (`coverAlgebra`, the integral closures of `K[x]` in
`L_X = Ω^{H_L(X)}` and in `L_X̲`) is étale and finite. No named hypothesis is used.

## The proof

* **Finite**: pi1's `AffOrbicurve.module_finite_of_charZero`.
* **Étale**: by pi1's inertia criterion `AffOrbicurve.etale_iff_inertia` it suffices that every
  `σ` in the inertia group `I_W` of a valuation subring `W ⊆ Ω(E)` centered on the `x`-line
  (`K ⊆ W`, `x ∈ W`) that fixes `L_X` (i.e. the generic point `G`) satisfies
  `σ(Q_ℓ) − Q_ℓ ∈ M` (`mem_HL_cover_of_inertia`). We show `σ(Q_ℓ) = Q_ℓ`:
  1. transport `σ` along `φ = omegaEquiv` (trivial change of variables `C = 1`) to
     `K(Ē)^alg`: `φσφ⁻¹` lies in the inertia group of `φ(W)` (`mem_inertia_conj`), which is
     centered (`isCentered_valW`), and fixes MR14's `L_X = K(E)` (`mem_HL_iff`);
  2. MR14's **proved** `etale_mulByNField` (the finite étale `[m]^* : K[E] → K[E][1/ψ_m]` of
     curves-jacobian, `m = effLevel ℓ`) and pi1's criterion (forward direction) give that
     `φσφ⁻¹` fixes the source `L_m` of `[m]`, so `σ` fixes the point `P = φ⁻¹(ptM)` of `E(Ω(E))`,
     and `m P = G` (MR14's `nsmul_ptM`);
  3. `m Q_ℓ = G` (`Genuine.divSys` is a compatible system), so `Q_ℓ − P` is `m`-torsion; its
     coordinates are algebraic over `K` (`isIntegral_of_nsmul_eq_zero`), and an inertia element
     fixes every element algebraic over `K ⊆ W` (`inertia_fix_of_isIntegral`). Hence `σ` fixes
     `Q_ℓ = P + (Q_ℓ − P)`.

Nothing about `M` beyond `hgp` is used (the argument shows the stronger `σ(Q_ℓ) = Q_ℓ`), so the
statement holds for every model curve `(E, ℓ, M, false)` over `X`. `thetaRootTemp_of_field`:
the reduction `thetaRootTemp_of` with its input `CoverEtale` discharged, so `ThetaRootTemp`
follows from `ThetaRootField` alone. `ThetaRootField` is **not** proved here.
-/

universe u

open Polynomial AffOrbicurve Pi1.Orbifold

noncomputable section

namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

/-! ### Inertia fixes the elements algebraic over the base field -/

section Inertia

variable {k : Type*} {P Ω : Type u} [Field k] [Field P] [Field Ω] [Algebra k Ω] [Algebra P Ω]

/-- An element of `Ω` integral over a field `k ⊆ W` lies in the valuation subring `W`. -/
lemma mem_of_isIntegral {W : ValuationSubring Ω} (hk : ∀ c : k, algebraMap k Ω c ∈ W) {a : Ω}
    (ha : IsIntegral k a) : a ∈ W := by
  let f : k →+* W := (algebraMap k Ω).codRestrict W.toSubring hk
  have h : IsIntegral W a :=
    IsIntegral.map_of_comp_eq f (RingHom.id Ω) (RingHom.ext fun _ => rfl) ha
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  rw [← hb]
  exact b.2

/-- **An inertia element fixes every element algebraic over a field `k ⊆ W`**: if
`σ ∈ I_W` and `a`, `σ a` are integral over `k`, then `σ a = a` (`σ a - a` is integral over `k`,
so it is `0` or a unit of `W`, and it lies in the maximal ideal of `W`). -/
lemma inertia_fix_of_isIntegral {W : ValuationSubring Ω} (hk : ∀ c : k, algebraMap k Ω c ∈ W)
    {σ : Ω ≃ₐ[P] Ω} (hσ : σ ∈ GaloisPi1.inertia (P := P) W) {a : Ω} (ha : IsIntegral k a)
    (hσa : IsIntegral k (σ a)) : σ a = a := by
  by_contra hne
  have hd0 : σ a - a ≠ 0 := sub_ne_zero.mpr hne
  have hd : IsIntegral k (σ a - a) := hσa.sub ha
  have hlt : W.valuation (σ a - a) < 1 := hσ a (mem_of_isIntegral hk ha)
  have hinv : (σ a - a)⁻¹ ∈ W := mem_of_isIntegral hk hd.inv
  have h1 : 1 < W.valuation (σ a - a)⁻¹ := by
    rw [Valuation.one_lt_val_iff _ (inv_ne_zero hd0), inv_inv]
    exact hlt
  exact absurd ((ValuationSubring.valuation_le_one_iff W _).mpr hinv) (not_le.mpr h1)

end Inertia

/-! ### Torsion points have coordinates algebraic over the base field -/

section Torsion

variable {K F : Type*} [Field K] [CharZero K] [Field F] [Algebra K F] (E : WeierstrassCurve K)
  [E.IsElliptic]

/-- **The coordinates of an `m`-torsion point are algebraic over `K`** (`m ≠ 0`, characteristic
`0`): `x` is a root of `ΨSq_m ≠ 0` and `(2y + a₁x + a₃)² = ΨSq_2(x)`. -/
lemma isIntegral_of_nsmul_eq_zero {m : ℕ} (hm : m ≠ 0) {x y : F}
    (h : (E.baseChange F).toAffine.Nonsingular x y)
    (hT : m • (WeierstrassCurve.Affine.Point.some x y h : (E.baseChange F).toAffine.Point) = 0) :
    IsIntegral K x ∧ IsIntegral K y := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hψ := (WeierstrassCurve.Affine.nsmul_eq_zero_iff_ψ_evalEval_eq_zero_of_isElliptic
    two_ne_zero h m).mp hT
  have hsq := WeierstrassCurve.Affine.ψ_sq_evalEval h.1 (m : ℤ)
  rw [hψ, zero_pow two_ne_zero, WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq,
    eval_map_algebraMap] at hsq
  have hm' : ((m : ℤ) : K) ≠ 0 := by exact_mod_cast hm
  have hne : E.ΨSq (m : ℤ) ≠ 0 := fun h0 => by
    have := E.leadingCoeff_ΨSq hm'
    rw [h0, leadingCoeff_zero] at this
    exact pow_ne_zero 2 hm' this.symm
  have hx : IsIntegral K x := IsAlgebraic.isIntegral ⟨_, hne, hsq.symm⟩
  refine ⟨hx, ?_⟩
  have h2 := WeierstrassCurve.Affine.ψ_sq_evalEval h.1 2
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_ΨSq, eval_map_algebraMap,
    WeierstrassCurve.ψ_two, WeierstrassCurve.ψ₂, WeierstrassCurve.Affine.evalEval_polynomialY] at h2
  have hw : IsIntegral K (2 * y + (E.baseChange F).a₁ * x + (E.baseChange F).a₃) :=
    IsIntegral.of_pow two_pos (h2 ▸ (show IsIntegral K (aeval x (E.ΨSq 2)) from
      (Algebra.adjoin_le (S := integralClosure K F) (Set.singleton_subset_iff.mpr hx))
        (Polynomial.aeval_mem_adjoin_singleton K x)))
  have ha₁ : (E.baseChange F).a₁ = algebraMap K F E.a₁ := rfl
  have ha₃ : (E.baseChange F).a₃ = algebraMap K F E.a₃ := rfl
  have e : y = algebraMap K F (1 / 2) *
      ((2 * y + (E.baseChange F).a₁ * x + (E.baseChange F).a₃) - algebraMap K F E.a₁ * x -
        algebraMap K F E.a₃) := by
    rw [ha₁, ha₃, map_div₀, map_one, map_ofNat]
    field_simp
    ring
  rw [e]
  exact (isIntegral_algebraMap.mul ((hw.sub (isIntegral_algebraMap.mul hx)).sub
    isIntegral_algebraMap))

end Torsion


/-! ### The inertia condition for the genuine cover -/

section Cover

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian
open CurvesJacobian.Cusp Anabelian Anabelian.Genuine Iut.Reconstruction.HemiGenuine

variable {K : Type u} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]

lemma valuation_lt_one_iff_inv {F : Type*} [Field F] (W : ValuationSubring F) (z : F) :
    W.valuation z < 1 ↔ z = 0 ∨ z⁻¹ ∉ W := by
  by_cases hz : z = 0
  · simp [hz]
  · have h : W.valuation z < 1 ↔ 1 < W.valuation z⁻¹ := by
      rw [Valuation.one_lt_val_iff _ (inv_ne_zero hz), inv_inv]
    rw [h, ← not_le, ValuationSubring.valuation_le_one_iff]
    simp [hz]

omit [CharZero K] [E.IsElliptic] in
lemma hC1 : (1 : VariableChange K) • E = E := one_smul _ _

/-- `Ω(E) ≃ₐ[K] K(Ē)^alg` for the trivial change of variables (`omegaEquiv`). -/
abbrev phi1 : Ω E ≃ₐ[K] FFClosure (curveE E) := omegaEquiv (hC1 E)

/-- The valuation subring `φ(W)` of `K(Ē)^alg`. -/
abbrev valW (W : ValuationSubring (Ω E)) : ValuationSubring (FFClosure (curveE E)) :=
  W.comap (phi1 E).symm.toRingEquiv.toRingHom

/-- **Conjugation by `φ` maps the inertia group of `W` into that of `φ(W)`.** -/
lemma mem_inertia_conj {W : ValuationSubring (Ω E)} {σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E}
    (hσ : σ ∈ GaloisPi1.inertia (P := K₀ K (xG E)) W) :
    galConjMul (phi1 E).toRingEquiv (rangeIff (hC1 E)) σ ∈
      GaloisPi1.inertia (P := K₀ K (coordT (xN E))) (valW E W) := by
  intro a ha
  have ha' : (phi1 E).symm a ∈ W := ha
  have e : galConjMul (phi1 E).toRingEquiv (rangeIff (hC1 E)) σ a - a =
      phi1 E (σ ((phi1 E).symm a) - (phi1 E).symm a) := by
    rw [galConjMul_apply, map_sub, AlgEquiv.apply_symm_apply]
    rfl
  rw [valuation_lt_one_iff_inv, e]
  rcases (valuation_lt_one_iff_inv W _).mp (hσ _ ha') with h0 | hinv
  · left
    rw [h0, map_zero]
  · right
    intro hmem
    apply hinv
    have : (phi1 E).symm (phi1 E (σ ((phi1 E).symm a) - (phi1 E).symm a))⁻¹ ∈ W := hmem
    rwa [map_inv₀, AlgEquiv.symm_apply_apply] at this

lemma isCentered_valW {W : ValuationSubring (Ω E)} (hW : IsCentered K (xG E) W) :
    IsCentered K (coordT (xN E)) (valW E W) := by
  refine ⟨fun c => ?_, ?_⟩
  · change (phi1 E).symm (algebraMap K _ c) ∈ W
    rw [AlgEquiv.commutes]
    exact hW.1 c
  · change (phi1 E).symm (coordT (xN E)) ∈ W
    rw [omegaEquiv_symm_coordT]
    exact A₀_le hW ⟨_, xMod_mem_A₀⟩

omit [CharZero K] [E.IsElliptic] in
lemma xMod_one : xMod E (1 : VariableChange K) = xG E := by
  change (xG E - algebraMap K _ 0) / algebraMap K _ ((1 : Kˣ) : K) ^ 2 = xG E
  simp

omit [CharZero K] [E.IsElliptic] in
lemma yMod_one : yMod E (1 : VariableChange K) = yG E := by
  change (yG E - algebraMap K _ 0 - algebraMap K _ 0 * (xG E - algebraMap K _ 0)) /
    algebraMap K _ ((1 : Kˣ) : K) ^ 3 = yG E
  simp

/-- `φ⁻¹ ∘ embE` is the inclusion `K(E) ⊆ Ω(E)` on the generators. -/
lemma phi1_symm_embE_genX :
    (phi1 E).symm (embE E (WeierstrassCurve.Affine.CoordinateRing.genX E.toAffine)) = xG E := by
  rw [embE_genX, omegaEquiv_symm_coordT, xMod_one]

lemma phi1_symm_embE_genY :
    (phi1 E).symm (embE E (WeierstrassCurve.Affine.CoordinateRing.genY E.toAffine)) = yG E := by
  have h : embE E (WeierstrassCurve.Affine.CoordinateRing.genY E.toAffine) =
      hemiOmegaEquiv E (yG E) := by
    rw [yG, hemiOmegaEquiv_algebraMap]
    rfl
  rw [h, ← omegaEquiv_yMod (hC1 E), AlgEquiv.symm_apply_apply, yMod_one]

/-- **The inertia condition for `X̲ → X`**: an element of the inertia group of a valuation
subring `W ⊆ Ω` centered on the `x`-line (`k ⊆ W`, `x ∈ W`) fixing `L_X = K(E)` fixes `L_X̲`.
Proof: through `φ = omegaEquiv`, it fixes the source `L_m` of MR14's étale `[m]`
(`etale_mulByNField`, `m = ℓ`), hence the point `P = φ⁻¹(ptM)` with `m P = G`; it fixes the
`m`-torsion point `Q_ℓ − P` (coordinates algebraic over `K`, `inertia_fix_of_isIntegral`), hence
`Q_ℓ`. -/
theorem mem_HL_cover_of_inertia {ℓ : ℕ} (M : AddSubgroup E.toAffine.Point)
    {W : ValuationSubring (Ω E)} (hW : IsCentered K (xG E) W) {σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E}
    (hσI : σ ∈ GaloisPi1.inertia (P := K₀ K (xG E)) W) (hσL : σ ∈ (dataXG E).HL) :
    σ ∈ (galoisData E ℓ M false).HL := by
  set m := effLevel ℓ with hm_def
  haveI : NeZero m := ⟨(effLevel_pos ℓ).ne'⟩
  have hm := (etale_iff_inertia (transcendental_tau E) (hemiL_le_mulByNField E m)).mp
    (etale_mulByNField E m) (valW E W) (isCentered_valW E hW)
    ⟨mem_inertia_conj E hσI, (mem_HL_iff (hC1 E) σ).mp hσL⟩
  have hfixM : ∀ f : E.toAffine.FunctionField,
      σ ((phi1 E).symm (mulByNEmb E m f)) = (phi1 E).symm (mulByNEmb E m f) := fun f => by
    have h1 := (IntermediateField.mem_fixingSubgroup_iff _ _).mp hm _ ⟨f, rfl⟩
    rw [galConjMul_apply] at h1
    apply (phi1 E).injective
    rw [AlgEquiv.apply_symm_apply]
    exact h1
  have hgal : ∀ z : Ω E, galHom E σ z = σ z := fun z => galEquiv_symm_apply E σ z
  -- the division point `P = φ⁻¹(ptM)` of the generic point
  let ψ : FFClosure (curveE E) →ₐ[K] Ω E := (phi1 E).symm.toAlgHom
  let P : Pt E := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) ψ (ptM E m)
  have hP : m • P = genericPoint E := by
    change m • WeierstrassCurve.Affine.Point.map (W' := E.toAffine) ψ (ptM E m) = _
    rw [← map_nsmul, nsmul_ptM, CurvesJacobian.Cusp.ptX, WeierstrassCurve.Affine.Point.map_map]
    have key : ∀ (x y : Ω E) (h : (E⁄(Ω E)).toAffine.Nonsingular x y), x = xG E → y = yG E →
        (WeierstrassCurve.Affine.Point.some x y h : Pt E) = genericPoint E := by
      rintro x y h rfl rfl
      rfl
    exact key _ _ _ (phi1_symm_embE_genX E) (phi1_symm_embE_genY E)
  have hQ : m • Qpt E ℓ = genericPoint E := by
    have h := (compatible_divSys_of_charZero E).2 m 1 (effLevel_pos ℓ) one_pos
    rw [mul_one, (compatible_divSys_of_charZero E).1] at h
    exact h
  have fixSome : ∀ (x y : Ω E) (h : (E⁄(Ω E)).toAffine.Nonsingular x y), σ x = x → σ y = y →
      Genuine.act E (galHom E σ) (WeierstrassCurve.Affine.Point.some x y h) =
        WeierstrassCurve.Affine.Point.some x y h := fun x y h hx hy =>
    act_eq_self_of_fix E _ _ ((hgal x).trans hx) ((hgal y).trans hy)
  have hactP : Genuine.act E (galHom E σ) P = P := by
    have eP : P = WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (ψ.comp (mulByNEmb E m))
        (genPt E) := WeierstrassCurve.Affine.Point.map_map _ _ _
    rw [eP, genPt, WeierstrassCurve.Affine.CoordinateRing.genericPoint]
    exact fixSome _ _ _ (hfixM _) (hfixM _)
  have hactT : ∀ T : Pt E, m • T = 0 → Genuine.act E (galHom E σ) T = T := by
    rintro (_ | ⟨x, y, h⟩) hT
    · rfl
    · obtain ⟨hx, hy⟩ := isIntegral_of_nsmul_eq_zero E (NeZero.ne m) h hT
      have hfix : ∀ z : Ω E, IsIntegral K z → σ z = z := fun z hz =>
        inertia_fix_of_isIntegral hW.1 hσI hz
          (hz.map (σ.toAlgHom.restrictScalars K))
      exact fixSome _ _ _ (hfix _ hx) (hfix _ hy)
  have hT : m • (Qpt E ℓ - P) = 0 := by rw [smul_sub, hQ, hP, sub_self]
  have hfixQ : Genuine.act E (galHom E σ) (Qpt E ℓ) = Qpt E ℓ := by
    have e : Qpt E ℓ = P + (Qpt E ℓ - P) := (add_sub_cancel P _).symm
    rw [e, map_add, hactP, hactT _ hT]
  change galHom E σ ∈ Hgp E ℓ M false
  rw [mem_Hgp_false, hfixQ, sub_self]
  exact zero_mem _

/-- `coverAlgebra` is pi1's `algRing` of the inclusion `L_X ≤ L_X̲` (the same ring map). -/
lemma coverAlgebra_eq {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point}
    (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false) :
    coverAlgebra E hgp = algRing (xG E) (L_le_cover E hgp) := by
  unfold coverAlgebra algRing
  congr 1

/-- **`CoverEtale` holds: the genuine cover `X̲ → X` is finite étale** on coordinate rings
(`R_X → R_X̲`). Étale by pi1's inertia criterion `etale_iff_inertia` and
`mem_HL_cover_of_inertia`; finite by pi1's `module_finite_of_charZero`. -/
theorem coverEtale {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point}
    (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false) : CoverEtale E hgp := by
  have hLN := L_le_cover E hgp
  have key := (etale_iff_inertia (transcendental_xG E) hLN).mpr fun W hW σ hσ => by
    obtain ⟨hσI, hσL⟩ := hσ
    rw [SetLike.mem_coe, GaloisData.fixingSubgroup_L] at hσL ⊢
    exact mem_HL_cover_of_inertia E M hW hσI hσL
  unfold CoverEtale
  rw [coverAlgebra_eq]
  exact ⟨key, module_finite_of_charZero (transcendental_xG E) hLN⟩

end Cover

/-! ### The reduction of `ThetaRootTemp` without `CoverEtale` -/

section Main

open WeierstrassCurve TateCurvesTheta Anabelian Anabelian.Genuine TemperedFundamentalGroups.Kummer
open Iut.Reconstruction.HemiGenuine

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **`ThetaRootField hC j ⇒ ThetaRootTemp`**: `thetaRootTemp_of` with its input `CoverEtale`
discharged by `coverEtale`. -/
theorem thetaRootTemp_of_field (j : ℕ) (hF : ThetaRootField h2 h12 hs ℓ M hC j) :
    ThetaRootTemp h12 hs hO hgp hC hV :=
  thetaRootTemp_of h2 h12 hs hO hgp hC hV (coverEtale E hgp) j hF

end Main

end Iut.EtaleTheta.CoordChange

end

skip_premise_index
