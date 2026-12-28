/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.GaussThetaV
import Iut.Multiradial.MonoTheta.ThetaClassBasePoint
import Iut.Util.SkipPremiseIndex

/-!
# WIP
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.Multiradial.MonoTheta

attribute [local instance low] Classical.propDecidable

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.CoordChange

/-! ### The étale Kummer class at a conjugate (generic) -/

section KummerConj

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  [CharZero k] [IsGalois (K₀ k t) Ω] [IsSepClosed Ω]

/-- **The étale Kummer class `κ_n(u)` at `c⁻¹ h c` equals its value at `h`** if `c` fixes `μ_n`
and the chosen root `u^{1/n}` (and `h` acts trivially on `μ_n`): evaluation at elements acting
trivially is multiplicative (`ContH1.evalTriv_mul`), and `κ_n(u)` vanishes at `c^{±1}`
(`evalTriv_kummerMap_eq_one`). -/
theorem evalTriv_kummerMap_conj (D : Pi1.Orbifold.GaloisData k t) (n : ℕ) [NeZero n]
    (u : units D) (c h : D.H) (hc : ∀ ζ : Mu n Ω, (c : Pi D) • ζ = ζ)
    (hcr : (c : Ω ≃ₐ[K₀ k t] Ω) ((kummerRoot n (F D) Ω (u : (F D)ˣ) : Ωˣ) : Ω) =
      kummerRoot n (F D) Ω (u : (F D)ˣ))
    (hh : ∀ ζ : Mu n Ω, (h : Pi D) • ζ = ζ)
    (hchc : ∀ ζ : Mu n Ω, ((c⁻¹ * h * c : D.H) : Pi D) • ζ = ζ) :
    ContH1.evalTriv ((c⁻¹ * h * c : D.H) : Pi D) hchc (kummerMap D n u) =
      ContH1.evalTriv (h : Pi D) hh (kummerMap D n u) := by
  have hci : ∀ ζ : Mu n Ω, ((c⁻¹ : D.H) : Pi D) • ζ = ζ := fun ζ => by
    conv_lhs => rw [← hc ζ]
    rw [← mul_smul, ← QuotientGroup.mk_mul, inv_mul_cancel, QuotientGroup.mk_one, one_smul]
  have hcir : ((c⁻¹ : D.H) : Ω ≃ₐ[K₀ k t] Ω) ((kummerRoot n (F D) Ω (u : (F D)ˣ) : Ωˣ) : Ω) =
      kummerRoot n (F D) Ω (u : (F D)ˣ) := by
    conv_lhs => rw [← hcr]
    change ((c : Ω ≃ₐ[K₀ k t] Ω)⁻¹) ((c : Ω ≃ₐ[K₀ k t] Ω) _) = _
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hch : ∀ ζ : Mu n Ω, ((c⁻¹ * h : D.H) : Pi D) • ζ = ζ := fun ζ => by
    rw [QuotientGroup.mk_mul, mul_smul, hh, hci]
  have e1 : ((c⁻¹ * h * c : D.H) : Pi D) = ((c⁻¹ * h : D.H) : Pi D) * (c : Pi D) :=
    QuotientGroup.mk_mul _ _ _
  have e2 : ((c⁻¹ * h : D.H) : Pi D) = ((c⁻¹ : D.H) : Pi D) * (h : Pi D) :=
    QuotientGroup.mk_mul _ _ _
  have h1 : ∀ ζ : Mu n Ω, (((c⁻¹ * h : D.H) : Pi D) * (c : Pi D)) • ζ = ζ := fun ζ => by
    simpa only [e1] using hchc ζ
  have h2 : ∀ ζ : Mu n Ω, (((c⁻¹ : D.H) : Pi D) * (h : Pi D)) • ζ = ζ := fun ζ => by
    simpa only [e2] using hch ζ
  have k1 := evalTriv_kummerMap_eq_one D n u c hc hcr
  have k2 := evalTriv_kummerMap_eq_one D n u c⁻¹ hci hcir
  calc ContH1.evalTriv ((c⁻¹ * h * c : D.H) : Pi D) hchc (kummerMap D n u)
      = ContH1.evalTriv (((c⁻¹ * h : D.H) : Pi D) * (c : Pi D)) h1 (kummerMap D n u) :=
        evalTriv_congr (kummerMap D n u) e1 hchc h1
    _ = ContH1.evalTriv ((c⁻¹ * h : D.H) : Pi D) hch (kummerMap D n u) *
          ContH1.evalTriv (c : Pi D) hc (kummerMap D n u) :=
        ContH1.evalTriv_mul hch hc h1 _
    _ = ContH1.evalTriv (((c⁻¹ : D.H) : Pi D) * (h : Pi D)) h2 (kummerMap D n u) * 1 :=
        congrArg₂ (· * ·) (evalTriv_congr (kummerMap D n u) e2 hch h2) k1
    _ = (ContH1.evalTriv ((c⁻¹ : D.H) : Pi D) hci (kummerMap D n u) *
          ContH1.evalTriv (h : Pi D) hh (kummerMap D n u)) * 1 :=
        congrArg (· * 1) (ContH1.evalTriv_mul hci hh h2 _)
    _ = ContH1.evalTriv (h : Pi D) hh (kummerMap D n u) := by
        exact (mul_one _).trans ((congrArg (· * ContH1.evalTriv (h : Pi D) hh (kummerMap D n u))
          k2).trans (one_mul _))

end KummerConj

/-! ### The pulled-back class at two base points (chosen system) -/

section Move

open Anabelian Anabelian.Genuine CurvesJacobian Reconstruction.HemiGenuine

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)
  {V' : ValuationSubring (Ω E)} (hV' : V'.comap (algebraMap K (Ω E)) = O)

local notation "Ωq" => FFClosure (curveE t.tateCurve)
local notation "τq" => coordT (xN t.tateCurve)

set_option maxHeartbeats 4000000 in
-- the chosen system and `ι` at concrete Tate-curve objects are slow to unify
/-- **The pulled-back theta class at two base points** (generic in the data of
`ThetaClassPull.lean`, chosen system; **proved**). Let `γ ∈ P` (base point `V`) and `γ' ∈ P'`
(base point `V'`) act trivially on `μ_n`, let `σ' ∈ H_X̲` lift the image of `γ'` in `Π_X̲` and
`ê ∈ H_X̲` be such that `ê⁻¹ σ' ê` lifts the image of `γ`. If the conjugates `φ σ' φ⁻¹`,
`φ ê φ⁻¹` lie in the level `L (n - 1)` of the chosen system (`ρ'`, `c`), `ρ'` acts trivially on
`μ_n`, and `c` fixes `μ_n` and the chosen `n`-th root of `η_{n-1}`, then the two pulled-back
classes take the same value at `γ` and at `γ'`. (WP-F2's `evalTriv_classOfIotaP_eq` at both base
points and `evalTriv_kummerMap_conj`.) -/
theorem evalTriv_thetaClassPull_conj (n : ℕ) [NeZero n]
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P)
    (P' : Subgroup (TempPi (galoisData E ℓ M false) O V' hV'))
    (h1' : ThetaYddCompat h2 h12 hs hO hgp hC hV' P')
    (γ : P) (hγ : ∀ z : Mu n (Ω E), γ • z = z) (γ' : P') (hγ' : ∀ z : Mu n (Ω E), γ' • z = z)
    (σ' ê : (galoisData E ℓ M false).H)
    (hσ' : (σ' : Pi (galoisData E ℓ M false)) =
      tempToPi (galoisData E ℓ M false) O V' hV' (γ' : TempPi (galoisData E ℓ M false) O V' hV'))
    (hσ : ((ê⁻¹ * σ' * ê : (galoisData E ℓ M false).H) : Pi (galoisData E ℓ M false)) =
      tempToPi (galoisData E ℓ M false) O V hV (γ : TempPi (galoisData E ℓ M false) O V hV))
    (ρ' c : (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
      (thetaSysL_open h2 h12 hs O hO (n - 1))).H)
    (hρ' : (ρ' : Ωq ≃ₐ[K₀ K τq] Ωq) =
      galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (σ' : Ω E ≃ₐ[K₀ K (xG E)] Ω E))
    (hc : (c : Ωq ≃ₐ[K₀ K τq] Ωq) =
      galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E))
    (hρμ : ∀ z : Mu n Ωq, (ρ' : Pi (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z)
    (hcμ : ∀ z : Mu n Ωq, (c : Pi (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z)
    (hcr : (c : Ωq ≃ₐ[K₀ K τq] Ωq) ((kummerRoot n (F (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) Ωq
        (thetaSysEta h2 h12 hs O hO (n - 1) : (F (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))))ˣ) :
          Ωqˣ) : Ωq) =
      kummerRoot n (F (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) Ωq
        (thetaSysEta h2 h12 hs O hO (n - 1) : (F (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))))ˣ)) :
    ContH1.evalTriv γ hγ (thetaClassPull h2 h12 hs hO hgp hC hV P h1 n) =
      ContH1.evalTriv γ' hγ' (thetaClassPull h2 h12 hs hO hgp hC hV' P' h1' n) := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  set cj := galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
  have hcρc : ((c⁻¹ * ρ' * c : (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))).H) :
        Ωq ≃ₐ[K₀ K τq] Ωq) = cj (ê⁻¹ * σ' * ê : (galoisData E ℓ M false).H) := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hρ', hc, Subgroup.coe_mul,
      Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_mul, map_inv]
  have hcρcμ : ∀ z : Mu n Ωq, ((c⁻¹ * ρ' * c : (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))).H) :
        Pi (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
          (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z := fun z => by
    have hci : ∀ z : Mu n Ωq, ((c⁻¹ : (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))).H) :
          Pi (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
            (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z := fun z => by
      conv_lhs => rw [← hcμ z]
      rw [← mul_smul, ← QuotientGroup.mk_mul, inv_mul_cancel, QuotientGroup.mk_one, one_smul]
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, mul_smul, mul_smul, hcμ, hρμ, hci]
  refine (evalTriv_classOfIotaP_eq hgp hC O hV (tateDataX O hO hs h12) (thetaSysEta h2 h12 hs O hO)
    (thetaSysC1 h2 h12 hs O hO _ _) P h1 n γ hγ (ê⁻¹ * σ' * ê) hσ (c⁻¹ * ρ' * c) hcρc
    hcρcμ).trans ?_
  refine Eq.trans ?_ (evalTriv_classOfIotaP_eq hgp hC O hV' (tateDataX O hO hs h12)
    (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO _ _) P' h1' n γ' hγ' σ' hσ' ρ' hρ'
    hρμ).symm
  exact congrArg (muMap hC n) (evalTriv_kummerMap_conj _ n _ c ρ' hcμ hcr hρμ hcρcμ)

end Move

end Iut.Multiradial.MonoTheta
