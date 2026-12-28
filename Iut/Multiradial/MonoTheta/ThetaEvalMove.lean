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

omit [IsSepClosed Ω] in
/-- An element of `H` fixing the `n`-th roots of unity of `Ω` acts trivially on `μ_n`. -/
theorem mk_smul_mu_eq_self (D : Pi1.Orbifold.GaloisData k t) (n : ℕ) [NeZero n] (h : D.H)
    (hfix : ∀ y : Ω, y ^ n = 1 → (h : Ω ≃ₐ[K₀ k t] Ω) y = y) (ζ : Mu n Ω) :
    (h : Pi D) • ζ = ζ := by
  apply Mu.ext
  apply Units.ext
  change toGalF D h ((Mu.val ζ : Ωˣ) : Ω) = _
  rw [toGalF_apply]
  exact hfix _ (by rw [← Units.val_pow_eq_pow_val, Mu.val_pow_n, Units.val_one])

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

set_option synthInstance.maxHeartbeats 200000 in
-- `DivisionMonoid (Pi DG)` is slow to find
omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **The image in `Π_X̲` of a Galois element of `D_{V'}` moved to `V` along `η`** is the class
of `ê⁻¹ τ ê`, for any lift `ê` of `transportPi η` (`tempToPi_conjEquiv_symm`,
`tempToPi_galoisToTempered`). -/
theorem tempToPi_moved (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V
      hV ≅ tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
    (ê : (galoisData E ℓ M false).H)
    (hê : (ê : Pi (galoisData E ℓ M false)) = transportPi (galoisData E ℓ M false) O V hV V' hV' ηF)
    (τ : decompositionGroup (galoisData E ℓ M false).R V') :
    tempToPi (galoisData E ℓ M false) O V hV
        ((PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ)) =
      ((ê⁻¹ * galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) * ê :
        (galoisData E ℓ M false).H) : Pi (galoisData E ℓ M false)) := by
  rw [tempToPi_conjEquiv_symm, tempToPi_galoisToTempered, ← hê, QuotientGroup.mk_mul,
    QuotientGroup.mk_mul, QuotientGroup.mk_inv]

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **The moved Galois element acts trivially on `μ_n`** if `τ` and the lift `ê` of the
transport fix the `n`-th roots of unity of `Ω(E)`. -/
theorem moved_smul_mu (n : ℕ) [NeZero n]
    (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V
      hV ≅ tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
    (ê : (galoisData E ℓ M false).H)
    (hê : (ê : Pi (galoisData E ℓ M false)) = transportPi (galoisData E ℓ M false) O V hV V' hV' ηF)
    (hêμ : ∀ y : Ω E, y ^ n = 1 → (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) y = y)
    (τ : decompositionGroup (galoisData E ℓ M false).R V')
    (hτμ : ∀ y : Ω E, y ^ n = 1 → (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y)
    (z : Mu n (Ω E)) :
    (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) • z = z := by
  change tempToPi (galoisData E ℓ M false) O V hV
    ((PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ)) • z = z
  rw [tempToPi_moved hV hV' ηF ê hê τ]
  refine mk_smul_mu_eq_self _ n _ (fun y hy => ?_) z
  have h1 : (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)⁻¹ y = y := by
    conv_lhs => rw [← hêμ y hy]
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  change (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)⁻¹ ((galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) :
    Ω E ≃ₐ[K₀ K (xG E)] Ω E) ((ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) y)) = y
  rw [hêμ y hy, galoisToH_apply, hτμ y hy, h1]

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- `φ ê φ⁻¹` fixes the `n`-th roots of unity of `K(Ē_q)^alg` if `ê` fixes those of `Ω(E)`. -/
lemma galConj_fix_roots (n : ℕ) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)
    (hêμ : ∀ y : Ω E, y ^ n = 1 → ê y = y) (y : Ωq) (hy : y ^ n = 1) :
    galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) ê y = y := by
  rw [galConjMul_apply]
  have : ((omegaEquiv hC).toRingEquiv.symm y) ^ n = 1 := by rw [← map_pow, hy, map_one]
  rw [hêμ _ this]
  exact (omegaEquiv hC).toRingEquiv.apply_symm_apply y

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- Galois elements of `D_{V'}` fixing the `n`-th roots of unity act trivially on `μ_n`. -/
lemma galoisToTempered_smul_mu (n : ℕ) [NeZero n]
    (τ : decompositionGroup (galoisData E ℓ M false).R V')
    (hτμ : ∀ y : Ω E, y ^ n = 1 → (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y)
    (z : Mu n (Ω E)) :
    galoisToTempered O (galoisData E ℓ M false).R (galoisData E ℓ M false).A hV' τ • z = z := by
  apply Mu.ext
  apply Units.ext
  rw [val_galoisToTempered_smul (O := O) (hV := hV') (galoisData E ℓ M false) n τ z]
  exact hτμ _ (by rw [← Units.val_pow_eq_pow_val, Mu.val_pow_n, Units.val_one])

set_option maxHeartbeats 4000000 in
-- the chosen system and `ι` at concrete Tate-curve objects are slow to unify
include h2 in
/-- **The theta class at a Galois element moved from `V'` to `V`** (generic in the data of
`ThetaClassPull.lean`, chosen system; **proved**). Let `η : F_V ≅ F_{V'}` be an isomorphism of
tempered fibre functors, `ê ∈ H_X̲` a lift of its étale transport (`transportPi η`) such that `ê`
fixes `μ_n(Ω(E))` and `φ ê φ⁻¹` fixes the level `L (n - 1)` of the chosen system and the chosen
`n`-th root of `η_{n-1}`. Let `τ ∈ D_{V'}` fix `μ_n` with `φ τ φ⁻¹` fixing `L 0` and `L (n - 1)`.
Then the pulled-back class at `V` (on any `P` containing the moved element and satisfying
`ThetaYddCompat`) takes at `η⁻¹ ∘ τ ∘ η` the value of `thetaClassFull` at `V'` at `τ`. -/
theorem evalTriv_thetaClassPull_moved (n : ℕ) [NeZero n]
    (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V
      hV ≅ tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
    (ê : (galoisData E ℓ M false).H)
    (hê : (ê : Pi (galoisData E ℓ M false)) = transportPi (galoisData E ℓ M false) O V hV V' hV' ηF)
    (hêμ : ∀ y : Ω E, y ^ n = 1 → (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) y = y)
    (hêL : ∀ x ∈ thetaSysL h2 h12 hs O hO (n - 1),
      galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) x = x)
    (hêr : galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)
        ((kummerRoot n (F (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) Ωq
        (thetaSysEta h2 h12 hs O hO (n - 1) : (F (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))))ˣ) :
          Ωqˣ) : Ωq) =
      kummerRoot n (F (fieldData (transcendental_tau t.tateCurve)
        (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) Ωq
        (thetaSysEta h2 h12 hs O hO (n - 1) : (F (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1))))ˣ))
    (τ : decompositionGroup (galoisData E ℓ M false).R V')
    (hτμ : ∀ y : Ω E, y ^ n = 1 → (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y)
    (hτ0 : ∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
      decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x)
    (hτn : ∀ x ∈ thetaSysL h2 h12 hs O hO (n - 1), ((conjIota hgp hC τ :
      decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x)
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P)
    (hP : (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) ∈ P) :
    ContH1.evalTriv ⟨_, hP⟩ (moved_smul_mu hV hV' n ηF ê hê hêμ τ hτμ)
        (thetaClassPull h2 h12 hs hO hgp hC hV P h1 n) =
      ContH1.evalTriv ⟨_, galoisToTempered_mem_piYddPre h2 h12 hs hO hgp hC hV' τ hτ0⟩
        (galoisToTempered_smul_mu hV' n τ hτμ)
        (thetaClassFull h2 h12 hs hO hgp hC hV' n) := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  set cj := galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
  set ρ' : (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
      (thetaSysL_open h2 h12 hs O hO (n - 1))).H :=
    galoisToH ((decompLevel (thetaSysL_open h2 h12 hs O hO) (n - 1) (conjIota hgp hC τ) hτn :
      decompositionGroup _ _) : Ωq ≃ₐ[_] Ωq)
  set c : (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO (n - 1))
      (thetaSysL_open h2 h12 hs O hO (n - 1))).H :=
    ⟨cj (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E), (IntermediateField.mem_fixingSubgroup_iff _ _).2 hêL⟩
  have hρ' : (ρ' : Ωq ≃ₐ[K₀ K τq] Ωq) =
      cj (galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) : Ω E ≃ₐ[K₀ K (xG E)] Ω E) :=
    AlgEquiv.ext fun x => by
      change (omegaEquiv hC) ((τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E)
        ((omegaEquiv hC).symm x)) = _
      rw [galConjMul_apply]
      rfl
  have hρμ : ∀ z : Mu n Ωq, (ρ' : Pi (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z :=
    mk_smul_mu_eq_self _ n ρ' fun y hy => by
      rw [hρ']
      exact galConj_fix_roots hC n _ (fun y hy => by rw [galoisToH_apply]; exact hτμ y hy) y hy
  have hcμ : ∀ z : Mu n Ωq, (c : Pi (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO (n - 1)) (thetaSysL_open h2 h12 hs O hO (n - 1)))) • z = z :=
    mk_smul_mu_eq_self _ n c fun y hy => galConj_fix_roots hC n _ hêμ y hy
  exact evalTriv_thetaClassPull_conj h2 h12 hs hO hgp hC hV hV' n P h1 _
    (thetaYddCompat_piYddPre h2 h12 hs hO hgp hC hV') ⟨_, hP⟩ _ _ _
    (galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E)) ê
    (tempToPi_galoisToTempered _ _ _ _ τ).symm (tempToPi_moved hV hV' ηF ê hê τ).symm ρ' c hρ'
    rfl hρμ hcμ hêr

/-- Elementary: `τβ/β` does not depend on the `n`-th root `β` of a fixed element if `τ` fixes the
`n`-th roots of unity. -/
lemma div_root_eq {F : Type*} [Field F] (f : F →+* F) (n : ℕ) (hfμ : ∀ y : F, y ^ n = 1 → f y = y)
    {β β₀ : F} (hβ0 : β ≠ 0) (hβ₀0 : β₀ ≠ 0) (h : β ^ n = β₀ ^ n) : f β / β = f β₀ / β₀ := by
  have hξ : (β / β₀) ^ n = 1 := by rw [div_pow, h, div_self (pow_ne_zero _ hβ₀0)]
  have hfξ := hfμ _ hξ
  rw [map_div₀] at hfξ
  have hfβ₀ : f β₀ ≠ 0 := (map_ne_zero f).2 hβ₀0
  field_simp at hfξ ⊢
  linear_combination hfξ

variable {i : Kˣ} (hi : i ^ 2 = -1)

set_option maxHeartbeats 4000000 in
-- as for `thetaClassFull_evalPoint`
include h2 hi in
/-- **The theta class at the evaluation points, moved to an arbitrary base point** (generic in the
data of `ThetaClassPull.lean`, chosen system; **proved**, no flagged hypothesis). For every label
`a`, level `j` and `u ∈ K^×` with `u^{2(j+1)} = s^a·i`, there is MR14's rational point `x` of the
level `L j` over `u` (`LiesOverEval`) such that: for every base point `V'` with `φ(V') ≤ x.A`,
every base point `V`, every isomorphism `η : F_V ≅ F_{V'}` of tempered fibre functors with a
lift `ê` of its étale transport as in `evalTriv_thetaClassPull_moved` (fixing `μ_{j+1}`, the level
`L j` and the chosen `(j+1)`-th root of `η_j`), every `τ ∈ D_{V'}` fixing `μ_{j+1}` whose
conjugate fixes `L 0`, `L j`, and every `P ∋ η⁻¹ τ η` with `ThetaYddCompat`, the theta class mod
`j + 1` at `V` takes at `η⁻¹ τ η` the value `τβ/β`, for every `(j+1)`-th root `β` of
`s^{−a²}·Θ̈(i)`. -/
theorem thetaClassPull_moved_evalPoint (a : ℤ) (j : ℕ) (u : Kˣ)
    (hu : u ^ (2 * (j + 1)) = evalPoint s i a) :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∃ (x : RatPoint (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
        (thetaSysL_open h2 h12 hs O hO j))),
      LiesOverEval h2 h12 hs hO hi a j u hu x ∧
      ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      valX hC (V := V') ≤ x.A →
      ∀ (V : ValuationSubring (Ω E)) (hV : V.comap (algebraMap K (Ω E)) = O)
        (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V
          hV ≅ tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
        (ê : (galoisData E ℓ M false).H)
        (hê : (ê : Pi (galoisData E ℓ M false)) =
          transportPi (galoisData E ℓ M false) O V hV V' hV' ηF)
        (hêμ : ∀ y : Ω E, y ^ (j + 1) = 1 → (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) y = y)
        (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO j,
          galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) x =
            x)
        (_ : galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
            (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E)
            ((kummerRoot (j + 1) (F (fieldData (transcendental_tau t.tateCurve)
            (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j))) Ωq
            (thetaSysEta h2 h12 hs O hO j : (F (fieldData (transcendental_tau t.tateCurve)
              (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j)))ˣ) : Ωqˣ) : Ωq) =
          kummerRoot (j + 1) (F (fieldData (transcendental_tau t.tateCurve)
            (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j))) Ωq
            (thetaSysEta h2 h12 hs O hO j : (F (fieldData (transcendental_tau t.tateCurve)
              (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j)))ˣ))
        (τ : decompositionGroup (galoisData E ℓ M false).R V')
        (hτμ : ∀ y : Ω E, y ^ (j + 1) = 1 →
          (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y)
        (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
          decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x)
        (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO j, ((conjIota hgp hC τ :
          decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x)
        (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
        (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P)
        (hP : (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) ∈ P)
        (β : Ω E), β ^ (j + 1) = algebraMap K (Ω E) ((s : K) ^ (-a ^ 2) * etaleTheta t i) →
        β ≠ 0 →
        ((Mu.val (ContH1.evalTriv ⟨_, hP⟩ (moved_smul_mu hV hV' (j + 1) ηF ê hê hêμ τ hτμ)
          (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) =
          (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) β / β := by
  obtain ⟨x, hx, -, H⟩ := thetaClassFull_evalPoint h2 h12 hs hO hi hgp hC a j u hu
  refine ⟨x, hx, fun V' hV' hle V hV ηF ê hê hêμ hêL hêr τ hτμ hτ0 hτj P h1 hP β hβ hβ0 => ?_⟩
  rw [evalTriv_thetaClassPull_moved h2 h12 hs hO hgp hC hV hV' (j + 1) ηF ê hê hêμ hêL hêr τ hτμ
    hτ0 hτj P h1 hP]
  obtain ⟨c, hc⟩ := ContH1.mk_surjective (thetaClassFull h2 h12 hs hO hgp hC hV' (j + 1))
  obtain ⟨β₀, ζ, hβ₀, hβ₀0, hζ, hζ0, Hc⟩ := H V' hV' hle (j + 1) (dvd_mul_left (j + 1) 2) c hc
  rw [← hc, ContH1.evalTriv_mk, Hc τ hτ0 hτj, hτμ ζ hζ, div_self hζ0, mul_one]
  exact (div_root_eq (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E).toRingEquiv.toRingHom (j + 1)
    hτμ hβ₀0 hβ0 (hβ₀.trans hβ.symm))

end Move

end Iut.Multiradial.MonoTheta
