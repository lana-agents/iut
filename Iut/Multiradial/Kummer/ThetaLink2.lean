/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.ThetaLink
import Iut.Multiradial.MonoTheta.ThetaClassV

/-!
# Theta monoids of the genuine environment and IUT III, Thm. 3.11 (iii)(b)–(d) (MR30 Phase I, WP-iii2)

Work in progress.
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace ContH1

variable {G H M N M' N' : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M] [MulDistribMulAction G M]
  [CommGroup N] [TopologicalSpace N] [IsTopologicalGroup N] [MulDistribMulAction H N]
  [CommGroup M'] [TopologicalSpace M'] [IsTopologicalGroup M'] [MulDistribMulAction G M']
  [CommGroup N'] [TopologicalSpace N'] [IsTopologicalGroup N'] [MulDistribMulAction H N']

/-- **Naturality of `ContH1.map` in the coefficients**: if `g' ∘ f = f' ∘ g`, then pulling back
along `φ` commutes with the coefficient maps. -/
theorem map_map_comm (φ : H →* G) (hφ : Continuous φ) (f : M →* N) (hf : Continuous f)
    (hcomp : ∀ h m, f (φ h • m) = h • f m) (g : M →* M') (hg : Continuous g)
    (hgc : ∀ (x : G) m, g (MonoidHom.id G x • m) = x • g m) (f' : M' →* N') (hf' : Continuous f')
    (hcomp' : ∀ h m, f' (φ h • m) = h • f' m) (g' : N →* N') (hg' : Continuous g')
    (hgc' : ∀ (x : H) m, g' (MonoidHom.id H x • m) = x • g' m)
    (hcomm : ∀ m, g' (f m) = f' (g m)) (y : ContH1 G M) :
    map (MonoidHom.id H) continuous_id g' hg' hgc' (map φ hφ f hf hcomp y) =
      map φ hφ f' hf' hcomp' (map (MonoidHom.id G) continuous_id g hg hgc y) := by
  induction y using ContH1.induction_on with
  | h c => exact congrArg mk (Subtype.ext (funext fun _ => hcomm _))

end ContH1

namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp

/-! ### The chosen theta system is compatible in the level -/

section System

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) (O : ValuationSubring K) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)

local notation "Ωq" => FFClosure (curveE t.tateCurve)

/-- **The chosen theta system is a compatible system** (`ThetaClassCompatible`): MR14's theorem
`thetaClassCompatible_tate` for the system chosen in `exists_thetaSys` (its second conjunct). A
projection of the existential the system is chosen from; the content is MR14's theorem. -/
theorem thetaSys_compatible :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O),
      ThetaClassCompatible (ht := transcendental_tau t.tateCurve)
        (LX := (hemiData t.tateCurve).L) (hLX := hemiL_open t) V hV (tateDataX O hO hs h12)
        (thetaSysEta h2 h12 hs O hO) :=
  (exists_thetaSys h2 h12 hs O hO).choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.1

end System

/-! ### The transition maps on `H¹(P, μ_n)` and the pulled-back class -/

section Pull

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **The transition `H¹(P, μ_n) → H¹(P, μ_m)`** (`m ∣ n`, `ζ ↦ ζ^{n/m}`) on a subgroup `P` of
`Π^tp_X̲`. -/
def transP (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) {m n : ℕ} (h : m ∣ n)
    [NeZero m] [NeZero n] : ContH1 P (Mu n (Ω E)) →* ContH1 P (Mu m (Ω E)) :=
  ContH1.map (MonoidHom.id _) continuous_id (Mu.transition h) continuous_of_discreteTopology
    (fun γ ζ => by
      change Mu.transition h (tempToPi (galoisData E ℓ M false) O V hV
          (γ : TempPi (galoisData E ℓ M false) O V hV) • ζ) =
        tempToPi (galoisData E ℓ M false) O V hV (γ : TempPi (galoisData E ℓ M false) O V hV) •
          Mu.transition h ζ
      induction tempToPi (galoisData E ℓ M false) O V hV
          (γ : TempPi (galoisData E ℓ M false) O V hV) using QuotientGroup.induction_on with
      | H g => exact Mu.transition_smul (K := K₀ K (xG E)) h (g : Ω E ≃ₐ[K₀ K (xG E)] Ω E) ζ)

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- `μ_n(K(Ē_q)^alg) ≅ μ_n(Ω(E))` commutes with the transitions. -/
lemma muMap_transition {m n : ℕ} (h : m ∣ n) (ζ : Mu n (FFClosure (curveE t.tateCurve))) :
    muMap hC m (Mu.transition h ζ) = Mu.transition h (muMap hC n ζ) :=
  Mu.ext (Units.ext (by
    change (omegaEquiv hC).symm (((Mu.val ζ ^ (n / m) : (FFClosure (curveE t.tateCurve))ˣ)) :
        FFClosure (curveE t.tateCurve)) =
      ((omegaEquiv hC).symm ((Mu.val ζ : (FFClosure (curveE t.tateCurve))ˣ) :
        FFClosure (curveE t.tateCurve))) ^ (n / m)
    rw [Units.val_pow_eq_pow_val, map_pow]))

/-- **The pulled-back theta classes are compatible in the level**: for `m ∣ n`, the transition
`μ_n ↠ μ_m` maps `thetaClassPull … n` to `thetaClassPull … m`. From MR14's compatibility of the
chosen system (`thetaSys_compatible`, i.e. `transTemp_thetaClassTemp`) and the naturality of the
pull-back along `ι` and `μ_N(K(Ē_q)^alg) ≅ μ_N(Ω(E))` (`muMap_transition`,
`ContH1.map_map_comm`). -/
theorem transP_thetaClassPull (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) {m n : ℕ} (h : m ∣ n) [NeZero m] [NeZero n] :
    transP hV P h (thetaClassPull h2 h12 hs hO hgp hC hV P h1 n) =
      thetaClassPull h2 h12 hs hO hgp hC hV P h1 m := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  have hc := ((thetaSys_compatible h2 h12 hs O hO _ _)
    (thetaSysC1 h2 h12 hs O hO (valX hC (V := V))
      (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV))).2 m n h
  exact (ContH1.map_map_comm _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun ζ => (muMap_transition hC h ζ).symm) _).trans
    (congrArg (ContH1.map _ _ _ _ _) hc)

end Pull

end Iut.EtaleTheta.CoordChange
