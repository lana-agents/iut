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

namespace Iut.EtaleTheta.Env

variable {P M N : Type*} [Group P] [TopologicalSpace P] [CommGroup M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MulDistribMulAction P M] [CommGroup N] [TopologicalSpace N]
  [IsTopologicalGroup N] [MulDistribMulAction P N]

/-- **Representatives of a class and of its image under a coefficient map are cohomologous**:
for `f : M → N` (equivariant), `f ∘ repCocycle x` and `repCocycle (f_* x)` differ by a
coboundary (`Cohomologous`, for any `MulAut`-valued description `φ` of the action). -/
theorem cohomologous_repCocycle_map (f : M →* N) (hf : Continuous f)
    (hcomp : ∀ (g : P) m, f (MonoidHom.id P g • m) = g • f m) (φ : P →* MulAut N)
    (hφ : ∀ g m, φ g m = g • m) (x : ContH1 P M) :
    Cohomologous φ (fun g => f (repCocycle x g))
      (repCocycle (ContH1.map (MonoidHom.id P) continuous_id f hf hcomp x)) := by
  have e : ContH1.mk (ContH1.cocyclesMap (MonoidHom.id P) continuous_id f hf hcomp
      (Quotient.out x)) =
      ContH1.mk (Quotient.out (ContH1.map (MonoidHom.id P) continuous_id f hf hcomp x)) := by
    rw [mk_repCocycle, ← ContH1.map_mk, mk_repCocycle]
  obtain ⟨z, hz⟩ := (ContH1.mk_eq_mk_iff _ _).1 e
  refine ⟨z, fun g => ?_⟩
  have h1 := hz g
  simp only [ContH1.cocyclesMap_apply, MonoidHom.id_apply] at h1
  change repCocycle (ContH1.map (MonoidHom.id P) continuous_id f hf hcomp x) g =
    z * f (repCocycle x g) * (φ g z)⁻¹
  rw [div_eq_div_iff_mul_eq_mul] at h1
  rw [hφ]
  change ((Quotient.out (ContH1.map (MonoidHom.id P) continuous_id f hf hcomp x) :
      ContH1.cocycles P N) : P → N) g =
    z * f (((Quotient.out x : ContH1.cocycles P M) : P → M) g) * (g • z)⁻¹
  rw [eq_mul_inv_iff_mul_eq, mul_comm _ (g • z), h1, mul_comm]

/-- **Cohomologous cocycles stay cohomologous after transport** along `e : P ≃ₜ* PX`
(`pullEtaT`). -/
theorem cohomologous_pullEtaT {PX G μ : Type u} [Group PX] [Group G] [CommGroup μ]
    [TopologicalSpace PX] (aug : PX →* G) (ψ : G →* MulAut μ) {PYdd : Subgroup PX}
    {P : Type u} [Group P] [TopologicalSpace P] (e : P ≃ₜ* PX) {δ δ' : PYdd → μ}
    (h : Cohomologous (actDD aug ψ PYdd) δ δ') :
    Cohomologous (actDD (pullAug aug e) ψ (pullSub e PYdd)) (pullEtaT e δ) (pullEtaT e δ') :=
  let ⟨ζ, hζ⟩ := h
  ⟨ζ, fun g => hζ ⟨e g, g.2⟩⟩

end Iut.EtaleTheta.Env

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

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- The transitions `μ_n ↠ μ_m` commute with the action of a subgroup `P` of `Π^tp_X̲`. -/
lemma transP_comp (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) {m n : ℕ} (h : m ∣ n)
    [NeZero m] [NeZero n] (γ : P) (ζ : Mu n (Ω E)) :
    Mu.transition h (MonoidHom.id P γ • ζ) = γ • Mu.transition h ζ := by
  change Mu.transition h (tempToPi (galoisData E ℓ M false) O V hV
      (γ : TempPi (galoisData E ℓ M false) O V hV) • ζ) =
    tempToPi (galoisData E ℓ M false) O V hV (γ : TempPi (galoisData E ℓ M false) O V hV) •
      Mu.transition h ζ
  induction tempToPi (galoisData E ℓ M false) O V hV
      (γ : TempPi (galoisData E ℓ M false) O V hV) using QuotientGroup.induction_on with
  | H g => exact Mu.transition_smul (K := K₀ K (xG E)) h (g : Ω E ≃ₐ[K₀ K (xG E)] Ω E) ζ

/-- **The transition `H¹(P, μ_n) → H¹(P, μ_m)`** (`m ∣ n`, `ζ ↦ ζ^{n/m}`) on a subgroup `P` of
`Π^tp_X̲`. -/
abbrev transP (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) {m n : ℕ} (h : m ∣ n)
    [NeZero m] [NeZero n] : ContH1 P (Mu n (Ω E)) →* ContH1 P (Mu m (Ω E)) :=
  ContH1.map (MonoidHom.id _) continuous_id (Mu.transition h) continuous_of_discreteTopology
    (transP_comp hV P h)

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

/-- **The representatives of `x` and `transP x` are cohomologous** (after the transition), for the
action of `P` on `μ_m` through the augmentation. -/
theorem cohomologous_transP (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) {m n : ℕ}
    (h : m ∣ n) [NeZero m] [NeZero n] (x : ContH1 P (Mu n (Ω E))) :
    Cohomologous (Env.actDD (Env.augT (galoisData E ℓ M false) O V hV) (Env.psiMu m) P)
      (fun g => Mu.transition h (Env.repCocycle x g)) (Env.repCocycle (transP hV P h x)) :=
  Env.cohomologous_repCocycle_map (Mu.transition h) continuous_of_discreteTopology
    (transP_comp hV P h) _
    (fun g ζ => Env.act_augT_psiMu (galoisData E ℓ M false) O V hV m (g : TempPi _ O V hV) ζ) x

end Pull

end Iut.EtaleTheta.CoordChange


/-! ### The theta classes and theta monoids of the genuine `Π_v` form projective systems -/

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

set_option maxHeartbeats 1000000 in
-- as for `thetaClassV`
/-- **The transition `H¹(Π^tp_Ÿ̲, μ_n) → H¹(Π^tp_Ÿ̲, μ_m)`** (`m ∣ n`, `ζ ↦ ζ^{n/m}`) on the
genuine `Π_v` (Galois presentation). -/
abbrev transV {m n : ℕ} (hmn : m ∣ n) [NeZero m] [NeZero n] :
    ContH1 (piYddTemp hv) (Mu n (OmV D v)) →* ContH1 (piYddTemp hv) (Mu m (OmV D v)) :=
  CoordChange.transP (Vv_comap D v) (piYddTemp hv) hmn

set_option maxHeartbeats 1000000 in
-- as for `thetaClassV`: unifying the generic objects with those of `K_v` is slow
/-- **`∞θ_env`: the genuine theta classes are compatible in the level** (IUT II, Prop. 3.1 (i),
"the system of `N`-th roots"; [EtTh] Prop. 1.4 for the class of `E_{q_v}`): for `m ∣ n` the
transition `μ_n ↠ μ_m` maps `thetaClassV hv h n` to `thetaClassV hv h m`. So
`(thetaClassV hv h N)_N` is an element of `lim_N H¹(Π^tp_Ÿ̲, μ_N)`.
**Proved** (`CoordChange.transP_thetaClassPull`), from MR14's compatibility theorem for the chosen
theta system (`thetaClassCompatible_tate`) and the naturality of the pull-back along `ι`.
Conditional on the flagged `ThetaYddCompatV hv` (no published source, possibly false as
formalised), which `thetaClassV` needs to exist at all. -/
theorem transV_thetaClassV (h : ThetaYddCompatV hv) {m n : ℕ} (hmn : m ∣ n) [NeZero m]
    [NeZero n] : transV hv hmn (thetaClassV hv n h) = thetaClassV hv m h :=
  CoordChange.transP_thetaClassPull (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) (piYddTemp hv) h hmn

end Iut.Multiradial.MonoTheta
