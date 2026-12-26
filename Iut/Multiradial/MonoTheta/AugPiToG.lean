/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.Genuine
import Iut.Multiradial.PrimeStrip.GenuineRep

/-!
# The augmentation of the Galois presentation of `Π_v` is `Π_v → G_v` (MR30 Phase I, WP-iii3)

At `v ∈ V^bad`, two homomorphisms `Π_v → G_{K_v}` are in use:

* `PrimeStrip.piToG D v` (`(piData D v).2.1`), the structure map `Π_v → G_v` of the local data
  (IUT I, Def. 3.1 (e)): `π₁^temp(X̲_v) → π₁(X̲_v) → Gal(k̄/K_v) ≃ Gal(\bar{ℚ}_p/L_v)` (restriction
  to the constants `k̄`, then conjugation `galK` by the chosen `k̄ ≃ \bar{ℚ}_p`);
* `MonoTheta.augV hv` (WP-B0a), the augmentation of the Galois presentation `pivEquivTemp` of
  `Π_v`, over which the genuine environments `envD`, `envDTheta` and the theta monoids are built:
  `Π_v ≃ Π^tp(DG) → Π_U(DG) → Gal(k̄/K_v)` (tfg's `tempToPi`, ckt's `piToGk`).

WP-iii2 (PR #90) used `gkvEquiv D v = galK (X̲_v) p_v : G_{K_v} ≃ₜ* G_v` to define the natural
isomorphism `natEnv` of IUT III, Prop. 2.1 (vi), and left open that `gkvEquiv ∘ augV = piToG`,
i.e. that `natEnv` is induced by the identity of `Π_v`. This file proves it.

## Results

* `Orbicurve.piConstX_tempToEtale` (**proved**, any orbicurve `X` over a field of characteristic
  `0` and `X.pm = pm`): `piConstX ∘ tempToEtale = piToGk(DG) ∘ tempToPi ∘ temperedPi1EquivGalois`.
  Content: the étale comparison maps of the presentation (`etaleEquiv`, `pi1EquivC`) on
  representatives (`pi1Equiv_symm_mk`, `pi1EquivC_mk`), and the fact that both sides restrict an
  automorphism of `Ω` to the constants `k̄` (`galResConst_apply`, `algebraMap_hToGk_apply`). The
  cast `X.pm = pm` is removed by `subst`, the cast `temperedPresentation_of_charZero` by the
  component-wise lemma `sigma_temperedToEtale` (`tempToEtale_eq`); the identification
  `etaleEquiv ∘ temperedToEtale = pi1Equiv⁻¹ ∘ tempToPi` holds by definition
  (`etaleEquiv_temperedToEtale`).
* `piToG_eq_of_bad` (**proved**, unfolding of `piData` at `v ∈ V^bad`, plus the cast
  `piData_fst_of_bad`).
* **`galK_augV`** (**proved**): `galK (X̲_v) p_v ∘ augV hv = piToG D v` on `Π_v`.

No hypothesis is used (in particular not WP-B0c's flagged compatibility `ι(Π^tp_Ÿ̲) ⊆ Π^tp_Ÿ`).

**Lean note.** Proving these by `rw`/`exact` directly at the concrete `Π_v` (letting Lean
reduce the `Sigma` projections of the presentation, or find `piToG D v g` by `rw`, which
unifies it against `galK (augV g)`) used more than 11 GB of memory. The proofs therefore go
through small definitional lemmas stated for abstract groups (`trans_toMonoidHom_apply`,
`comp_trans_apply`, `piTempToGX_apply`, `augT_apply`) chained by `Eq.trans`; the file now
elaborates in under 1 GB.
-/

noncomputable section

open TemperedFundamentalGroups Pi1.Orbifold KummerTheory KummerTheory.Curve

namespace Iut.Multiradial.PrimeStrip

open Iut.Anabelian Iut.Anabelian.Genuine

/-! ### Removing the casts of the presentations -/

/-- **A cast of a bundled presentation, evaluated**: if two presentations `S = S'` (a group with a
homomorphism) are equal, `S.2.1 g` is `S'.2.1` of the transported element. -/
lemma sigma_apply_equivOfEq {T : Type*} [Group T] [TopologicalSpace T]
    {S S' : Σ G : TopGrp, {f : G.carrier →* T // Continuous f}} (e : S = S') (g : S.1.carrier) :
    S.2.1 g = S'.2.1 (TopGrp.equivOfEq (congrArg Sigma.fst e) g) := by
  subst e
  rfl

/-- The same for presentations by affine orbifolds (`Orbicurve.temperedPresentation`), with the
target presentation given by its components `⟨Y, f, hf⟩`: the étale comparison map commutes with
the transport of `canonicalTemperedPi1` along `S.1 = Y`. (Stating it with the components, not
with a second bundled presentation, keeps the instantiated goal free of `Sigma` projections,
whose reduction at the concrete presentation exhausted memory.) -/
lemma sigma_temperedToEtale {k : Type*} [Field k] {T : Type*} [Group T] [TopologicalSpace T]
    {S : Σ Y : AffineOrbifold k, {f : Y.etalePi1 →* T // Continuous f}}
    {Y : AffineOrbifold k} {f : Y.etalePi1 →* T} {hf : Continuous f} (e : S = ⟨Y, f, hf⟩)
    (y : S.1.canonicalTemperedPi1) :
    S.2.1 (S.1.temperedToEtale _ y) =
      f (Y.temperedToEtale _ (canonicalTemperedPi1EquivOfEq (congrArg Sigma.fst e) y)) := by
  subst e
  rfl

/-- `(e₁.trans e₂).toMulEquiv.toMonoidHom a = e₂ (e₁ a)` for continuous multiplicative
equivalences of abstract topological groups (by definition). -/
lemma trans_toMonoidHom_apply {A B C : Type*} [Group A] [Group B] [Group C] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace C] (e₁ : A ≃ₜ* B) (e₂ : B ≃ₜ* C) (a : A) :
    (e₁.trans e₂).toMulEquiv.toMonoidHom a = e₂ (e₁ a) :=
  rfl

/-- `e.toMulEquiv.toMonoidHom a = e a` (by definition). -/
lemma toMonoidHom_apply {A B : Type*} [Group A] [Group B] [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ* B) (a : A) : e.toMulEquiv.toMonoidHom a = e a :=
  rfl

/-! ### `piConstX ∘ tempToEtale` is the augmentation of the Galois presentation -/

section Generic

variable {k : Type} [Field k] [CharZero k]

/-- `piConstX` on representatives is the restriction to the constants. -/
lemma piConstX_mk (X : Orbicurve k) (σ : Hgp X.E X.level X.M X.pm) :
    piConstX X (QuotientGroup.mk σ : X.genuinePi1) = resConst X σ :=
  rfl

/-- **On the Galois group of the presentation, `piConstX ∘ pi1EquivC ∘ pi1Equiv⁻¹` is `piToGk`**:
both restrict an automorphism of `Ω` to the constants `k̄`. -/
theorem piConstX_pi1Equiv_symm (X : Orbicurve k)
    (u : Pi (galoisData X.E X.level X.M X.pm)) :
    piConstX X (pi1EquivC X.E X.level X.M X.pm ((pi1Equiv X.E X.level X.M X.pm).symm u)) =
      piToGk (galoisData X.E X.level X.M X.pm) u := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective u
  rw [GenuineRep.pi1Equiv_symm_mk X.E X.level X.M X.pm h, GenuineRep.pi1EquivC_mk]
  apply AlgEquiv.ext
  intro z
  apply Subtype.ext
  change ((CurvesJacobian.Cusp.galResConst (xG X.E) (galEquiv X.E ((galEquiv X.E).symm h.1)) z :
      kbar X) : Ω X.E) = algebraMap (KummerTheory.Curve.kbar k (Ω X.E)) (Ω X.E)
        (hToGk (galoisData X.E X.level X.M X.pm) h z)
  rw [CurvesJacobian.Cusp.galResConst_apply, algebraMap_hToGk_apply,
    ContinuousMulEquiv.apply_symm_apply]

/-- The étale comparison of the Galois presentation is `pi1Equiv⁻¹ ∘ tempToPi` (both are
`equivPi1 ∘ temperedToEtale`; by definition). -/
lemma etaleEquiv_temperedToEtale (X : Orbicurve k)
    (y : (Genuine.orbifold X.E X.level X.M X.pm).canonicalTemperedPi1) :
    Genuine.etaleEquiv X.E X.level X.M X.pm
        ((Genuine.orbifold X.E X.level X.M X.pm).temperedToEtale _ y) =
      (pi1Equiv X.E X.level X.M X.pm).symm
        (Kummer.tempToPi (galoisData X.E X.level X.M X.pm) (canonicalValuationSubring k)
          (tempV X.E X.level X.M X.pm) (tempV_comap X.E X.level X.M X.pm) y) :=
  rfl

/-- `tempToEtale` in characteristic `0`: transport to the Galois presentation, its étale
comparison map, then `etaleEquiv` and `pi1EquivC` (unfolding of `temperedPresentation`). -/
lemma tempToEtale_eq (X : Orbicurve k) (y : X.temperedPi1) :
    X.tempToEtale y = pi1EquivC X.E X.level X.M X.pm (Genuine.etaleEquiv X.E X.level X.M X.pm
        ((Genuine.orbifold X.E X.level X.M X.pm).temperedToEtale _
          (canonicalTemperedPi1EquivOfEq
            (congrArg Sigma.fst X.temperedPresentation_of_charZero) y))) := by
  unfold Orbicurve.tempToEtale
  rw [MonoidHom.comp_apply, sigma_temperedToEtale X.temperedPresentation_of_charZero y]
  exact trans_toMonoidHom_apply _ _ _

/-- **`piConstX ∘ tempToEtale = piToGk ∘ tempToPi ∘ temperedPi1EquivGalois`** for an orbicurve `X`
over a field of characteristic `0`, `X.pm = pm` (tempered group over the canonical valuation of
`k` and the valuation subring `tempV` of `Ω`, as in `PrimeStrip.TempPiv`). -/
theorem Orbicurve.piConstX_tempToEtale (X : Orbicurve k) {pm : Bool} (hpm : X.pm = pm)
    (y : X.temperedPi1) :
    piConstX X (X.tempToEtale y) =
      piToGk (galoisData X.E X.level X.M pm)
        (Kummer.tempToPi (galoisData X.E X.level X.M pm) (canonicalValuationSubring k)
          (tempV X.E X.level X.M pm) (tempV_comap X.E X.level X.M pm)
          (X.temperedPi1EquivGalois hpm y)) := by
  subst hpm
  have h1 : X.temperedPi1EquivGalois rfl y = canonicalTemperedPi1EquivOfEq
      (congrArg Sigma.fst X.temperedPresentation_of_charZero) y := rfl
  rw [h1, tempToEtale_eq, etaleEquiv_temperedToEtale]
  exact piConstX_pi1Equiv_symm X _

/-- `piTempToGX` on an element (unfolding of the definitions `piTempToGX`, `piToGX`). -/
lemma piTempToGX_apply (X : Orbicurve k) (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
    [Algebra.IsAlgebraic ℚ_[p] k] (y : X.temperedPi1) :
    piTempToGX X p y = galK X p (piConstX X (X.tempToEtale y)) :=
  rfl

/-- `f ∘ (e₁ ≫ e₂)` on an element, for abstract topological groups (by definition). -/
lemma comp_trans_apply {A B C T : Type*} [Group A] [Group B] [Group C] [Group T]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] (f : C →* T) (e₁ : A ≃ₜ* B)
    (e₂ : B ≃ₜ* C) (a : A) : (f.comp (e₁.trans e₂).toMulEquiv.toMonoidHom) a = f (e₂ (e₁ a)) :=
  rfl

/-- `augT = piToGk ∘ tempToPi` on an element (by definition). -/
lemma augT_apply {Ω : Type} [Field Ω] [Algebra k Ω] {t : Ω} (DG : GaloisData k t)
    [IsGalois (AffOrbicurve.K₀ k t) Ω] [IsAlgClosed Ω] (O : ValuationSubring k)
    (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O) (y : Kummer.TempPi DG O V hV) :
    Iut.EtaleTheta.Env.augT DG O V hV y = piToGk DG (Kummer.tempToPi DG O V hV y) :=
  rfl

end Generic

/-! ### At `v ∈ V^bad` -/

section Bad

variable {D : InitialThetaData.{0}} {v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E)}
  (hv : v ∈ D.VBad)

include hv in
/-- **`piData` at `v ∈ V^bad`** (unfolding of the definition). -/
lemma piData_eq_of_bad :
    piData D v =
      letI := padicAlg D v
      haveI := isAlgebraic_padicAlg D v
      ⟨⟨(Xv D v).temperedPi1⟩, piTempToGX (Xv D v) (pv D v),
        continuous_piTempToGX (Xv D v) (pv D v)⟩ := by
  unfold piData
  simp only [if_pos hv]

/-- **`piToG` at `v ∈ V^bad`** on the transported element. -/
lemma piToG_eq_of_bad (g : (Piv D v).carrier) :
    piToG D v g =
      letI := padicAlg D v
      haveI := isAlgebraic_padicAlg D v
      piTempToGX (Xv D v) (pv D v) (TopGrp.equivOfEq (piData_fst_of_bad D v hv) g) :=
  sigma_apply_equivOfEq (piData_eq_of_bad hv) g

/-- **`galK ∘ augV = piToG`** at `v ∈ V^bad`: the augmentation of the Galois presentation of
`Π_v` (over which `envD`, `envDTheta` and the theta monoids are built), followed by the
conjugation `galK : G_{K_v} ≃ₜ* G_v`, is the structure map `piToG : Π_v → G_v` of the local data.
**Proved** (`Orbicurve.piConstX_tempToEtale`, `piToG_eq_of_bad`); no hypothesis. -/
theorem galK_augV (g : (Piv D v).carrier) :
    (letI := padicAlg D v
     haveI := isAlgebraic_padicAlg D v
     galK (Xv D v) (pv D v)) (MonoTheta.augV hv g) = piToG D v g := by
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  refine Eq.trans ?_ (piToG_eq_of_bad hv g).symm
  refine Eq.trans ?_ (piTempToGX_apply (Xv D v) (pv D v) _).symm
  refine congrArg (galK (Xv D v) (pv D v)) ?_
  refine Eq.trans ?_ (Orbicurve.piConstX_tempToEtale (Xv D v) (Xv_pm D v) _).symm
  refine Eq.trans ?_ (augT_apply _ _ _ _ _)
  exact comp_trans_apply _ _ _ g

end Bad

end Iut.Multiradial.PrimeStrip
