/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.HodgeTheater.DStar
import Iut.Multiradial.Kappa.KappaSolGenuine
import Iut.Multiradial.Kappa.RatSurj

/-!
# The natural surjection `Gal(\bar{L}_C / F_mod(x)) ↠ π₁(C_{F_mod})` (MR30 WP-SGA)

IUT I, Example 5.1 (i) (`references/iut1.txt` l.7445–7458) uses "an isomorph
`π₁^{rat}(†D^⊛) (↠ π₁(†D^⊛))` of the absolute Galois group of the function field of `C_{F_mod}`
[i.e., equipped with its natural surjection to `π₁(†D^⊛)` [...]]". This file constructs such a
surjection for the genuine objects of the initial Θ-data `D`, and proves its properties:

* source: `GalMod D = Gal(\bar{L}_C / F_mod(x))`, `\bar{L}_C = AlgebraicClosure (F̄(x))`
  (WP-KAPPA2);
* target: `HodgeTheater.piCmod D`, iut's genuine `π₁(C_{F_mod})`. Via `genuinePi1HemiEquiv` it is
  curves-jacobian's `GaloisPi1.pi1 H S = H ⧸ ⟨⟨S⟩⟩` for `hemiData (curveMod D.E)`. Here
  `Ω = K(Ē_mod)^alg`, `H = Gal(Ω / F_mod(x))` (all of it), and `S` is the set of inertia elements.

**Construction** (`prRat D`): take `ι = constEmb D : F̄ → Ω`, the inverse of the identification
`constFmodEquiv D : constFmod ≅ F̄` that `piCmodPr` already uses. Then
`prRat D = genuinePi1HemiEquiv⁻¹ ∘ toPi1 ∘ galLCEquiv ι`, where `galLCEquiv ι` is conjugation by
the field isomorphism `omEquiv ι : \bar{L}_C ≃ Ω`. That isomorphism extends `F̄(x) → Ω`,
`c ↦ ι c`, `x ↦ x`, and is **a choice** (`IsAlgClosure.equiv`, `Kappa/RatSurj.lean`).
`prRat D` depends on `D` only through `F_mod`, `F̄`, `curveMod D.E` (i.e. `j(E_F)`) and these two
choices (`constFmodEquiv`, `omEquiv`).

**Proved:** `continuous_prRat`, `prRat_surjective`, `piCmodPr_prRat` (`piCmodPr ∘ prRat = coef`,
the restriction to the constants). Continuity and surjectivity are formal: `galLCEquiv` is an
isomorphism of topological groups and the quotient map is continuous and surjective. The content is
the existence of `omEquiv` and its compatibility with `F_mod(x)` and `F̄`. Together these prove the
former named debt `AbsTopIIIThm19Rat` (`Kappa/Thm311iiid.lean`). That `prRat D` is independent of
the choice of `omEquiv` is **not** claimed.
-/

noncomputable section

namespace Iut.Multiradial.Kappa.Genuine

open KSol AffOrbicurve CurvesJacobian CurvesJacobian.Cusp Iut.Reconstruction.HemiGenuine
  AlgebraicGeometry Pi1.Orbifold Belyi

attribute [local instance] KSol.ratAlg
-- the decidability instances of `Iut.Anabelian.Genuine` (classical)
attribute [local instance low] Classical.propDecidable

variable (D : InitialThetaData.{0})

/-- **`ι : F̄ → Ω = K(Ē_mod)^alg`**: the inverse of `constFmodEquiv D : constFmod ≅ F̄` (the
identification used by `piCmodPr`), followed by the inclusion `constFmod ⊆ Ω`. -/
def constEmb : D.Fbar →ₐ[Fmod D] FFClosure (curveE (curveMod D.E)) :=
  (HodgeTheater.constFmod D).val.comp (HodgeTheater.constFmodEquiv D).symm.toAlgHom

/-- **`Gal(\bar{L}_C / F_mod(x)) ≃ₜ* Gal(Ω / F_mod(x))`**: `galLCEquiv` at `ι = constEmb D`,
`t = x` (conjugation by a chosen extension `\bar{L}_C ≃ Ω` of `F̄(x) → Ω`). -/
def galModEquiv : GalMod D ≃ₜ*
    (FFClosure (curveE (curveMod D.E)) ≃ₐ[K₀ (Fmod D) (coordT (xN (curveMod D.E)))]
      FFClosure (curveE (curveMod D.E))) :=
  galLCEquiv (constEmb D) (hemiData (curveMod D.E)).transcendental

/-- **The natural surjection `π₁^{rat}(C_{F_mod}) = Gal(\bar{L}_C / F_mod(x)) ↠ π₁(C_{F_mod})`**:
`galModEquiv D`, then the quotient map `H ↠ H ⧸ ⟨⟨S⟩⟩` (`H = ⊤`), read in `piCmod D` through
`genuinePi1HemiEquiv⁻¹`. A definition. -/
def prRat : GalMod D →* HodgeTheater.piCmod D :=
  (genuinePi1HemiEquiv (curveMod D.E)).symm.toMonoidHom.comp
    (toPi1 (galModEquiv D) (hemiData (curveMod D.E)).S (hemiData (curveMod D.E)).isClosed_H
      fun _ => Subgroup.mem_top _)

/-- `prRat D` is continuous. Proved (formal). -/
theorem continuous_prRat : Continuous (prRat D) :=
  (genuinePi1HemiEquiv (curveMod D.E)).symm.continuous.comp (continuous_toPi1 _ _ _ _)

/-- `prRat D` is surjective. Proved (formal). -/
theorem prRat_surjective : Function.Surjective (prRat D) :=
  (genuinePi1HemiEquiv (curveMod D.E)).symm.surjective.comp (toPi1_surjective _ _ _ _)

omit D in
private lemma comp_symm_apply {X Y B Z : Type*} [Group X] [Group Y] [Group B] [Group Z]
    [TopologicalSpace X] [TopologicalSpace Y] (g : B →* Z) (f : Y →* B) (e : X ≃ₜ* Y) (y : Y) :
    (g.comp (f.comp e.toMonoidHom)) (e.symm y) = g (f y) :=
  congrArg (fun z => g (f z)) (e.apply_symm_apply y)

lemma prRat_apply (σ : GalMod D) :
    prRat D σ = (genuinePi1HemiEquiv (curveMod D.E)).symm
      (toPi1 (galModEquiv D) (hemiData (curveMod D.E)).S (hemiData (curveMod D.E)).isClosed_H
        (fun _ => Subgroup.mem_top _) σ) := rfl

/-- `piCmodPr` on `genuinePi1HemiEquiv⁻¹ x` (unfolding `piCmodPr`). -/
lemma piCmodPr_symm (x : GaloisPi1.pi1 (hemiData (curveMod D.E)).H (hemiData (curveMod D.E)).S
    (hemiData (curveMod D.E)).isClosed_H) :
    HodgeTheater.piCmodPr D ((genuinePi1HemiEquiv (curveMod D.E)).symm x) =
      HodgeTheater.galConstEquiv D (piConstC (hemiData (curveMod D.E)) x) := by
  unfold HodgeTheater.piCmodPr
  exact comp_symm_apply (HodgeTheater.galConstEquiv D).toMonoidHom
    (piConstC (hemiData (curveMod D.E))) (genuinePi1HemiEquiv (curveMod D.E)) x

lemma galConstEquiv_apply (g : HodgeTheater.constFmod D ≃ₐ[Fmod D] HodgeTheater.constFmod D)
    (c : D.Fbar) :
    HodgeTheater.galConstEquiv D g c =
      HodgeTheater.constFmodEquiv D (g ((HodgeTheater.constFmodEquiv D).symm c)) := rfl

/-- **`piCmodPr ∘ prRat = coef`**: `prRat D` lies over the restriction to the constants
`Gal(\bar{L}_C / F_mod(x)) → Gal(F̄ / F_mod)`. Proved (from `galLCEquiv_apply_ι`). -/
theorem piCmodPr_prRat (σ : GalMod D) : HodgeTheater.piCmodPr D (prRat D σ) = coef σ := by
  rw [prRat_apply, piCmodPr_symm, toPi1_apply, piConst_mk]
  ext c
  rw [galConstEquiv_apply]
  have h : galResConst (coordT (xN (curveMod D.E))) (galModEquiv D σ)
      ((HodgeTheater.constFmodEquiv D).symm c) = (HodgeTheater.constFmodEquiv D).symm (coef σ c) :=
    Subtype.ext (galLCEquiv_apply_ι (constEmb D) (hemiData (curveMod D.E)).transcendental σ c)
  rw [h, AlgEquiv.apply_symm_apply]

end Iut.Multiradial.Kappa.Genuine
