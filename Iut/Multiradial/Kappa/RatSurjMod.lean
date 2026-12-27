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

test
-/

noncomputable section


namespace Iut.Multiradial.Kappa.Genuine

open KSol AffOrbicurve CurvesJacobian CurvesJacobian.Cusp Iut.Reconstruction.HemiGenuine AlgebraicGeometry
  Pi1.Orbifold Belyi

attribute [local instance] KSol.ratAlg
-- the decidability instances of `Iut.Anabelian.Genuine` (classical)
attribute [local instance low] Classical.propDecidable

variable (D : InitialThetaData.{0})

/-- `ι : F̄ → Ω = K(Ē_mod)^alg`. -/
def constEmb : D.Fbar →ₐ[Fmod D] FFClosure (curveE (curveMod D.E)) :=
  (HodgeTheater.constFmod D).val.comp (HodgeTheater.constFmodEquiv D).symm.toAlgHom

/-- the Galois iso. -/
def galModEquiv : GalMod D ≃ₜ*
    (FFClosure (curveE (curveMod D.E)) ≃ₐ[K₀ (Fmod D) (coordT (xN (curveMod D.E)))]
      FFClosure (curveE (curveMod D.E))) :=
  galLCEquiv (constEmb D) (hemiData (curveMod D.E)).transcendental

/-- pr -/
def prRat : GalMod D →* HodgeTheater.piCmod D :=
  (genuinePi1HemiEquiv (curveMod D.E)).symm.toMonoidHom.comp
    (toPi1 (galModEquiv D) (hemiData (curveMod D.E)).S (hemiData (curveMod D.E)).isClosed_H
      fun _ => Subgroup.mem_top _)

theorem continuous_prRat : Continuous (prRat D) :=
  (genuinePi1HemiEquiv (curveMod D.E)).symm.continuous.comp (continuous_toPi1 _ _ _ _)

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

theorem piCmodPr_prRat (σ : GalMod D) : HodgeTheater.piCmodPr D (prRat D σ) = coef σ := by
  rw [prRat_apply, piCmodPr_symm, toPi1_apply, piConst_mk]
  ext c
  rw [galConstEquiv_apply]
  have h : galResConst (coordT (xN (curveMod D.E))) (galModEquiv D σ)
      ((HodgeTheater.constFmodEquiv D).symm c) = (HodgeTheater.constFmodEquiv D).symm (coef σ c) :=
    Subtype.ext (galLCEquiv_apply_ι (constEmb D) (hemiData (curveMod D.E)).transcendental σ c)
  rw [h, AlgEquiv.apply_symm_apply]

end Iut.Multiradial.Kappa.Genuine
