/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.Model

/-!
# Evaluation of theta cocycles along sections (generic; MR30 WP-B2a)

IUT II, Cor. 2.5(ii) evaluates the theta class `θ ⊆ H¹(Π_Ÿ, μ)` by restricting it to the
decomposition groups `D_{t,μ−}` of the evaluation points. Such a decomposition group is the image
of a section `s : G → Π_Ÿ` of the augmentation `Π_X → G` (the "evaluation section" of IUT I,
Ex. 4.4(i)). This file records the generic, purely group-theoretic part of this operation for the
model theta setting of `Env/Model.lean` (`aug : Π_X → G`, `ψ : G → Aut μ`, `Π_Ÿ ⊆ Π_X`):

* `evalCoc η s = η ∘ s : G → μ`; it is a cocycle of `G` (`isCocycle_evalCoc`), and cohomologous
  cocycles give cohomologous evaluations (`cohomologous_evalCoc`), so evaluation is defined on
  classes;
* evaluation is multiplicative (`evalCoc_mul`) and is the identity on restrictions of cocycles of
  `G` (`evalCoc_resAug`: a cochain `κ ∘ aug` pulled back from `G` evaluates to `κ`);
* **change of label by conjugation** (`conjSec`, `evalCoc_conjSec`): for a geometric element
  `a ∈ Π_X` (`aug a = 1`; e.g. a lift of a generator of `Gal(Y/X) ≅ ℤ`) and a normal `Π_Ÿ`, the
  conjugate `a·s·a⁻¹` is again a section, and evaluating `η` along it is evaluating the
  conjugated cocycle `η(a · a⁻¹)` along `s`; with a functional equation
  `η(a h a⁻¹) = η(h)·F(h)` ([EtTh] Prop. 1.5(iii) is of this form, `F` the Kummer class of the
  automorphy factor), the evaluation at the new label is the old one times the evaluation of `F`
  (`evalCoc_conjSec_of_eq`).

All of this holds by unfolding the definitions (composition of maps); it is the formal skeleton of
IUT II Cor. 2.5(ii), **not** a proof of it. The content — which sections are the evaluation
sections, and the value of `F` along them — is in `EtaleTheta/ThetaEvalPoints.lean` (for MR14's
class of the Tate curve, where the values are computed: the Gaussian `s^{−a²}`). Instantiation at
the genuine environment `envD` of `Π_v` (WP-B0a/B0b) and the theta monoids of WP-B1 (PR #61) is a
TODO after #55/#61.
-/

namespace Iut.EtaleTheta.Env

universe u

variable {PX G μ : Type u} [Group PX] [Group G] [CommGroup μ] {aug : PX →* G}
  {ψ : G →* MulAut μ} {PYdd : Subgroup PX}

/-- **Evaluation of a cochain of `Π_Ÿ` along a section** `s : G → Π_Ÿ` of the augmentation:
`η ↦ η ∘ s`. -/
def evalCoc (η : PYdd → μ) (s : G →* PYdd) : G → μ := fun g => η (s g)

omit [CommGroup μ] in
@[simp] lemma evalCoc_apply (η : PYdd → μ) (s : G →* PYdd) (g : G) :
    evalCoc η s g = η (s g) := rfl

/-- The evaluation of a cocycle along a section of the augmentation is a cocycle of `G`. -/
theorem isCocycle_evalCoc {η : PYdd → μ} (hη : IsCocycle (actDD aug ψ PYdd) η)
    {s : G →* PYdd} (hs : ∀ g, aug (s g) = g) : IsCocycle ψ (evalCoc η s) := by
  intro g h
  simp only [evalCoc_apply, map_mul]
  rw [hη]
  change η (s g) * ψ (aug (s g : PX)) (η (s h)) = _
  rw [hs]

/-- Cohomologous cocycles have cohomologous evaluations: evaluation is defined on classes. -/
theorem cohomologous_evalCoc {η η' : PYdd → μ}
    (h : Cohomologous (actDD aug ψ PYdd) η η') {s : G →* PYdd} (hs : ∀ g, aug (s g) = g) :
    Cohomologous ψ (evalCoc η s) (evalCoc η' s) := by
  obtain ⟨ζ, hζ⟩ := h
  refine ⟨ζ, fun g => ?_⟩
  rw [evalCoc_apply, hζ, evalCoc_apply]
  change ζ * η (s g) * (ψ (aug (s g : PX)) ζ)⁻¹ = _
  rw [hs]

/-- Evaluation is multiplicative. -/
@[simp] lemma evalCoc_mul (η η' : PYdd → μ) (s : G →* PYdd) :
    evalCoc (η * η') s = evalCoc η s * evalCoc η' s := rfl

omit [CommGroup μ] in
/-- **Evaluating a pulled-back cochain**: the cochain `κ ∘ aug` on `Π_Ÿ`, pulled back from a
cochain `κ` of `G`, evaluates to `κ` along any section of `aug`. -/
theorem evalCoc_resAug (κ : G → μ) {s : G →* PYdd} (hs : ∀ g, aug (s g) = g) :
    evalCoc (fun h : PYdd => κ (aug h)) s = κ :=
  funext fun g => by rw [evalCoc_apply, hs]

section Conj

variable [PYdd.Normal]

/-- The conjugate section `g ↦ a·s(g)·a⁻¹` (`Π_Ÿ` normal). -/
def conjSec (a : PX) (s : G →* PYdd) : G →* PYdd :=
  ((MulAut.conjNormal (H := PYdd) a).toMonoidHom).comp s

@[simp] lemma coe_conjSec_apply (a : PX) (s : G →* PYdd) (g : G) :
    (conjSec a s g : PX) = a * s g * a⁻¹ := rfl

/-- **The conjugate of a section by a geometric element is a section.** -/
theorem aug_conjSec {a : PX} (ha : aug a = 1) {s : G →* PYdd} (hs : ∀ g, aug (s g) = g) (g : G) :
    aug (conjSec a s g) = g := by
  rw [coe_conjSec_apply, map_mul, map_mul, ha, hs, map_inv, ha]
  simp

/-- The cochain `h ↦ η(a·h·a⁻¹)` (conjugation of the argument). -/
def conjArg (a : PX) (η : PYdd → μ) : PYdd → μ := fun h => η (MulAut.conjNormal a h)

omit [CommGroup μ] in
/-- **Changing the label by conjugation** (formal): evaluating `η` along `a·s·a⁻¹` is evaluating
`η(a · a⁻¹)` along `s`. -/
theorem evalCoc_conjSec (a : PX) (η : PYdd → μ) (s : G →* PYdd) :
    evalCoc η (conjSec a s) = evalCoc (conjArg a η) s := rfl

/-- **The value at the new label** (formal): if `η(a h a⁻¹) = η(h)·F(h)` for all `h ∈ Π_Ÿ` (a
functional equation of the form of [EtTh] Prop. 1.5(iii)), then the evaluation along `a·s·a⁻¹`
is the evaluation along `s` times the evaluation of `F`. -/
theorem evalCoc_conjSec_of_eq {a : PX} {η F : PYdd → μ}
    (hF : ∀ h, η (MulAut.conjNormal a h) = η h * F h) (s : G →* PYdd) :
    evalCoc η (conjSec a s) = evalCoc η s * evalCoc F s :=
  funext fun g => hF (s g)

end Conj

end Iut.EtaleTheta.Env
