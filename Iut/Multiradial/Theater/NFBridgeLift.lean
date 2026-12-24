/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.GalModelLiftComap
import Iut.Multiradial.Theater.NFBridge

/-!
# Isomorphisms of `‡F^⊚ ⇢ ‡F^⊛` compatible with `⇢` on the Frobenioids (MR30 Phase I, WP-H2c)

IUT I, Definition 5.5 (i) (c) (`references/iut1.txt`): the arrow `⇢` of an NF-bridge consists of
a morphism `‡D^⊚ → ‡D^⊛` **and an isomorphism `‡F^⊚ ≅ ‡F^⊛|‡D^⊚`**. In WP-H2b the isomorphisms of
`NFGlobal`s were only required to commute with the morphisms of base categories. `NFGlobal.Iso`
(`Theater/NFBridge.lean`) now requires both squares (`NFArrow.IsoCompat`): on the base categories
and on the functors `‡F^⊚ ⥤ ‡F^⊛`. This file proves the bijectivity statements for these
isomorphisms.

## Contents

* **`liftCirc D α γ hγ`**, **`liftStar D γ`**: for `α ∈ Aut(π₁(C̲_K))` with
  `piCKuCmod ∘ α = γ (piCKuCmod −) γ⁻¹`, the automorphisms of the models `F^⊚`, `F^⊛` over `α_*`,
  `(conj γ)_*` given on the fields by `y ↦ g y`, `g = piCmodPr γ` (`GalModel.liftIso`).
  Constructions, no named hypotheses.
* **`restrictLiftSq`**, **`circToStarLiftSq`**: they commute with the restriction functor
  `restrictStar : F^⊛|D^⊚ ⥤ F^⊛` and with `circToStar : †D^⊚ → †D^⊛` up to natural isomorphism
  (`GalModel.liftIsoComapSq`, `circToStarConjSq`). Constructions, no named hypotheses.
* **`NFGlobal.exists_iso_lift`**: every isomorphism `‡D^⊚ ≅ ‡D^⊚'` lifts to an isomorphism of the
  `NFGlobal`s compatible with `⇢` on bases and Frobenioids; inputs `hEl`, `hS`, `hDGC`, `hj`
  (through `piCKu_aut_eq_conj`).
* **`NFGlobal.Iso.ext_of_toD`**: an isomorphism is determined by its base classes (no named
  inputs; `fCircFrob_autRigid`, `fStarFrob_autRigid`).
* **`NFGlobal.Iso.toDcirc_bijective`**, **`NFGlobal.Iso.toD_bijective`**: IUT I, Corollary 5.3 (i)
  with Example 5.1 (i) for the global parts of NF-bridges, for isomorphisms compatible with `⇢` on
  the Frobenioids. Inputs `hEl`, `hS`, `hDGC`, `hj`. **`CmodSemiAbsConj` is no longer an input**
  (it was in WP-H2b/H2c part 1, through the lifting half of Corollary 5.3 (i) for `F^⊛`): only the
  automorphisms of `F^⊛` over conjugations `(conj γ)_*` are needed, and `liftStar` constructs them.
  `CmodSemiAbsConj` is still the input of `fStarFrob_autLift` (every self-equivalence of `†D^⊛`
  lifts), which is not used here.

## What is not proved

* The two natural isomorphisms of `NFArrow.IsoCompat` (on the bases and on the Frobenioids) are
  not required to be compatible with each other through the projections `‡F ⥤ ‡D`.
* `isArrow` of `NFArrow` asks for the squares through *some* identification with the models; the
  proofs use only this.
-/

noncomputable section

namespace Iut.Multiradial.Theater

open CategoryTheory NumberField Iut.Anabelian Iut.Reconstruction Iut.Reconstruction.Thm19
  Belyi.Anabelian Iut.HodgeTheater
  Iut.Frobenioid PrimeStrip

variable {D : InitialThetaData.{0}}

/-! ### Lifts compatible with `⇢` on the Frobenioids -/

variable (D) in
/-- `P' = toGalBase` is induced by `π₁(C_{F_mod}) ↠ Gal(F̄/F_mod)` up to the targets' subgroups. -/
lemma hrepStar {A A' : DStar D} (f : A ⟶ A') :
    (piCmodPr D (OrbitHom.rep f))⁻¹ * OrbitHom.rep ((toGalBase D).map f) ∈
      ((toGalBase D).obj A').H :=
  GalModel.rep_map_mem (piCmodPr D) (isOpen_map_piCmodPr D) f

variable (D) in
/-- `piCmodPr (γ x γ⁻¹) = g piCmodPr(x) g⁻¹` for `g = piCmodPr γ`. -/
lemma conj_piCmodPr (γ x : piCmod D) :
    piCmodPr D (conjCME γ x) = piCmodPr D γ * piCmodPr D x * (piCmodPr D γ)⁻¹ := by
  rw [conjCME_apply, map_mul, map_mul, map_inv]

variable (D) in
/-- **The lift of `(conj γ)_*` to `F^⊛`** (`GalModel.liftIso` for `σ = conj γ`, `g = piCmodPr γ`):
on the fields it is `y ↦ g y`. A construction; no named hypotheses. -/
def liftStar (γ : piCmod D) : (fStarFrob D).Iso (fStarFrob D) :=
  GalModel.liftIso (P := toGalBase D) (p := piCmodPr D) (fun _ => rfl) (hrepStar D) (conjCME γ)
    (piCmodPr D γ) (conj_piCmodPr D γ)

set_option maxHeartbeats 4000000 in
-- unifying `fCircFrob D` (pulled back twice) with the model over `mapFunctor ⋙ toGalBase`
variable (D) in
/-- **The lift of `α_*` to `F^⊚`** for `piCKuCmod ∘ α = γ (piCKuCmod −) γ⁻¹` (`GalModel.liftIso`,
`g = piCmodPr γ`; as in `fCircFrob_autLift`): on the fields it is `y ↦ g y`. A construction; no
named hypotheses. -/
def liftCirc (α : PiCK D ≃ₜ* PiCK D) (γ : piCmod D)
    (hγ : ∀ x, piCKuCmod D (α x) = γ * piCKuCmod D x * γ⁻¹) : (fCircFrob D).Iso (fCircFrob D) :=
  GalModel.liftIso
    (P := OrbitObj.mapFunctor (piCKuCmod D).toMonoidHom (isOpen_map_piCKuCmod D) ⋙ toGalBase D)
    (p := (piCmodPr D).comp (piCKuCmod D).toMonoidHom)
    (GalModel.hobj_comp _ (isOpen_map_piCKuCmod D) (fun _ => rfl))
    (GalModel.hrep_comp _ (isOpen_map_piCKuCmod D) (fun _ => rfl) (hrepStar D))
    α (piCmodPr D γ)
    (GalModel.hαg_comp (piCKuCmod D).toMonoidHom α (conjCME γ) hγ (piCmodPr D γ)
      (conj_piCmodPr D γ))

set_option maxHeartbeats 4000000 in
-- unifying `fCircFrob D` (pulled back twice) with the model over `mapFunctor ⋙ toGalBase`
variable (D) in
/-- **The lifts commute with the restriction functor** `restrictStar : F^⊛|D^⊚ ⥤ F^⊛`:
`restrictStar ⋙ liftStar γ ≅ liftCirc α γ ⋙ restrictStar` (`GalModel.liftIsoComapSq`,
`PrimeStrip/GalModelLiftComap.lean`). A construction; no named hypotheses. -/
def restrictLiftSq (α : PiCK D ≃ₜ* PiCK D) (γ : piCmod D)
    (hγ : ∀ x, piCKuCmod D (α x) = γ * piCKuCmod D x * γ⁻¹) :
    restrictStar D ⋙ (liftStar D γ).C.functor ≅ (liftCirc D α γ hγ).C.functor ⋙ restrictStar D :=
  GalModel.liftIsoComapSq (P' := toGalBase D) (p' := piCmodPr D) (piCKuCmod D).toMonoidHom
    (isOpen_map_piCKuCmod D) α (conjCME γ) hγ (fun _ => rfl) (hrepStar D) (piCmodPr D γ)
    (conj_piCmodPr D γ)

variable (D) in
/-- **The lifts commute with the natural morphism** `circToStar : †D^⊚ → †D^⊛`
(`circToStarConjSq`; the base functors of the lifts are `(conj γ)_*` and `α_*`). -/
def circToStarLiftSq (α : PiCK D ≃ₜ* PiCK D) (γ : piCmod D)
    (hγ : ∀ x, piCKuCmod D (α x) = γ * piCKuCmod D x * γ⁻¹) :
    circToStar D ⋙ (liftStar D γ).D.functor ≅ (liftCirc D α γ hγ).D.functor ⋙ circToStar D :=
  circToStarConjSq D α γ hγ

/-- **Every isomorphism `‡D^⊚ ≅ ‡D^⊚'` lifts to an isomorphism of global parts of NF-bridges
compatible with `⇢` on the bases and on the Frobenioids.** Through the models, an automorphism
`α` of `π₁(C̲_K)` is conjugation by some `γ ∈ π₁(C_{F_mod})` (`piCKu_aut_eq_conj`; inputs `hEl`,
`hS`, `hDGC`, `hj`), and `liftCirc`, `liftStar` give the lift (squares `circToStarLiftSq`,
`restrictLiftSq`). `CmodSemiAbsConj` is not
used: only automorphisms of `F^⊛` over conjugations `(conj γ)_*` are needed here. -/
theorem NFGlobal.exists_iso_lift (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) {A B : NFGlobal D}
    (a : CatIsom A.Fcirc.X.D B.Fcirc.X.D) : ∃ x : A.Iso B, x.Fcirc.toD = a := by
  obtain ⟨a₀, b₀, ⟨h₀⟩, ⟨r₀⟩⟩ := A.arrow.isArrow
  obtain ⟨a₁, b₁, ⟨h₁⟩, ⟨r₁⟩⟩ := B.arrow.isArrow
  obtain ⟨e, rfl⟩ := CatIsom.mk_surjective a
  let ε : dCircModel D ≌ dCircModel D := (a₀.D.symm.trans e).trans a₁.D
  obtain ⟨α, ⟨i⟩⟩ := (orbitEquivRecon_of_profinite : OrbitEquivRecon (PiCK D) (PiCK D)) ε
  obtain ⟨γ, hγ, -⟩ := piCKu_aut_eq_conj D hEl hS hDGC hj α
  let φ := liftCirc D α γ hγ
  let ψ := liftStar D γ
  refine ⟨⟨FrobCat.IsoClass.mk ((a₀.trans φ).trans a₁.symm),
    FrobCat.IsoClass.mk ((b₀.trans ψ).trans b₁.symm),
    ⟨_, _, rfl, rfl, ⟨sqConj _ _ _ a₀.D b₀.D a₁.D b₁.D φ.D ψ.D h₀ (circToStarLiftSq D α γ hγ) h₁⟩,
      ⟨sqConj _ _ _ a₀.C b₀.C a₁.C b₁.C φ.C ψ.C r₀ (restrictLiftSq D α γ hγ) r₁⟩⟩⟩, ?_⟩
  change CatIsom.mk ((a₀.D.trans φ.D).trans a₁.D.symm) = CatIsom.mk e
  rw [← CatIsom.conj_cancel (CatIsom.mk a₀.D) (CatIsom.mk a₁.D) (CatIsom.mk e)]
  exact CatIsom.mk_eq_mk.2
    ⟨Functor.isoWhiskerRight (Functor.isoWhiskerLeft a₀.D.functor i.symm) a₁.D.inverse⟩

/-- **`F ↦ D` is injective on isomorphisms of global parts of NF-bridges** (no named hypotheses):
the classes `‡F^⊚ ≅ ‡F^⊚'`, `‡F^⊛ ≅ ‡F^⊛'` are determined by their base classes
(`fCircFrob_autRigid`, `fStarFrob_autRigid`: IUT I, Corollary 5.3 (i), injectivity). -/
theorem NFGlobal.Iso.ext_of_toD {A B : NFGlobal D} {x y : A.Iso B}
    (h₁ : x.Fcirc.toD = y.Fcirc.toD) (h₂ : x.Fstar.toD = y.Fstar.toD) : x = y := by
  obtain ⟨a⟩ := A.Fcirc.iso_model
  obtain ⟨b⟩ := A.Fstar.iso_model
  exact NFGlobal.Iso.ext
    (FrobCat.IsoClass.toD_injective (FrobCat.autRigid_of_iso a (fCircFrob_autRigid D)) h₁)
    (FrobCat.IsoClass.toD_injective (FrobCat.autRigid_of_iso b (fStarFrob_autRigid D)) h₂)

/-- **IUT I, Corollary 5.3 (i) with Example 5.1 (i), for the global parts of NF-bridges**: the
map `Isom((‡F^⊚ ⇢ ‡F^⊛), (‡F^⊚' ⇢ ‡F^⊛')) → Isom(‡D^⊚, ‡D^⊚')` is bijective, for isomorphisms
compatible with `⇢` on the bases and on the Frobenioids (`NFArrow.IsoCompat`). Injectivity: no
named inputs (`NFGlobal.Iso.ext_of_toD`, and the uniqueness of the extension, `starIso_unique`).
Surjectivity: `hEl`, `hS`, `hDGC`, `hj` (`NFGlobal.exists_iso_lift`). -/
theorem NFGlobal.Iso.toDcirc_bijective (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (A B : NFGlobal D) :
    Function.Bijective (fun x : A.Iso B => x.Fcirc.toD) := by
  constructor
  · intro x y hxy
    have e : x.Fcirc.toD = y.Fcirc.toD := hxy
    have hy : ArrowCompat A.arrow.base B.arrow.base x.Fcirc.toD y.Fstar.toD := by
      rw [e]
      exact y.compatD
    exact NFGlobal.Iso.ext_of_toD e (NFGlobal.starIso_unique x.compatD hy)
  · intro a
    exact NFGlobal.exists_iso_lift hEl hS hDGC hj a

/-- **IUT I, Corollary 5.3 (i), for the global parts of NF-bridges**: the map from isomorphisms
`(‡F^⊚ ⇢ ‡F^⊛) ≅ (‡F^⊚' ⇢ ‡F^⊛')` (compatible with `⇢` on the bases and on the Frobenioids) to
compatible pairs of isomorphisms `‡D^⊚ ≅ ‡D^⊚'`, `‡D^⊛ ≅ ‡D^⊛'` is bijective. Inputs `hEl`, `hS`,
`hDGC`, `hj` (surjectivity, `NFGlobal.exists_iso_lift`); injectivity has none. -/
theorem NFGlobal.Iso.toD_bijective (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (A B : NFGlobal D) :
    Function.Bijective (NFGlobal.Iso.toD : A.Iso B → _) := by
  constructor
  · intro x y hxy
    simp only [NFGlobal.Iso.toD, Subtype.mk.injEq, Prod.mk.injEq] at hxy
    exact NFGlobal.Iso.ext_of_toD hxy.1 hxy.2
  · rintro ⟨⟨p₁, p₂⟩, hp⟩
    obtain ⟨x, hx⟩ := NFGlobal.exists_iso_lift hEl hS hDGC hj p₁
    refine ⟨x, Subtype.ext (Prod.ext hx ?_)⟩
    have hp' : ArrowCompat A.arrow.base B.arrow.base x.Fcirc.toD p₂ := by
      rw [hx]
      exact hp
    exact NFGlobal.starIso_unique x.compatD hp'

end Iut.Multiradial.Theater
