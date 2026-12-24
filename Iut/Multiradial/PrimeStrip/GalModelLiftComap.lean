/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.GalModelLift
import Iut.Multiradial.Theater.OuterHom

/-!
# Lifts of conjugations commute with the change of base (MR30 Phase I, WP-H2c part 2)

The setting is that of `PrimeStrip/GalModelLift.lean`, for two groups:

* `P' : B(Γ')⁰ ⥤ B(Gal(E/F))⁰`, induced by a continuous `p' : Γ' → Gal(E/F)` (`hobj'`, `hrep'`);
* `j : Γ → Γ'`, mapping open subgroups to open subgroups, and `P = j_* ⋙ P'`, `p = p' ∘ j`;
* the model Frobenioid over `B(Γ)⁰` is that of the monoids pulled back along `P`, i.e. the
  monoids of the model over `B(Γ')⁰` pulled back along `j_*`; `Model.comapFunctor j_*` is the
  change of base functor from the former to the latter.

For `Γ = π₁(C̲_K)`, `Γ' = π₁(C_{F_mod})`, `j = piCKuCmod`, `P' = toGalBase`, this is
`restrictStar : F^⊚ = F^⊛|D^⊚ ⥤ F^⊛` of IUT I, Example 5.1 (iii)
(`Multiradial/Theater/NFBridge.lean`).

## Main result

**`GalModel.liftIsoComapSq`**: let `α ∈ Aut(Γ)`, `σ ∈ Aut(Γ')` with `j ∘ α = σ ∘ j`, and let
`p'(σ x) = g p'(x) g⁻¹`. Then the lifts `liftIso α g` (over `B(Γ)⁰`) and `liftIso σ g`
(over `B(Γ')⁰`) commute with the change of base up to a natural isomorphism:
`comap ⋙ (liftIso σ g) ≅ (liftIso α g) ⋙ comap`. The components are the base isomorphisms
`σ_*(j_* A) ≅ j_*(α_* A)` (right multiplication by `1`), with zero divisor and unit. It is a
construction with a proof of the relation; no named hypotheses.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory NumberField Iut.Frobenioid Iut.Multiradial.Theater

variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [IsGalois F E]
  [IsAlgClosed E] {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
  {P' : OrbitObj Γ' ⥤ OrbitObj (GalG F E)} {p' : Γ' →* GalG F E}

namespace GalModel

variable (j : Γ →* Γ') (hj : ∀ U : Subgroup Γ, IsOpen (U : Set Γ) → IsOpen (U.map j : Set Γ'))

/-- **The change of base functor** `j_*`: from the model Frobenioid over `B(Γ)⁰` of the monoids
pulled back along `j_* ⋙ P'` to the model Frobenioid over `B(Γ')⁰` of the monoids pulled back
along `P'` (`Model.comapFunctor`). -/
abbrev comapF :
    (modelFrob (Φ (OrbitObj.mapFunctor j hj ⋙ P')) (B (OrbitObj.mapFunctor j hj ⋙ P'))
      (divB (OrbitObj.mapFunctor j hj ⋙ P'))).C ⥤ (modelFrob (Φ P') (B P') (divB P')).C :=
  Model.comapFunctor (Φ := Φ P') (B := B P') (divB := divB P') (OrbitObj.mapFunctor j hj)
    (fun f hf => isFSM_map_of_orbit _ f hf)

variable (α : Γ ≃ₜ* Γ) (σ : Γ' ≃ₜ* Γ') (hjα : ∀ x, j (α x) = σ (j x))

/-- **The base square** `j_* ⋙ σ_* ≅ α_* ⋙ j_*` for `j ∘ α = σ ∘ j`: components are right
multiplications by `1`. -/
def baseSq :
    OrbitObj.mapFunctor j hj ⋙ OrbitObj.isoFunctor σ ≅
      OrbitObj.isoFunctor α ⋙ OrbitObj.mapFunctor j hj :=
  (mapFunctorComp j (σ : Γ' →* Γ') hj (isOpen_map_of_continuousMulEquiv σ)
      (fun U hU => by
        rw [← Subgroup.map_map]
        exact isOpen_map_of_continuousMulEquiv σ _ (hj U hU))).symm ≪≫
    mapFunctorCongr (j.comp (α : Γ →* Γ)) ((σ : Γ' →* Γ').comp j)
      (fun U hU => by
        rw [← Subgroup.map_map]
        exact hj _ (isOpen_map_of_continuousMulEquiv α U hU))
      (fun U hU => by
        rw [← Subgroup.map_map]
        exact isOpen_map_of_continuousMulEquiv σ _ (hj U hU))
      (fun x => (hjα x).symm) ≪≫
    mapFunctorComp (α : Γ →* Γ) j (isOpen_map_of_continuousMulEquiv α) hj _

/-- The components of the base square fix the base coset. -/
lemma baseSq_app_mk_one (A : OrbitObj Γ) :
    ((baseSq j hj α σ hjα).hom.app A).toFun (QuotientGroup.mk 1) = QuotientGroup.mk 1 := by
  change (QuotientGroup.mk (1 * 1⁻¹ * 1 * 1) : Γ' ⧸ _) = _
  simp only [inv_one, mul_one]

/-- The representative of a component of the base square lies in the target subgroup. -/
lemma rep_baseSq_mem (A : OrbitObj Γ) :
    OrbitHom.rep ((baseSq j hj α σ hjα).hom.app A) ∈
      ((OrbitObj.mapFunctor j hj).obj ((OrbitObj.isoFunctor α).obj A)).H :=
  OrbitHom.rep_mem_of_mk_one (baseSq_app_mk_one j hj α σ hjα A)

variable (hobj' : ∀ A, (P'.obj A).H = A.H.map p')
  (hrep' : ∀ {A A' : OrbitObj Γ'} (f : A ⟶ A'), (p' (OrbitHom.rep f))⁻¹ * OrbitHom.rep (P'.map f) ∈
    (P'.obj A').H)
  (g : GalG F E) (hσg : ∀ x, p' (σ x) = g * p' x * g⁻¹)

include hjα hσg in
lemma hαg_comp : ∀ x, (p'.comp j) (α x) = g * (p'.comp j) x * g⁻¹ := fun x => by
  rw [MonoidHom.comp_apply, hjα, hσg, MonoidHom.comp_apply]

/-- `pbDiv` along a composite that agrees with a third map on elements. -/
lemma pbDiv2_eq {X Y Z : OrbitObj (GalG F E)} (φ₁ : Fix X →+* Fix Y) (φ₂ : Fix Y →+* Fix Z)
    (φ₃ : Fix X →+* Fix Z) (h : ∀ y, ((φ₂ (φ₁ y) : Fix Z) : E) = φ₃ y)
    (x : ArithDivG (Fix X)) : pbDiv φ₂ (pbDiv φ₁ x) = pbDiv φ₃ x := by
  have e : φ₂.comp φ₁ = φ₃ := RingHom.ext fun y => Subtype.ext (h y)
  rw [pbDiv_comp, e]

/-- `pbU` along a composite that agrees with a third map on elements. -/
lemma pbU2_eq {X Y Z : OrbitObj (GalG F E)} (φ₁ : Fix X →+* Fix Y) (φ₂ : Fix Y →+* Fix Z)
    (φ₃ : Fix X →+* Fix Z) (h : ∀ y, ((φ₂ (φ₁ y) : Fix Z) : E) = φ₃ y)
    (u : Additive (Fix X)ˣ) : pbU φ₂ (pbU φ₁ u) = pbU φ₃ u := by
  have e : φ₂.comp φ₁ = φ₃ := RingHom.ext fun y => Subtype.ext (h y)
  rw [pbU_comp, e]

include hobj' hrep' in
/-- **The field identity behind the square**: `P'(θ_A) ∘ τ^α_A = τ^σ_{j_* A}` on elements of
`L_A` (both are `y ↦ g y`). -/
lemma sigma_baseSq_tau_apply (A : OrbitObj Γ)
    (y : Fix (P'.obj ((OrbitObj.mapFunctor j hj).obj A))) :
    ((sigma (P'.map ((baseSq j hj α σ hjα).hom.app A))
        (tau (hobj_comp j hj hobj') α g (hαg_comp j α σ hjα g hσg) A y) :
          Fix (P'.obj ((OrbitObj.isoFunctor σ).obj ((OrbitObj.mapFunctor j hj).obj A)))) : E) =
      (tau hobj' σ g hσg ((OrbitObj.mapFunctor j hj).obj A) y :
        Fix (P'.obj ((OrbitObj.isoFunctor σ).obj ((OrbitObj.mapFunctor j hj).obj A)))) :=
  sigma_apply_of_mem hobj' hrep' _ (rep_baseSq_mem j hj α σ hjα A) _

/-- **The component of the square at `X = (A, a)`**: `(1, θ_A, 0, 0)` from
`σ_*(j_* A), τ^σ a` to `j_*(α_* A), τ^α a`. -/
def liftIsoComapHom (X : (modelFrob (Φ (OrbitObj.mapFunctor j hj ⋙ P'))
    (B (OrbitObj.mapFunctor j hj ⋙ P')) (divB (OrbitObj.mapFunctor j hj ⋙ P'))).C) :
    (liftIso hobj' hrep' σ g hσg).C.functor.obj ((comapF j hj).obj X) ⟶
      (comapF j hj).obj ((liftIso (hobj_comp j hj hobj') (hrep_comp j hj hobj' hrep') α g
        (hαg_comp j α σ hjα g hσg)).C.functor.obj X) :=
  Model.mk1 ((baseSq j hj α σ hjα).hom.app X.base) 0 ((Φ P').pos _).zero_mem 0 (by
    rw [map_zero, add_zero, add_zero]
    exact (pbDiv2_eq _ _ _ (sigma_baseSq_tau_apply j hj α σ hjα hobj' hrep' g hσg X.base) X.α).symm)

set_option maxHeartbeats 1000000 in
-- the kernel unfolds the transport functors of `liftIso` in the naturality proof
/-- **Lifts of conjugations commute with the change of base**: for `j ∘ α = σ ∘ j` and
`p'(σ x) = g p'(x) g⁻¹`, `comap ⋙ (liftIso σ g) ≅ (liftIso α g) ⋙ comap`
(see the module docstring). -/
def liftIsoComapSq :
    comapF j hj ⋙ (liftIso hobj' hrep' σ g hσg).C.functor ≅
      (liftIso (hobj_comp j hj hobj') (hrep_comp j hj hobj' hrep') α g
        (hαg_comp j α σ hjα g hσg)).C.functor ⋙ comapF j hj :=
  NatIso.ofComponents
    (fun X => @asIso _ _ _ _ (liftIsoComapHom j hj α σ hjα hobj' hrep' g hσg X)
      (Model.isIso_of _ rfl (inferInstanceAs (IsIso ((baseSq j hj α σ hjα).hom.app X.base))) rfl))
    (fun {X Y} φ => by
      refine Model.hom_ext (mul_comm _ _) ((baseSq j hj α σ hjα).hom.naturality φ.base) ?_ ?_
      · change (Φ P').pb _ (0 : (Φ P').obj _) + ((1 : ℕ+) : ℕ) • _ = _ + _ • (0 : (Φ P').obj _)
        rw [map_zero, zero_add, smul_zero, add_zero, PNat.one_coe, one_smul]
        exact (pbDiv2_eq _ _ _ (sigma_baseSq_tau_apply j hj α σ hjα hobj' hrep' g hσg X.base)
          φ.div).symm
      · change (B P').pb _ (0 : (B P').obj _) + ((1 : ℕ+) : ℕ) • _ = _ + _ • (0 : (B P').obj _)
        rw [map_zero, zero_add, smul_zero, add_zero, PNat.one_coe, one_smul]
        exact (pbU2_eq _ _ _ (sigma_baseSq_tau_apply j hj α σ hjα hobj' hrep' g hσg X.base)
          φ.u).symm)

end GalModel

end PrimeStrip

end Multiradial

end Iut
