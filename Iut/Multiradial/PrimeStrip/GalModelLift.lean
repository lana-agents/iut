/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.GalModelRigid
import Iut.Multiradial.PrimeStrip.Transport

/-!
# Lifting conjugations to global model Frobenioids (MR30 Phase I, WP-H2c)

The setting is that of `PrimeStrip/GalModelRigid.lean`:
* a model Frobenioid over `B(Γ)⁰`;
* the monoids of [FrdI], Example 6.3, pulled back along a functor `P : B(Γ)⁰ ⥤ B(Gal(E/F))⁰`;
* `P` induced by a continuous `p : Γ → Gal(E/F)` (`hobj`, `hrep`).

Let `α` be an automorphism of `Γ` that `p` turns into conjugation by some `g ∈ Gal(E/F)`:
`p(α x) = g p(x) g⁻¹`. Then `α_* : B(Γ)⁰ ≌ B(Γ)⁰` lifts to an automorphism of the model
Frobenioid (`GalModel.liftIso`, built with `FrobCat.Iso.ofTransport`):

* on the field `L_A = Fix(P A)` it is `y ↦ g y`, an isomorphism `L_A ≅ L_{α_* A}`
  (`GalModel.conjHom`);
* divisors are transported by `pbDiv`, rational functions by `pbU`.

This is the surjectivity half of IUT I, Corollary 5.3 (i), for those self-equivalences of the
base that come from such `α`. For `F^⊚` these are all of them: automorphisms of `π₁(C̲_K)` are
conjugations in `π₁(C_{F_mod})` (`piCKu_aut_eq_conj`); see `Theater/NFBridge.lean`.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory NumberField Iut.Frobenioid

variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [IsGalois F E]
  [IsAlgClosed E] {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {P : OrbitObj Γ ⥤ OrbitObj (GalG F E)} {p : Γ →* GalG F E}

namespace GalModel

/-- **`y ↦ g y` as a map of fields `L_A → L_{A'}`**, for `g⁻¹ (P A').H g ⊆ (P A).H`. -/
def conjHom (g : GalG F E) {A A' : OrbitObj Γ}
    (h : ∀ x ∈ (P.obj A').H, g⁻¹ * x * g ∈ (P.obj A).H) : Fix (P.obj A) →+* Fix (P.obj A') where
  toFun y := ⟨g y, by
    rw [IntermediateField.mem_fixedField_iff]
    intro x hx
    have e := fix_apply y (h x hx)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply] at e
    have := congrArg g e
    rwa [algEquiv_apply_inv] at this⟩
  map_one' := Subtype.ext (map_one g)
  map_mul' a b := Subtype.ext (map_mul g (a : E) b)
  map_zero' := Subtype.ext (map_zero g)
  map_add' a b := Subtype.ext (map_add g (a : E) b)

@[simp] lemma conjHom_apply (g : GalG F E) {A A' : OrbitObj Γ}
    (h : ∀ x ∈ (P.obj A').H, g⁻¹ * x * g ∈ (P.obj A).H) (y : Fix (P.obj A)) :
    ((conjHom g h y : Fix (P.obj A')) : E) = g y := rfl

/-- Ring homomorphisms between the fields `L_A` are determined by their values in `E`. -/
lemma ringHom_ext_fix {A A' : OrbitObj Γ} {φ ψ : Fix (P.obj A) →+* Fix (P.obj A')}
    (h : ∀ y : Fix (P.obj A), ((φ y : Fix (P.obj A')) : E) = ψ y) : φ = ψ :=
  RingHom.ext fun y => Subtype.ext (h y)

/-- A ring endomorphism of `L_A` that is the identity on elements is the identity. -/
lemma ringHom_eq_id_fix {A : OrbitObj Γ} {φ : Fix (P.obj A) →+* Fix (P.obj A)}
    (h : ∀ y : Fix (P.obj A), ((φ y : Fix (P.obj A)) : E) = y) : φ = RingHom.id _ :=
  RingHom.ext fun y => Subtype.ext (h y)

lemma inv_apply_apply (g : GalG F E) (y : E) : g⁻¹ (g y) = y := by
  have := algEquiv_apply_inv g⁻¹ y
  rwa [inv_inv] at this

variable (hobj : ∀ A, (P.obj A).H = A.H.map p)
  (hrep : ∀ {A A' : OrbitObj Γ} (f : A ⟶ A'), (p (OrbitHom.rep f))⁻¹ * OrbitHom.rep (P.map f) ∈
    (P.obj A').H)

include hrep in
lemma sigma_apply {A A' : OrbitObj Γ} (f : A ⟶ A') (y : Fix (P.obj A')) :
    ((sigma (P.map f) y : Fix (P.obj A)) : E) = p (OrbitHom.rep f) y :=
  rep_map_apply p hrep f y.2

include hobj hrep in
/-- `sigma (P f)` is the identity on elements if `rep f` lies in the target subgroup. -/
lemma sigma_apply_of_mem {A A' : OrbitObj Γ} (f : A ⟶ A') (hf : OrbitHom.rep f ∈ A'.H)
    (y : Fix (P.obj A')) : ((sigma (P.map f) y : Fix (P.obj A)) : E) = y := by
  rw [sigma_apply hrep, p_apply_of_mem p hobj hf y.2]

section Conj

variable (α : Γ ≃ₜ* Γ) (g : GalG F E) (hαg : ∀ x, p (α x) = g * p x * g⁻¹)

include hobj hαg in
lemma conj_mem_fwd (A : OrbitObj Γ) :
    ∀ x ∈ (P.obj ((OrbitObj.isoFunctor α).obj A)).H, g⁻¹ * x * g ∈ (P.obj A).H := by
  intro x hx
  rw [hobj] at hx
  change x ∈ (A.H.map (α : Γ →* Γ)).map p at hx
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hx
  rw [hobj]
  refine ⟨a, ha, ?_⟩
  change p a = g⁻¹ * p (α a) * g
  rw [hαg]
  group

include hobj hαg in
lemma conj_mem_bwd (A : OrbitObj Γ) :
    ∀ x ∈ (P.obj A).H, g⁻¹⁻¹ * x * g⁻¹ ∈ (P.obj ((OrbitObj.isoFunctor α).obj A)).H := by
  intro x hx
  rw [hobj] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  rw [hobj]
  refine ⟨α a, ⟨a, ha, rfl⟩, ?_⟩
  rw [hαg, inv_inv]

/-- **`τ_A : L_A ≅ L_{α_* A}`, `y ↦ g y`.** -/
abbrev tau (A : OrbitObj Γ) : Fix (P.obj A) →+* Fix (P.obj ((OrbitObj.isoFunctor α).obj A)) :=
  conjHom g (conj_mem_fwd hobj α g hαg A)

/-- The inverse of `τ_A`, `y ↦ g⁻¹ y`. -/
abbrev tauInv (A : OrbitObj Γ) : Fix (P.obj ((OrbitObj.isoFunctor α).obj A)) →+* Fix (P.obj A) :=
  conjHom g⁻¹ (conj_mem_bwd hobj α g hαg A)

lemma tauInv_comp_tau (A : OrbitObj Γ) :
    (tauInv hobj α g hαg A).comp (tau hobj α g hαg A) = RingHom.id _ :=
  ringHom_eq_id_fix fun y => by simp [inv_apply_apply]

lemma tau_comp_tauInv (A : OrbitObj Γ) :
    (tau hobj α g hαg A).comp (tauInv hobj α g hαg A) = RingHom.id _ :=
  ringHom_eq_id_fix fun y => by simp

include hrep in
/-- **Naturality of `τ`**: `τ_A ∘ σ_f = σ_{α_* f} ∘ τ_{A'}`. -/
lemma tau_comp_sigma {A A' : OrbitObj Γ} (f : A ⟶ A') :
    (tau hobj α g hαg A).comp (sigma (P.map f)) =
      (sigma (P.map ((OrbitObj.isoFunctor α).map f))).comp (tau hobj α g hαg A') := by
  refine ringHom_ext_fix fun y => ?_
  simp only [RingHom.comp_apply, conjHom_apply]
  rw [sigma_apply hrep, sigma_apply hrep]
  simp only [conjHom_apply]
  obtain ⟨c, hc, hce⟩ := Subgroup.mem_map.1
    (rep_map_mem (α : Γ →* Γ) (isOpen_map_of_continuousMulEquiv α) f)
  have hrf : OrbitHom.rep ((OrbitObj.isoFunctor α).map f) = α (OrbitHom.rep f) * α c := by
    change _ = (α : Γ →* Γ) (OrbitHom.rep f) * (α : Γ →* Γ) c
    rw [hce]
    group
  have hgy : g (y : E) ∈ Fix (P.obj ((OrbitObj.isoFunctor α).obj A')) :=
    (tau hobj α g hαg A' y).2
  have hpc : p (α c) (g y) = g y := by
    refine p_apply_of_mem p hobj (A := (OrbitObj.isoFunctor α).obj A') ?_ hgy
    exact ⟨c, hc, rfl⟩
  rw [hrf, map_mul, AlgEquiv.mul_apply, hpc, hαg, AlgEquiv.mul_apply, AlgEquiv.mul_apply,
    inv_apply_apply]

/-- `pbDiv` along `τ`, as an additive equivalence. -/
def divEquiv (A : OrbitObj Γ) :
    ArithDivG (Fix (P.obj A)) ≃+ ArithDivG (Fix (P.obj ((OrbitObj.isoFunctor α).obj A))) where
  toFun := pbDiv (tau hobj α g hαg A)
  invFun := pbDiv (tauInv hobj α g hαg A)
  left_inv x := by
    rw [pbDiv_comp, tauInv_comp_tau, pbDiv_id]
  right_inv x := by
    rw [pbDiv_comp, tau_comp_tauInv, pbDiv_id]
  map_add' := map_add _

lemma divEquiv_apply (A : OrbitObj Γ) (x : ArithDivG (Fix (P.obj A))) :
    divEquiv hobj α g hαg A x = pbDiv (tau hobj α g hαg A) x := rfl

end Conj

/-! ### The lift -/

section Lift

variable (α : Γ ≃ₜ* Γ) (g : GalG F E) (hαg : ∀ x, p (α x) = g * p x * g⁻¹)

include hαg in
lemma hαg_symm : ∀ x, p (α.symm x) = g⁻¹ * p x * g⁻¹⁻¹ := fun x => by
  have := hαg (α.symm x)
  rw [ContinuousMulEquiv.apply_symm_apply] at this
  rw [inv_inv, this]
  group

/-- `pbDiv` along a composite that is the identity on elements is the identity. -/
lemma pbDiv3_eq_self {A B C : OrbitObj Γ} (φ₁ : Fix (P.obj A) →+* Fix (P.obj B))
    (φ₂ : Fix (P.obj B) →+* Fix (P.obj C)) (φ₃ : Fix (P.obj C) →+* Fix (P.obj A))
    (h : ∀ y, ((φ₃ (φ₂ (φ₁ y)) : Fix (P.obj A)) : E) = y) (x : ArithDivG (Fix (P.obj A))) :
    pbDiv φ₃ (pbDiv φ₂ (pbDiv φ₁ x)) = x := by
  rw [pbDiv_comp, pbDiv_comp, show (φ₃.comp φ₂).comp φ₁ = RingHom.id _ from
    ringHom_eq_id_fix fun y => h y, pbDiv_id]

/-- `pbU` along a composite that is the identity on elements is the identity. -/
lemma pbU3_eq_self {A B C : OrbitObj Γ} (φ₁ : Fix (P.obj A) →+* Fix (P.obj B))
    (φ₂ : Fix (P.obj B) →+* Fix (P.obj C)) (φ₃ : Fix (P.obj C) →+* Fix (P.obj A))
    (h : ∀ y, ((φ₃ (φ₂ (φ₁ y)) : Fix (P.obj A)) : E) = y) (u : Additive (Fix (P.obj A))ˣ) :
    pbU φ₃ (pbU φ₂ (pbU φ₁ u)) = u := by
  rw [pbU_comp, pbU_comp, show (φ₃.comp φ₂).comp φ₁ = RingHom.id _ from
    ringHom_eq_id_fix fun y => h y, pbU_id]

/-- **The automorphism of the model Frobenioid lifting `α_*`** (for `p ∘ α = g p(−) g⁻¹`). -/
def liftIso : (modelFrob (Φ P) (B P) (divB P)).Iso (modelFrob (Φ P) (B P) (divB P)) :=
  FrobCat.Iso.ofTransport (OrbitObj.equivOfIso α)
    (fun A => divEquiv hobj α g hαg A)
    (fun A x => (pbDiv_mem_iff _ _).symm)
    (fun {A A'} f x => by
      change pbDiv (tau hobj α g hαg A) (pbDiv (sigma (P.map f)) x) =
        pbDiv (sigma (P.map ((OrbitObj.isoFunctor α).map f))) (pbDiv (tau hobj α g hαg A') x)
      rw [pbDiv_comp, pbDiv_comp, tau_comp_sigma hobj hrep])
    (fun A => pbU (tau hobj α g hαg A))
    (fun {A A'} f u => by
      change pbU (tau hobj α g hαg A) (pbU (sigma (P.map f)) u) =
        pbU (sigma (P.map ((OrbitObj.isoFunctor α).map f))) (pbU (tau hobj α g hαg A') u)
      rw [pbU_comp, pbU_comp, tau_comp_sigma hobj hrep])
    (fun A u => (pbDiv_divG _ u).symm)
    (fun A => divEquiv hobj α.symm g⁻¹ (hαg_symm α g hαg) A)
    (fun A x => (pbDiv_mem_iff _ _).symm)
    (fun {A A'} f x => by
      change pbDiv (tau hobj α.symm g⁻¹ (hαg_symm α g hαg) A) (pbDiv (sigma (P.map f)) x) =
        pbDiv (sigma (P.map ((OrbitObj.isoFunctor α.symm).map f)))
          (pbDiv (tau hobj α.symm g⁻¹ (hαg_symm α g hαg) A') x)
      rw [pbDiv_comp, pbDiv_comp, tau_comp_sigma hobj hrep])
    (fun A => pbU (tau hobj α.symm g⁻¹ (hαg_symm α g hαg) A))
    (fun {A A'} f u => by
      change pbU (tau hobj α.symm g⁻¹ (hαg_symm α g hαg) A) (pbU (sigma (P.map f)) u) =
        pbU (sigma (P.map ((OrbitObj.isoFunctor α.symm).map f)))
          (pbU (tau hobj α.symm g⁻¹ (hαg_symm α g hαg) A') u)
      rw [pbU_comp, pbU_comp, tau_comp_sigma hobj hrep])
    (fun A u => (pbDiv_divG _ u).symm)
    (fun A x => by
      change pbDiv (sigma (P.map ((OrbitObj.isoUnitApp α A).hom)))
        (pbDiv (tau hobj α.symm g⁻¹ (hαg_symm α g hαg) _) (pbDiv (tau hobj α g hαg A) x)) = x
      exact pbDiv3_eq_self _ _ _ (fun y => by
        rw [sigma_apply_of_mem hobj hrep _
          (OrbitHom.rep_mem_of_mk_one (OrbitObj.isoUnitApp_mk α A 1))]
        simp [inv_apply_apply]) x)
    (fun A u => by
      change pbU (sigma (P.map ((OrbitObj.isoUnitApp α A).hom)))
        (pbU (tau hobj α.symm g⁻¹ (hαg_symm α g hαg) _) (pbU (tau hobj α g hαg A) u)) = u
      exact pbU3_eq_self _ _ _ (fun y => by
        rw [sigma_apply_of_mem hobj hrep _
          (OrbitHom.rep_mem_of_mk_one (OrbitObj.isoUnitApp_mk α A 1))]
        simp [inv_apply_apply]) u)
    (fun A x => by
      change pbDiv (sigma (P.map ((OrbitObj.isoUnitApp α.symm A).hom)))
        (pbDiv (tau hobj α g hαg _) (pbDiv (tau hobj α.symm g⁻¹ (hαg_symm α g hαg) A) x)) = x
      exact pbDiv3_eq_self _ _ _ (fun y => by
        rw [sigma_apply_of_mem hobj hrep _
          (OrbitHom.rep_mem_of_mk_one (OrbitObj.isoUnitApp_mk α.symm A 1))]
        exact algEquiv_apply_inv g (y : E)) x)
    (fun A u => by
      change pbU (sigma (P.map ((OrbitObj.isoUnitApp α.symm A).hom)))
        (pbU (tau hobj α g hαg _) (pbU (tau hobj α.symm g⁻¹ (hαg_symm α g hαg) A) u)) = u
      exact pbU3_eq_self _ _ _ (fun y => by
        rw [sigma_apply_of_mem hobj hrep _
          (OrbitHom.rep_mem_of_mk_one (OrbitObj.isoUnitApp_mk α.symm A 1))]
        exact algEquiv_apply_inv g (y : E)) u)

lemma liftIso_D_functor :
    (liftIso hobj hrep α g hαg).D.functor = OrbitObj.isoFunctor α := rfl

end Lift

end GalModel

end PrimeStrip

end Multiradial

end Iut
