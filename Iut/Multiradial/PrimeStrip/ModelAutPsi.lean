/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.ModelAutRigid

/-!
# The automorphism of the rational functions induced by an automorphism over the identity

(MR30 Phase I, WP-H2c.) Let `h` be an automorphism of a model Frobenioid `Model Φ B divB`
([FrdI], Theorem 5.2), with `β : h.D ≅ id` on the base (`PrimeStrip/ModelAutRigid.lean`).
`ModelAutRigid.lean` reduces "`h` is 2-isomorphic to the identity" to `FixesRat h β` and
`FixesDiv h β`. This file packages the data that a proof of `FixesRat` works with:

* **`Model.mapUnit_pb_of_deg`**: `F^birat` on units is natural for every morphism of Frobenius
  degree `1` whose image also has degree `1`, not only for pre-steps (same proof as
  `Model.mapUnit_pb`).
* **`ModelAut.psi h β A : B(A) →+ B(A)`**: the automorphism of the rational functions,
  `ψ_A = (ε_X)^* ∘ F^birat` at `X = (A, 0)`.
  * **`psi_natural`**: it is natural in `A` for *all* morphisms of the base (through the
    degree-`1` morphisms `(A, 0) → (A', 0)`).
  * **`psi_injective`**: it is injective.
  * **`divB_psi`**: it is compatible with the divisor map: `Div(ψ_A b) = ρ_A(Div b)`, where
    `ρ_A = rho h β A` is the induced automorphism of `Φ^gp(A)`.
* **`fixesRat_of_psi`**: `ψ = id` implies `FixesRat h β`. The value of `F^birat` does not depend
  on the divisor `α` of the object `(A, α)` (`psiX_congr`).
* **`rhoEquiv`**: `ρ_A` as an additive automorphism that preserves the effective cone
  (`rhoEquiv_pos`).

Everything here is formal, and proved for an arbitrary model Frobenioid. The number-theoretic
input is in `Frobenioid/NFKummerRigid.lean` and `Frobenioid/ArithDivRigid.lean`.
-/

noncomputable section

namespace Iut

namespace Frobenioid

namespace Model

open CategoryTheory

universe w v u₁ u₂

section MapUnit

variable {D₁ : Type u₁} [Category.{v} D₁]
variable {Φ₁ : DivMonoid.{w} D₁} {B₁ : GrpOn.{w} D₁} {divB₁ : DivHom B₁ Φ₁.toGrpOn}
variable {D₂ : Type u₂} [Category.{v} D₂]
variable {Φ₂ : DivMonoid.{w} D₂} {B₂ : GrpOn.{w} D₂} {divB₂ : DivHom B₂ Φ₂.toGrpOn}
variable (F : Model Φ₁ B₁ divB₁ ⥤ Model Φ₂ B₂ divB₂) [F.IsEquivalence]
  (hpre : ∀ ⦃X Y : Model Φ₁ B₁ divB₁⦄ (φ : X ⟶ Y),
    IsPreStep (toElem Φ₁ B₁ divB₁) φ ↔ IsPreStep (toElem Φ₂ B₂ divB₂) (F.map φ))
  (hbe : ∀ ⦃X Y : Model Φ₁ B₁ divB₁⦄ (φ φ' : X ⟶ Y),
    φ.base = φ'.base ↔ (F.map φ).base = (F.map φ').base)

omit [F.IsEquivalence] in
include hbe in
/-- **Naturality of `F^birat` on units for morphisms of degree `1`**:
`F^birat((Base φ)^* c) = (Base F φ)^* F^birat(c)` if `φ` and `F φ` have Frobenius degree `1`. -/
lemma mapUnit_pb_of_deg {X Y : Model Φ₁ B₁ divB₁} (φ : X ⟶ Y) (hφ : φ.deg = 1)
    (hφ' : (F.map φ).deg = 1) (c : B₁.obj Y.base) :
    mapUnit F hpre (B₁.pb φ.base c) = B₂.pb (F.map φ).base (mapUnit F hpre c) := by
  have e := congrArg (biratFunctor F fun _ _ φ h => (hpre φ).1 h).map
    (toBirat_comp_birUnit φ hφ c)
  rw [Functor.map_comp, Functor.map_comp, biratFunctor_map_toBirat, map_birUnit' F hpre hbe,
    map_birUnit' F hpre hbe] at e
  have eu := congrArg BHom.u e
  change B₂.pb (F.map φ).base (mapUnit F hpre c) + ((1 : ℕ+) : ℕ) • (F.map φ).u =
    B₂.pb (𝟙 _) (F.map φ).u + ((F.map φ).deg : ℕ) • mapUnit F hpre (B₁.pb φ.base c) at eu
  rw [hφ', GrpOn.pb_id', PNat.one_coe, one_smul, one_smul, add_comm] at eu
  exact (add_left_cancel eu).symm

end MapUnit

end Model

end Frobenioid

namespace Multiradial

namespace PrimeStrip

open CategoryTheory Iut.Frobenioid

variable {D : Type} [Category.{0} D] {Φ : DivMonoid.{0} D} {B : GrpOn.{0} D}
  {divB : DivHom B Φ.toGrpOn}

namespace ModelAut

variable (h : (modelFrob Φ B divB).Iso (modelFrob Φ B divB))
  (β : h.D.functor ≅ 𝟭 (modelFrob Φ B divB).D)

/-- `ψ_X = (ε_X)^* ∘ F^birat` on `B(X_D)`. -/
def psiX (X : Model Φ B divB) (c : B.obj X.base) : B.obj X.base :=
  B.pb (eps h β X).hom (Model.mapUnit (autF h) (autF_hpre h β) c)

lemma psiX_add (X : Model Φ B divB) (c d : B.obj X.base) :
    psiX h β X (c + d) = psiX h β X c + psiX h β X d := by
  unfold psiX
  rw [Model.mapUnit_add (autF h) (autF_hpre h β) (autF_hbe h β), map_add]

/-- `ψ` is natural for morphisms of degree `1`. -/
lemma psiX_pb {X Y : Model Φ B divB} (φ : X ⟶ Y) (hφ : φ.deg = 1) (c : B.obj Y.base) :
    psiX h β X (B.pb φ.base c) = B.pb φ.base (psiX h β Y c) := by
  unfold psiX
  rw [Model.mapUnit_pb_of_deg (autF h) (autF_hpre h β) (autF_hbe h β) φ hφ
    ((autF_map_deg h φ).trans hφ), autF_map_base h β φ, ← GrpOn.pb_comp', ← GrpOn.pb_comp']
  have e := (eps h β X).hom_inv_id_assoc (φ.base ≫ (eps h β Y).hom)
  erw [e]

/-- `ψ_X` does not depend on the divisor of `X`: compare `(A, α)`, `(A, α')` with `(A, γ)`,
`γ ≥ α, α'`, through degree-`1` morphisms over the identity. -/
lemma psiX_congr (A : D) (α α' : Φ.obj A) :
    psiX h β ⟨A, α⟩ = psiX h β ⟨A, α'⟩ := by
  have hle : ∀ (a g : Φ.obj A), g - a ∈ Φ.pos A →
      psiX h β ⟨A, a⟩ = psiX h β (⟨A, g⟩ : Model Φ B divB) := by
    intro a g hg
    funext c
    let φ : (⟨A, a⟩ : Model Φ B divB) ⟶ ⟨A, g⟩ := Model.mk1 (𝟙 A) (g - a) hg 0 (by
      change a + (g - a) = Φ.pb (𝟙 A) g + divB.app A 0
      rw [GrpOn.pb_id', map_zero]
      abel)
    have := psiX_pb h β φ rfl c
    simp only [φ, Model.mk1_base, GrpOn.pb_id'] at this
    exact this
  obtain ⟨p, hp, q, hq, rfl⟩ := Φ.generating α
  obtain ⟨p', hp', q', hq', rfl⟩ := Φ.generating α'
  rw [hle (p - q) (p + p') (by
      rw [show p + p' - (p - q) = p' + q by abel]; exact (Φ.pos A).add_mem hp' hq),
    hle (p' - q') (p + p') (by
      rw [show p + p' - (p' - q') = p + q' by abel]; exact (Φ.pos A).add_mem hp hq')]

/-- **The automorphism `ψ_A` of the rational functions `B(A)`** induced by `h` through `β`:
`ψ_A = (ε_X)^* ∘ F^birat` at `X = (A, 0)`. -/
def psi (A : D) : B.obj A →+ B.obj A :=
  AddMonoidHom.mk' (psiX h β ⟨A, 0⟩) (psiX_add h β (⟨A, 0⟩ : Model Φ B divB))

lemma psi_apply (A : D) (c : B.obj A) : psi h β A c = psiX h β ⟨A, 0⟩ c := rfl

/-- **`ψ` is natural** for all morphisms `f : A ⟶ A'` of the base. -/
lemma psi_natural {A A' : D} (f : A ⟶ A') (c : B.obj A') :
    psi h β A (B.pb f c) = B.pb f (psi h β A' c) := by
  let φ : (⟨A, 0⟩ : Model Φ B divB) ⟶ ⟨A', 0⟩ := Model.mk1 f 0 (Φ.pos A).zero_mem 0 (by
    change (0 : Φ.obj A) + 0 = Φ.pb f 0 + divB.app A 0
    simp)
  exact psiX_pb h β φ rfl c

/-- **`ψ` is injective.** -/
lemma psi_injective (A : D) : Function.Injective (psi h β A) := fun _ _ hcd =>
  Model.mapUnit_injective (autF h) (autF_hpre h β) (autF_hbe h β) _
    (B.pb_injective _ hcd)

/-- **`ψ` is compatible with the divisor map**: `Div(ψ_A b) = ρ_A(Div b)`. Proof as in
`fixesDiv_divB`, without assuming `FixesRat`. -/
lemma divB_psi (A : D) (b : B.obj A) :
    divB.app A (psi h β A b) = rho h β A (divB.app A b) := by
  obtain ⟨p, hp, q, hq, hpq⟩ := Φ.generating (divB.app A b)
  let X : Model Φ B divB := ⟨A, 0⟩
  let Y : Model Φ B divB := ⟨A, q⟩
  let s : X ⟶ Y := Model.mk1 (𝟙 A) p hp b (by
    change (0 : Φ.obj A) + p = Φ.pb (𝟙 A) q + divB.app A b
    rw [GrpOn.pb_id', hpq]; abel)
  let t : X ⟶ Y := Model.mk1 (𝟙 A) q hq 0 (by
    change (0 : Φ.obj A) + q = Φ.pb (𝟙 A) q + divB.app A 0
    rw [GrpOn.pb_id', map_zero]; abel)
  have hs : IsPreStep (Model.toElem Φ B divB) s := ⟨rfl, inferInstanceAs (IsIso (𝟙 A))⟩
  have ht : IsPreStep (Model.toElem Φ B divB) t := ⟨rfl, inferInstanceAs (IsIso (𝟙 A))⟩
  have hu := Model.mapUnit_u_sub (autF h) (autF_hpre h β) (autF_hbe h β) hs ht rfl
  have hb : ((autF h).map s).base = ((autF h).map t).base := by
    rw [autF_map_base h β s, autF_map_base h β t]; rfl
  have r1 := ((autF h).map s).rel
  have r2 := ((autF h).map t).rel
  rw [autF_map_deg, autF_map_div, hb] at r1
  rw [autF_map_deg, autF_map_div] at r2
  change ((1 : ℕ+) : ℕ) • _ + Φ.pb (cP h X).base (h.phi A p) = _ + _ at r1
  change ((1 : ℕ+) : ℕ) • _ + Φ.pb (cP h X).base (h.phi A q) = _ + _ at r2
  have e1 : Φ.pb (cP h X).base (h.phi A (divB.app A b)) =
      divB.app _ (((autF h).map s).u - ((autF h).map t).u) := by
    have k1 : h.phi A (p - q) = h.phi A p - h.phi A q := map_sub _ _ _
    have k2 : Φ.pb (cP h X).base (h.phi A p - h.phi A q) =
        Φ.pb (cP h X).base (h.phi A p) - Φ.pb (cP h X).base (h.phi A q) := map_sub _ _ _
    have k3 : divB.app ((autF h).obj X).base (((autF h).map s).u - ((autF h).map t).u) =
        divB.app ((autF h).obj X).base ((autF h).map s).u -
          divB.app ((autF h).obj X).base ((autF h).map t).u := map_sub _ _ _
    rw [hpq, k1, k2, k3]
    exact (add_sub_add_left_eq_sub _ _ _).symm.trans
      ((congrArg₂ (· - ·) r1 r2).trans (add_sub_add_left_eq_sub _ _ _))
  have e2 : ((autF h).map s).u - ((autF h).map t).u =
      Model.mapUnit (autF h) (autF_hpre h β) b := by
    rw [← hu]
    change Model.mapUnit (autF h) (autF_hpre h β) (b - 0) = _
    rw [sub_zero]
  rw [e2] at e1
  rw [psi_apply, psiX, divB.natural, ← e1, rho_apply]
  have i2 : (eps h β X).inv ≫ (eps h β X).hom = 𝟙 _ := (eps h β X).inv_hom_id
  have i3 : β.hom.app A ≫ β.inv.app A = 𝟙 _ := β.hom_inv_id_app A
  have L : ∀ z, Φ.pb (eps h β X).inv (Φ.pb (eps h β X).hom z) = z := fun z => by
    erw [← Φ.pb_comp, i2, Φ.pb_id]
  have R : ∀ w, Φ.pb (eps h β X).inv (Φ.pb (β.inv.app A) w) = Φ.pb (cP h X).base w := fun w => by
    erw [eps_inv, Φ.pb_comp, ← Φ.pb_comp (β.hom.app A), i3, Φ.pb_id]
    rfl
  exact Φ.pb_injective _ ((L _).trans (R _).symm)

/-- **`ψ = id` gives `FixesRat`.** -/
lemma fixesRat_of_psi (hψ : ∀ (A : D) (c : B.obj A), psi h β A c = c) : FixesRat h β := by
  intro X x
  have e : psiX h β X x = x := by
    obtain ⟨A, α⟩ := X
    rw [psiX_congr h β A α 0]
    exact hψ A x
  unfold psiX at e
  have := congrArg (B.pb (eps h β X).inv) e
  rw [← GrpOn.pb_comp', Iso.inv_hom_id, GrpOn.pb_id'] at this
  exact this

/-- **`ρ_A` as an additive automorphism of `Φ^gp(A)`.** -/
def rhoEquiv (A : D) : Φ.obj A ≃+ Φ.obj A where
  toFun := rho h β A
  invFun x := (h.phi A).symm (Φ.pb (β.hom.app A) x)
  left_inv x := by
    have hi : β.hom.app A ≫ β.inv.app A = 𝟙 _ := β.hom_inv_id_app A
    simp only [rho_apply, ← GrpOn.pb_comp']
    erw [hi, GrpOn.pb_id', AddEquiv.symm_apply_apply]
  right_inv x := by
    have hi : β.inv.app A ≫ β.hom.app A = 𝟙 _ := β.inv_hom_id_app A
    simp only [rho_apply, AddEquiv.apply_symm_apply, ← GrpOn.pb_comp']
    erw [hi, GrpOn.pb_id']
  map_add' x y := map_add (rho h β A) x y

@[simp] lemma rhoEquiv_apply (A : D) (x : Φ.obj A) : rhoEquiv h β A x = rho h β A x := rfl

/-- `ρ_A` identifies the effective cones. -/
lemma rhoEquiv_pos (A : D) (x : Φ.obj A) : x ∈ Φ.pos A ↔ rhoEquiv h β A x ∈ Φ.pos A := by
  rw [rhoEquiv_apply, rho_apply]
  refine (h.phi_pos A x).trans ⟨fun hx => Φ.pb_mem _ hx, fun hx => ?_⟩
  have := Φ.pb_mem (β.hom.app A) hx
  have hi : β.hom.app A ≫ β.inv.app A = 𝟙 _ := β.hom_inv_id_app A
  rw [← GrpOn.pb_comp'] at this
  erw [hi, GrpOn.pb_id'] at this
  exact this

end ModelAut

end PrimeStrip

end Multiradial

end Iut
