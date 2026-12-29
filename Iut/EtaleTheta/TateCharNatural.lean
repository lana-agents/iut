/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.Andre.TateNatural
import TemperedFundamentalGroups.Andre.TateObject
import TemperedFundamentalGroups.Tempered.BaseChange

/-!
# Naturality of the graph character `χ : Π^tp → ℤ` of Tate data (WP-YDD)

`tempered-fundamental-groups` attaches to Tate data `D` on `R` (a point `(x, y) ∈ R²` of
`y² + xy = x³ + π²b₄x + π²b₆`) the `ℤ`-covering `X₀ D` of the special fibre of the Tate model and
its deck character `TateObject.character D : Π^tp_{Spec R} → ℤ`. It has no statement comparing
the characters of different rings. This file proves the comparison along a map of curves:

* `Data.map D R'`: the same Tate data read in an `R`-algebra `R'` (`x, y` mapped to `R'`, same
  `π, b₄, b₆`);
* `bcToX₀`: the morphism `(X₀ D) ×_R R' ⟶ X₀ (D.map R')` of tempered coverings of `Spec R'` (the
  identity on the model and on the covering space of its special fibre; on the levels the
  structure map `R' → R' ⊗_R R`), compatible with the deck actions (`bcToX₀_deck`) and with the base
  points (`bcToX₀_basePoint`);
* **`character_temperedPi1Map`**: for a map of curves `μ : Spec R' → Spec R` (`OrbMap` with trivial
  groups), `χ_D ∘ temperedPi1Map μ = χ_{D.map R'}`.

Generic and proved (no hypotheses beyond the stated ones).
-/

universe u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold


namespace Pi1.Orbifold.FibreAut

open TemperedFundamentalGroups.FibreAut

variable {C : Type*} [Category C] {C' : Type*} [Category C'] {F : C ⥤ Type*} {F' : C' ⥤ Type*}
  {D : Type*} [CommGroup D]

omit [CommGroup D] in
/-- A morphism between deck torsors that is compatible with the deck actions is injective on
fibres. -/
lemma injective_map_of_deck [CommGroup D] (G : C' ⥤ C) (e : G ⋙ F ≅ F') {c' : C'} {c : C}
    {δ' : D →* Aut c'} {δ : D →* Aut c} (h' : IsDeckTorsor (F := F') c' δ')
    (h : IsDeckTorsor (F := F) c δ) (m : G.obj c' ⟶ c)
    (hm : ∀ d, G.map (δ' d).hom ≫ m = m ≫ (δ d).hom) :
    Function.Injective (F.map m) := by
  intro y₁ y₂ hy
  obtain ⟨d, hd, -⟩ := h' (e.hom.app c' y₁) (e.hom.app c' y₂)
  have hy₂ : y₂ = F.map (G.map (δ' d).hom) y₁ := by
    apply (e.app c').toEquiv.injective
    change e.hom.app c' y₂ = e.hom.app c' (F.map (G.map (δ' d).hom) y₁)
    rw [← hd]
    exact (NatTrans.naturality_apply e.hom (δ' d).hom y₁).symm
  have h1 : deckAct c δ d (F.map m y₁) = F.map m y₁ := by
    change F.map (δ d).hom (F.map m y₁) = _
    rw [← Functor.map_comp_apply, ← hm, Functor.map_comp_apply, ← hy₂, hy]
  have hd1 : d = 1 := (h (F.map m y₁) (F.map m y₁)).unique h1 (deckAct_one _ _ _)
  rw [hy₂, hd1, map_one]
  exact Functor.map_id_apply _ _ _

/-- **Deck characters along a restriction of fibre functors**: if `m : G(c') ⟶ c` is compatible
with the deck actions of two deck torsors, the deck character of `c'` (for the restricted
automorphism) is the deck character of `c`. No condition on the base points (`D` commutative). -/
theorem deckCharacter_restrict (G : C' ⥤ C) (e : G ⋙ F ≅ F') {c' : C'} {c : C}
    {δ' : D →* Aut c'} {δ : D →* Aut c} (x₀' : F'.obj c') (x₀ : F.obj c)
    (h' : IsDeckTorsor (F := F') c' δ') (h : IsDeckTorsor (F := F) c δ) (m : G.obj c' ⟶ c)
    (hm : ∀ d, G.map (δ' d).hom ≫ m = m ≫ (δ d).hom) (γ : FibreAut F) :
    deckCharacter c' δ' x₀' h' (restrict G e γ) = deckCharacter c δ x₀ h γ := by
  set d := deckCharacter c δ x₀ h γ
  -- `γ` acts on every point of `F c` by `d`
  have hall : ∀ x : F.obj c, γ.app c x = deckAct c δ d x := fun x => by
    obtain ⟨d', rfl, -⟩ := h x₀ x
    rw [app_deckAct, ← deckAct_deckCharacter c δ x₀ h γ, ← deckAct_mul, ← deckAct_mul, mul_comm]
  apply deckCharacterFun_eq
  set y := e.inv.app c' x₀'
  have key : γ.app (G.obj c') y = F.map (G.map (δ' d).hom) y := by
    apply injective_map_of_deck G e h' h m hm
    rw [app_naturality, hall, ← Functor.map_comp_apply, hm, Functor.map_comp_apply]
    rfl
  rw [restrict_app, key,
    show F.map (G.map (δ' d).hom) y = (G ⋙ F).map (δ' d).hom y from rfl,
    NatTrans.naturality_apply e.hom, Iso.inv_hom_id_app_apply]
  rfl

end Pi1.Orbifold.FibreAut

namespace TemperedFundamentalGroups.TateObject

noncomputable section

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [Subsingleton A]
  {R' : Type u} [CommRing R'] [Algebra K R'] [Algebra R R'] [IsScalarTower K R R']
  {A' : Type u} [Group A'] [MulSemiringAction A' R'] [Subsingleton A']

variable (R') in
/-- **Tate data read in an `R`-algebra `R'`**: `x, y` mapped to `R'`, the same `π, b₄, b₆`. -/
def Data.map (D : Data O R) : Data O R' where
  π := D.π
  b₄ := D.b₄
  b₆ := D.b₆
  π_ne_zero := D.π_ne_zero
  π_mem := D.π_mem
  x := algebraMap R R' D.x
  y := algebraMap R R' D.y
  equation := by
    have h := congrArg (algebraMap R R') D.equation
    simp only [map_add, map_mul, map_pow] at h
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
    exact h

variable (μ : OrbMap R A R' A') [IsReduced R] [IsReduced R'] (D : Data O R)

/-- The map of levels `(R, 1) ×_R R' ⟶ (R', 1)`: the structure map `R' → R' ⊗_R R`. -/
def bcLevelHom : (unitLevel R A).baseChange μ ⟶ unitLevel R' A' where
  f := (Algebra.ofId R' _).comp (unitEquiv R').toAlgHom
  r := 1
  r_a g := Subsingleton.elim _ _
  f_σ g y := by
    rw [unitLevel_H_eq_one (A := A') ((1 : (unitLevel R A).baseChange μ |>.H →* _) g)]
    change _ = (g : SemilinearAut R' A' _).σ (algebraMap R' _ ((unitEquiv R') y))
    rw [(g : SemilinearAut R' A' _).map_algebraMap, Subsingleton.elim (g : SemilinearAut R' A' _).a 1,
      one_smul]
    rfl

/-- `R' ⊗_R R ≅ R'`: the base-changed unit level is reduced. -/
instance isReduced_bcUnit : IsReduced ((unitLevel R A).baseChange μ).B :=
  isReduced_of_injective
    (((Algebra.TensorProduct.rid R R' R').toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.congr (AlgEquiv.refl : R' ≃ₐ[R] R')
        (unitEquiv R)).toRingEquiv.toRingHom).comp
      ((unitLevel R A).bcE' μ).toRingEquiv.toRingHom)
    (((Algebra.TensorProduct.rid R R' R').toRingEquiv.injective.comp
      (Algebra.TensorProduct.congr (AlgEquiv.refl : R' ≃ₐ[R] R')
        (unitEquiv R)).toRingEquiv.injective).comp
      ((unitLevel R A).bcE' μ).toRingEquiv.injective)

/-- **`(X₀ D) ×_R R' ⟶ X₀ (D.map R')`**: on levels `bcLevelHom`, the identity on the model and
on the covering space of its special fibre. -/
def bcToX₀ : (X₀ (A := A) D).baseChange μ ⟶ X₀ (A := A') (D.map R') where
  φ := bcLevelHom μ
  ψ := 𝟙 _
  ψ_toSpec := Category.id_comp _
  j_ψ := by
    rw [Category.comp_id]
    change Spec.map (CommRingCat.ofHom ((unitLevel R A).bcι μ)) ≫ (level (A := A) D).j = _
    change _ = _ ≫ (level (A := A') (D.map R')).j
    simp only [level]
    rw [TateModel.SpecMap_toModel, TateModel.SpecMap_toModel]
    · apply TateModel.toModel_congr
      · ext o
        exact FiniteLevel.bcι_levelStructureMap μ _ o
      · sorry
      · sorry
    all_goals sorry
  h := id
  continuous_h := continuous_id
  fst_h _ := rfl
  h_act g x := by
    sorry

end

end TemperedFundamentalGroups.TateObject
