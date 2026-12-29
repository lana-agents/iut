/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.Andre.TateNatural
import TemperedFundamentalGroups.Andre.TateObject
import TemperedFundamentalGroups.Tempered.BaseChange
import Iut.EtaleTheta.TemperedTransport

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

universe u w

open CategoryTheory AlgebraicGeometry Pi1.Orbifold


namespace Pi1.Orbifold.FibreAut

open TemperedFundamentalGroups.FibreAut

variable {C : Type*} [Category C] {C' : Type*} [Category C'] {F : C ⥤ Type w} {F' : C' ⥤ Type w}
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
  change y₁ = F.map (G.map (𝟙 c')) y₁
  rw [G.map_id, F.map_id]
  rfl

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
  change deckCharacterFun c' δ' x₀' h' _ = _
  refine deckCharacterFun_eq c' δ' x₀' h' ?_
  let y : F.obj (G.obj c') := e.inv.app c' x₀'
  have key : γ.app (G.obj c') y = F.map (G.map (δ' d).hom) y := by
    apply injective_map_of_deck G e h' h m hm
    rw [← app_naturality, hall]
    change F.map (δ d).hom (F.map m y) = _
    rw [← Functor.map_comp_apply, ← hm, Functor.map_comp_apply]
  rw [restrict_app]
  change _ = e.hom.app c' (γ.app (G.obj c') y)
  rw [key, show F.map (G.map (δ' d).hom) y = (G ⋙ F).map (δ' d).hom y from rfl,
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
    simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply K R R'] at h ⊢
    exact h

variable (μ : OrbMap R A R' A') [IsReduced R] [IsReduced R'] (D : Data O R)

/-- The map of levels `(R, 1) ×_R R' ⟶ (R', 1)`: the structure map `R' → R' ⊗_R R`. -/
def bcLevelHom : (unitLevel R A).baseChange μ ⟶ unitLevel R' A' where
  f := (Algebra.ofId R' _).comp (unitEquiv R').toAlgHom
  r := 1
  r_a g := Subsingleton.elim _ _
  f_σ g y := by
    change (Algebra.ofId R' _) ((unitEquiv R') y) =
      g.1.σ (algebraMap R' _ ((unitEquiv R') y))
    rw [g.1.map_algebraMap, Subsingleton.elim g.1.a 1,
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

omit [IsScalarTower K R R'] in
lemma toModel_congr' {T : Type u} [CommRing T] [IsReduced T] (π b₄ b₆ : O) {φ φ' : O →+* T}
    {x x' y y' : T} (hφ : φ = φ') (hx : x = x') (hy : y = y')
    (heq : y ^ 2 + x * y = x ^ 3 + φ (π ^ 2 * b₄) * x + φ (π ^ 2 * b₆)) (hπ : IsUnit (φ π))
    (heq' : y' ^ 2 + x' * y' = x' ^ 3 + φ' (π ^ 2 * b₄) * x' + φ' (π ^ 2 * b₆))
    (hπ' : IsUnit (φ' π)) :
    TateModel.toModel π b₄ b₆ φ heq hπ = TateModel.toModel π b₄ b₆ φ' heq' hπ' := by
  subst hφ hx hy
  rfl

omit [IsScalarTower K R R'] in
/-- `Spec g₁ ≫ j(x₁, y₁) = Spec g₂ ≫ j(x₂, y₂)` when the points agree after `g₁`, `g₂`
(`TateModel.SpecMap_toModel` on both sides). -/
lemma specMap_toModel_eq {T T₁ T₂ : Type u} [CommRing T] [CommRing T₁] [CommRing T₂]
    [IsReduced T] [IsReduced T₁] [IsReduced T₂] (π b₄ b₆ : O) (g₁ : T₁ →+* T) (g₂ : T₂ →+* T)
    (φ₁ : O →+* T₁) (φ₂ : O →+* T₂) {x₁ y₁ : T₁} {x₂ y₂ : T₂}
    (heq₁ : y₁ ^ 2 + x₁ * y₁ = x₁ ^ 3 + φ₁ (π ^ 2 * b₄) * x₁ + φ₁ (π ^ 2 * b₆))
    (hπ₁ : IsUnit (φ₁ π))
    (heq₂ : y₂ ^ 2 + x₂ * y₂ = x₂ ^ 3 + φ₂ (π ^ 2 * b₄) * x₂ + φ₂ (π ^ 2 * b₆))
    (hπ₂ : IsUnit (φ₂ π)) (hφ : g₁.comp φ₁ = g₂.comp φ₂) (hx : g₁ x₁ = g₂ x₂)
    (hy : g₁ y₁ = g₂ y₂) :
    Spec.map (CommRingCat.ofHom g₁) ≫ TateModel.toModel π b₄ b₆ φ₁ heq₁ hπ₁ =
      Spec.map (CommRingCat.ofHom g₂) ≫ TateModel.toModel π b₄ b₆ φ₂ heq₂ hπ₂ := by
  have e₁ : g₁ y₁ ^ 2 + g₁ x₁ * g₁ y₁ = g₁ x₁ ^ 3 + (g₁.comp φ₁) (π ^ 2 * b₄) * g₁ x₁ +
      (g₁.comp φ₁) (π ^ 2 * b₆) := by
    simpa only [map_add, map_mul, map_pow, RingHom.comp_apply] using congrArg g₁ heq₁
  have e₂ : g₂ y₂ ^ 2 + g₂ x₂ * g₂ y₂ = g₂ x₂ ^ 3 + (g₂.comp φ₂) (π ^ 2 * b₄) * g₂ x₂ +
      (g₂.comp φ₂) (π ^ 2 * b₆) := by
    simpa only [map_add, map_mul, map_pow, RingHom.comp_apply] using congrArg g₂ heq₂
  rw [TateModel.SpecMap_toModel π b₄ b₆ φ₁ x₁ y₁ g₁ heq₁ hπ₁ e₁ (hπ₁.map g₁),
    TateModel.SpecMap_toModel π b₄ b₆ φ₂ x₂ y₂ g₂ heq₂ hπ₂ e₂ (hπ₂.map g₂)]
  exact toModel_congr' π b₄ b₆ hφ hx hy _ _ _ _

/-- The maps to the model agree: `Spec(R' ⊗_R R) → Spec R → 𝒯` is `Spec(R' ⊗_R R) → Spec R' → 𝒯`. -/
lemma bc_j_eq : Spec.map (CommRingCat.ofHom ((unitLevel R A).bcι μ)) ≫ (level (A := A) D).j =
    Spec.map (CommRingCat.ofHom ((bcLevelHom μ).f : (unitLevel R' A').B →+* _)) ≫
      (level (A := A') (D.map R')).j := by
  have hφ : ((unitLevel R A).bcι μ).comp (levelStructureMap O R A (unitLevel R A)) =
      ((bcLevelHom μ).f : (unitLevel R' A').B →+* _).comp
        (levelStructureMap O R' A' (unitLevel R' A')) := by
    ext o
    rw [RingHom.comp_apply, RingHom.comp_apply, FiniteLevel.bcι_levelStructureMap]
    exact ((bcLevelHom μ).f.commutes _).symm
  have hx : (unitLevel R A).bcι μ (algebraMap R (unitLevel R A).B D.x) =
      ((bcLevelHom μ).f : (unitLevel R' A').B →+* _)
        (algebraMap R' (unitLevel R' A').B (algebraMap R R' D.x)) :=
    (FiniteLevel.bcι_algebraMap μ _ _).trans ((bcLevelHom μ).f.commutes _).symm
  have hy : (unitLevel R A).bcι μ (algebraMap R (unitLevel R A).B D.y) =
      ((bcLevelHom μ).f : (unitLevel R' A').B →+* _)
        (algebraMap R' (unitLevel R' A').B (algebraMap R R' D.y)) :=
    (FiniteLevel.bcι_algebraMap μ _ _).trans ((bcLevelHom μ).f.commutes _).symm
  exact specMap_toModel_eq D.π D.b₄ D.b₆ _ _ _ _ D.equation_B D.isUnit_π
    (D.map R').equation_B (D.map R').isUnit_π hφ hx hy

/-- **`(X₀ D) ×_R R' ⟶ X₀ (D.map R')`**: on levels `bcLevelHom`, the identity on the model and
on the covering space of its special fibre. -/
def bcToX₀ : (X₀ (A := A) D).baseChange μ ⟶ X₀ (A := A') (D.map R') where
  φ := bcLevelHom μ
  ψ := 𝟙 _
  ψ_toSpec := Category.id_comp _
  j_ψ := by
    change (Spec.map (CommRingCat.ofHom ((unitLevel R A).bcι μ)) ≫ (level (A := A) D).j) ≫
      𝟙 (TateModel.model D.π D.b₄ D.b₆).scheme = _
    exact (Category.comp_id _).trans (bc_j_eq μ D)
  h := id
  continuous_h := continuous_id
  fst_h _ := rfl
  h_act _ _ := rfl

/-- **`bcToX₀` is compatible with the deck actions** (both are the deck transformations of the
same covering space of the same special fibre). -/
lemma bcToX₀_deck (d : Multiplicative ℤ) :
    (TempObj.bcFunctor μ).map (deck (A := A) D d).hom ≫ bcToX₀ μ D =
      bcToX₀ μ D ≫ (deck (A := A') (D.map R') d).hom := by
  refine TempObj.Hom.ext ?_ rfl (funext fun x => rfl)
  change FiniteLevel.bcMap μ (𝟙 _) ≫ bcLevelHom μ = bcLevelHom μ ≫ 𝟙 _
  rw [show FiniteLevel.bcMap μ (𝟙 (unitLevel R A)) = 𝟙 _ from
    (FiniteLevel.bcFunctor μ).map_id _]
  rfl

variable {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  [Algebra R' Ω] [IsScalarTower K R' Ω] [IsScalarTower R R' Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

/-- **Naturality of the graph character**: for a map of curves `μ : Spec R' → Spec R` (trivial
groups) and Tate data `D` on `R`, `χ_D ∘ temperedPi1Map μ = χ_{D.map R'}`. -/
theorem character_temperedPi1Map (γ : temperedPi1 O R' A' V hV) :
    character (A := A) D V hV (temperedPi1Map μ V hV γ) =
      character (A := A') (D.map R') V hV γ :=
  Pi1.Orbifold.FibreAut.deckCharacter_restrict (TempObj.bcFunctor μ)
    (TempObj.bcFibreIso μ V hV) _ _ _ _ (bcToX₀ μ D) (bcToX₀_deck μ D) γ


end

section Point

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] [IsReduced R] {A : Type u} [Group A]
  [MulSemiringAction A R] [Subsingleton A]
  {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K Ω'] [Algebra R Ω] [Algebra R Ω']
  [IsScalarTower K R Ω] [IsScalarTower K R Ω']
  (σ : Ω ≃ₐ[R] Ω') {V : ValuationSubring Ω} {V' : ValuationSubring Ω'}
  (hσ : ∀ x, σ x ∈ V' ↔ x ∈ V) (hV : V.comap (algebraMap K Ω) = O) (D : Data O R)

/-- **The graph character does not see the change of geometric point**:
`χ_D ∘ temperedPi1PointEquiv σ = χ_D`. -/
theorem character_temperedPi1PointEquiv (γ : temperedPi1 O R A V hV) :
    character (A := A) D V' (comap_eq_point σ hσ hV)
        (temperedPi1PointEquiv O R A σ hσ hV γ) = character (A := A) D V hV γ :=
  Pi1.Orbifold.FibreAut.deckCharacter_restrict (𝟭 _)
    (Functor.leftUnitor _ ≪≫ pointFibreIso O R A σ hσ hV) _ _ _ _ (𝟙 _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) γ

end Point

end TemperedFundamentalGroups.TateObject
