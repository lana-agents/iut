/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.BlowUpHProj
import Iut.Multiradial.PrimeStrip.PivLevelCofinalModels
import Iut.Util.SkipPremiseIndex

/-!
# `RegularModelExists`, `ResolveIndeterminacy` without `ModelCode` (WP-RMV)

`RegularModelExists O R` and `ResolveIndeterminacy O R` (`PrimeStrip/PivLevelCofinalModels.lean`,
WP-PLC, WP-PMC2) quantify over tfg's `ModelCode O` (a pair `(m, I)`, `I` an ideal sheaf on
`projSpace O m`). This file restates them for arbitrary schemes `X` with an H-projective structure
morphism `s : X ⟶ Spec O` (`BlowUp.IsHProjOver`, [Stacks, Tag 01W8] with `𝐏ⁿ_O = Proj O[T₀, …, Tₙ]`,
see `PrimeStrip/BlowUpHProj.lean`), and **proves** that the restated forms are equivalent to the
originals (`regularModelExists_iff`, `resolveIndeterminacy_iff`). The proofs use the bridge
`BlowUp.exists_modelCode_of_isHProjOver` (every H-projective `O`-scheme is isomorphic over `Spec O`
to a `ModelCode` scheme) and the transport of good models along isomorphisms
(`IsGoodModelH.comp_iso`).

* `IsGoodModelH s j` is `IsGoodModel` with `c.toSpec` replaced by an arbitrary `s`:
  `IsGoodModel O R c j ↔ IsGoodModelH c.toSpec j` holds **by definition** (`Iff.rfl`).
* The transport along `e : X ≅ Y` over `Spec O` is proved. Regularity of stalks uses the stalk
  isomorphisms of `e`, the special fibres are homeomorphic (tfg's `specialFibreHomeomorph`), the
  dimension is a topological invariant, and open immersions and scheme-theoretically dominant
  morphisms are stable under composition with isomorphisms.

So `ModelCode` adds nothing to these two statements. What remains of their identification with the
sources is mathematical, not formal: that a good model in this sense is a regular proper model
(in the sense of [Stacks, Section 0C2R]) of the smooth projective curve compactifying `Spec B`.
That is discussed in `Plans/NonVacuity.md` §7.3, not formalised.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory AlgebraicGeometry TemperedFundamentalGroups BlowUp

universe u

variable {K : Type u} [Field K] {O : ValuationSubring K} {R : Type u} [CommRing R] [Algebra K R]

variable (O R) in
/-- **A good model in H-projective form**: `IsGoodModel` with the structure morphism `c.toSpec`
of a `ModelCode` replaced by an arbitrary `s : X ⟶ Spec O` (`j` over `Spec O`, `X` regular, `j` an
open immersion that is scheme-theoretically dominant, special fibre connected of dimension `≤ 1`).
-/
def IsGoodModelH {B : Type u} [CommRing B] [Algebra R B] {X : Scheme.{u}}
    (s : X ⟶ Spec (CommRingCat.of O)) (j : Spec (CommRingCat.of B) ⟶ X) : Prop :=
  j ≫ s = Spec.map (CommRingCat.ofHom (strMap O R B)) ∧
    (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) ∧
    IsOpenImmersion j ∧ IsSchemeTheoreticallyDominant j ∧
    ConnectedSpace (specialFibre s) ∧ topologicalKrullDim (specialFibre s) ≤ 1

/-- `IsGoodModel` is `IsGoodModelH` at `c.toSpec` (by definition). -/
lemma isGoodModel_iff {B : Type u} [CommRing B] [Algebra R B] (c : ModelCode O)
    (j : Spec (CommRingCat.of B) ⟶ c.scheme) : IsGoodModel O R c j ↔ IsGoodModelH O R c.toSpec j :=
  Iff.rfl

/-- **Regular stalks are transported along isomorphisms.** -/
lemma regular_of_iso {X Y : Scheme.{u}} (e : X ≅ Y)
    (h : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) :
    ∀ y : Y, IsRegularLocalRing (Y.presheaf.stalk y) := by
  intro y
  obtain ⟨x, rfl⟩ : ∃ x, e.hom x = y := ⟨e.inv y, by
    rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
    rfl⟩
  haveI := h x
  haveI : IsIso (e.hom.stalkMap x) := (isIso_iff_isIso_stalkMap e.hom).1 inferInstance |>.2 x
  exact IsRegularLocalRing.of_ringEquiv (asIso (e.hom.stalkMap x)).commRingCatIsoToRingEquiv.symm

/-- **Good models are transported along isomorphisms over `Spec O`** (proved). -/
lemma IsGoodModelH.comp_iso {B : Type u} [CommRing B] [Algebra R B] {X Y : Scheme.{u}}
    {s : X ⟶ Spec (CommRingCat.of O)} {t : Y ⟶ Spec (CommRingCat.of O)}
    {j : Spec (CommRingCat.of B) ⟶ X} (h : IsGoodModelH O R s j) (e : X ≅ Y)
    (he : e.hom ≫ t = s) : IsGoodModelH O R t (j ≫ e.hom) := by
  obtain ⟨hj, hreg, hoi, hsd, hc, hd⟩ := h
  let φ := specialFibreHomeomorph e he
  refine ⟨by rw [Category.assoc, he, hj], regular_of_iso e hreg, inferInstance, inferInstance,
    ?_, ?_⟩
  · haveI := hc
    exact φ.surjective.connectedSpace φ.continuous
  · rwa [← φ.isHomeomorph.topologicalKrullDim_eq]

/-! ### `RegularModelExists` -/

variable (O R) in
/-- **`RegularModelExists` in H-projective form**: every nontrivial connected finite étale
`R`-algebra `B` has a good model `(X, s, j)` with `s` H-projective and `dim X = 2`. -/
def RegularModelExistsH : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B] [Nontrivial B],
    (∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) →
    ∃ (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of O)) (j : Spec (CommRingCat.of B) ⟶ X),
      IsHProjOver O s ∧ IsGoodModelH O R s j ∧ topologicalKrullDim X = 2

/-- **`RegularModelExists ↔ RegularModelExistsH`** (proved; the bridge
`exists_modelCode_of_isHProjOver` and `IsGoodModelH.comp_iso`). -/
theorem regularModelExists_iff [IsDiscreteValuationRing O] :
    RegularModelExists O R ↔ RegularModelExistsH O R := by
  constructor
  · intro h B _ _ _ _ _ hidem
    obtain ⟨c, j, hg, hd⟩ := h B hidem
    exact ⟨c.scheme, c.toSpec, j, isHProjOver_toSpec c, hg, hd⟩
  · intro h B _ _ _ _ _ hidem
    obtain ⟨X, s, j, hs, hg, hd⟩ := h B hidem
    obtain ⟨c, e, he⟩ := exists_modelCode_of_isHProjOver hs
    refine ⟨c, j ≫ e.inv, hg.comp_iso e.symm (by rw [← he, Iso.symm_hom, e.inv_hom_id_assoc]), ?_⟩
    rwa [(Scheme.homeoOfIso e).isHomeomorph.topologicalKrullDim_eq]

/-! ### `ResolveIndeterminacy` -/

variable (O R) in
/-- **`ResolveIndeterminacy` in H-projective form**: if a finite étale `R`-algebra `B` has a good
model with H-projective structure morphism, then every model `(X₁, s₁, j₁)` of `B` with `s₁`
H-projective is dominated by such a good model `(X, s, j)`: `ψ : X ⟶ X₁` over `Spec O` with
`j ≫ ψ = j₁`. -/
def ResolveIndeterminacyH : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B],
    (∃ (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of O)) (j : Spec (CommRingCat.of B) ⟶ X),
      IsHProjOver O s ∧ IsGoodModelH O R s j) →
    ∀ (X₁ : Scheme.{u}) (s₁ : X₁ ⟶ Spec (CommRingCat.of O)) (j₁ : Spec (CommRingCat.of B) ⟶ X₁),
      IsHProjOver O s₁ → j₁ ≫ s₁ = Spec.map (CommRingCat.ofHom (strMap O R B)) →
      ∃ (X : Scheme.{u}) (s : X ⟶ Spec (CommRingCat.of O)) (j : Spec (CommRingCat.of B) ⟶ X),
        IsHProjOver O s ∧ IsGoodModelH O R s j ∧ ∃ ψ : X ⟶ X₁, ψ ≫ s₁ = s ∧ j ≫ ψ = j₁

/-- **`ResolveIndeterminacy ↔ ResolveIndeterminacyH`** (proved; the bridge
`exists_modelCode_of_isHProjOver` and `IsGoodModelH.comp_iso`). -/
theorem resolveIndeterminacy_iff [IsDiscreteValuationRing O] :
    ResolveIndeterminacy O R ↔ ResolveIndeterminacyH O R := by
  constructor
  · intro h B _ _ _ _ ⟨X₀, s₀, j₀, hs₀, hg₀⟩ X₁ s₁ j₁ hs₁ hj₁
    obtain ⟨c₀, e₀, he₀⟩ := exists_modelCode_of_isHProjOver hs₀
    obtain ⟨c₁, e₁, he₁⟩ := exists_modelCode_of_isHProjOver hs₁
    obtain ⟨c, j, hg, ψ, hψ, hjψ⟩ := h B
      ⟨c₀, j₀ ≫ e₀.inv, hg₀.comp_iso e₀.symm (by rw [← he₀, Iso.symm_hom, e₀.inv_hom_id_assoc])⟩
      c₁ (j₁ ≫ e₁.inv) (by rw [Category.assoc, ← he₁, e₁.inv_hom_id_assoc, hj₁])
    refine ⟨c.scheme, c.toSpec, j, isHProjOver_toSpec c, hg, ψ ≫ e₁.hom, ?_, ?_⟩
    · rw [Category.assoc, he₁, hψ]
    · rw [← Category.assoc, hjψ, Category.assoc, e₁.inv_hom_id, Category.comp_id]
  · intro h B _ _ _ _ ⟨c₀, j₀, hg₀⟩ c₁ j₁ hj₁
    obtain ⟨X, s, j, hs, hg, ψ, hψ, hjψ⟩ := h B ⟨c₀.scheme, c₀.toSpec, j₀, isHProjOver_toSpec c₀,
      hg₀⟩ c₁.scheme c₁.toSpec j₁ (isHProjOver_toSpec c₁) hj₁
    obtain ⟨c, e, he⟩ := exists_modelCode_of_isHProjOver hs
    refine ⟨c, j ≫ e.inv, hg.comp_iso e.symm (by rw [← he, Iso.symm_hom, e.inv_hom_id_assoc]),
      e.hom ≫ ψ, ?_, ?_⟩
    · rw [Category.assoc, hψ, he]
    · rw [Category.assoc, e.inv_hom_id_assoc, hjψ]

end PrimeStrip

end Multiradial

end Iut

skip_premise_index
