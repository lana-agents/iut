/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.BlowUpPoint
import Iut.Util.SkipPremiseIndex

/-!
# `PointBlowUpModel` from a statement about H-projective schemes (WP-RMV)

`BlowUp.PointBlowUpModel` (`PrimeStrip/BlowUpPoint.lean`, WP-PMC2) is stated for tfg's
`ModelCode O` (a pair `(m, I)` of an integer and an ideal sheaf `I` on `projSpace O m =
Proj O[x₀, …, x_m]`), not for the schemes of the sources. This file removes that formal gap.

**Definition.** `IsHProjOver O s` for `s : X ⟶ Spec O`: there are `n` and a closed immersion
`X ⟶ projSpace O n` over `Spec O`. This is [Stacks, Tag 01W8] (Definition 29.44.1 (2)): "We say
`f` is H-projective if there exists an integer `n` and a closed immersion `X → 𝐏ⁿ_S` over `S`",
for `S = Spec O`, with `𝐏ⁿ_O` read as `Proj O[T₀, …, Tₙ]`. [Stacks, Tag 01NF] (Definition 27.13.2)
defines `𝐏ⁿ_O` as the base change of `𝐏ⁿ_𝐙 = Proj(𝐙[T₀, …, Tₙ])` to `Spec O`; the isomorphism of
that base change with `Proj O[T₀, …, Tₙ]` over `Spec O` (standard: [Stacks, Section 01ND], "Via
Lemma 27.16.10 we can identify `𝐏ⁿ_S` with a relative Proj of the graded `𝒪_S`-algebra
`𝒪_S[T₀, …, Tₙ]`") is **not formalised** (Mathlib has no base change of `Proj`). So the reading
of `𝐏ⁿ_O` as `Proj O[T₀, …, Tₙ]` is a formalisation choice, the same one tfg makes for
`ModelCode`.

**Proved bridges.**

* `isHProjOver_toSpec`, `exists_modelCode_of_isHProjOver`: an `O`-scheme is (isomorphic over
  `Spec O` to) the scheme of a `ModelCode O` **iff** it is H-projective over `Spec O` in the sense
  above. The `ModelCode` of a closed immersion `i` is `(n, ker i)`; the isomorphism is Mathlib's
  `i.toImage`, an isomorphism for closed immersions. So `ModelCode` adds nothing to the notion of
  an H-projective `O`-scheme up to isomorphism.
* `IsBlowUpAlong.iso_comp`: a blow-up (`IsBlowUpAlong`, final object as in [Stacks, Tag 0806])
  composed with an isomorphism of its source is a blow-up, for a quasi-compact centre. The proof
  transports the effective Cartier condition along the isomorphism
  (`isEffCartier_of_isPullback_isIso`, via Mathlib's `ker_ideal_of_isPullback_of_isOpenImmersion`).

**The named statement.** `PointBlowUpHProj` (published, **not verbatim**; sources below): for a
Noetherian ring `O`, a Noetherian scheme `X` H-projective over `Spec O` and a closed point `x`,
there is a blowing up `b : X' ⟶ X` at `x` (`IsBlowUpAt`) with `X'` H-projective over `Spec O`
(via `b ≫ s`). It mentions no `ModelCode`. **Proved:** `PointBlowUpHProj ↔ PointBlowUpModel`
(`pointBlowUpModel_of_hProj`, `pointBlowUpHProj_of_model`). So replacing the input
`PointBlowUpModel` by `PointBlowUpHProj` changes neither its strength nor its content: it only
states it in the terms of the sources.

Sources of `PointBlowUpHProj` (quoted from the Stacks project, fetched 2027-01-01). Each step is a
verbatim published statement; only their assembly is ours:

1. existence and universal property of the blowing up: [Stacks, Tag 01OG] (Definition 31.33.1:
   "the morphism `b : Proj_X(⊕_{n ≥ 0} 𝓘ⁿ) → X`") and [Stacks, Tag 0806] (Lemma 31.33.5, quoted in
   `BlowUpPoint.lean`), so `b` satisfies `IsBlowUpAt`;
2. [Stacks, Tag 02NS] (Lemma 31.33.13): "Let `X` be a scheme. Let `𝓘 ⊂ 𝒪_X` be a quasi-coherent
   sheaf of ideals. Let `b : X' → X` be the blowing up of `X` in the ideal sheaf `𝓘`. If `𝓘` is of
   finite type, then `b : X' → X` is a projective morphism, and `𝒪_{X'}(1)` is a `b`-relatively
   ample invertible sheaf." (The ideal of a closed point of a Noetherian scheme is of finite
   type.)
3. [Stacks, Tag 01W9] (Lemma 29.44.3): "An H-projective morphism is H-quasi-projective. An
   H-projective morphism is projective." (Applied to `s`.)
4. [Stacks, Tag 0C4P] (Lemma 29.44.14): "Let `f : X → Y` and `g : Y → S` be morphisms of schemes.
   If `S` is quasi-compact and quasi-separated and `f` and `g` are projective, then `g ∘ f` is
   projective." (Applied to `b`, `s`, `S = Spec O` affine.)
5. [Stacks, Tag 087S] (Lemma 29.44.16): "Let `S` be a scheme which admits an ample invertible
   sheaf. Then any projective morphism `X → S` is H-projective, and any quasi-projective morphism
   `X → S` is H-quasi-projective." (Applied to `b ≫ s` over `S = Spec O`; `𝒪_S` is ample by
   [Stacks, Tag 01PS] (Definition 28.27.1) with `n = 1`, `s = 1`, as `S` is affine.)

The assembly is not formalised: Mathlib has no relative `Proj`, no projective bundles `𝐏(ℰ)` (the
notion "projective morphism" of [Stacks, Tag 01W8] (1)) and no ample invertible sheaves, so steps
2–5 cannot be stated verbatim here, and the blow-up itself is only characterised by its universal
property (`IsBlowUpAt`). Whether `PointBlowUpHProj` could instead be **proved** was checked: it
needs the construction of the blowing up (relative `Proj` of the Rees algebra, glued over an
affine cover) and an embedding of it into some `𝐏ᴺ_O`. Neither is available in Mathlib, so this
is out of reach here.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TemperedFundamentalGroups

universe u

namespace BlowUp

/-! ### Transport of blow-ups along isomorphisms of the source -/

/-- **Effective Cartier divisors pull back along isomorphisms** (for a quasi-compact `j`): if the
square `j' : D' ⟶ Y'`, `e : Y' ≅ Y`, `j : D ⟶ Y` is cartesian and `j` is an effective Cartier
divisor, so is `j'`. -/
lemma isEffCartier_of_isPullback_isIso {D D' Y Y' : Scheme.{u}} (j : D ⟶ Y) (j' : D' ⟶ Y')
    (iU : D' ⟶ D) (e : Y' ⟶ Y) [IsIso e] [QuasiCompact j] (H : IsPullback j' iU e j)
    (hj : IsEffCartier j) : IsEffCartier j' := by
  intro y
  obtain ⟨⟨U, hU⟩, hyU, f, hf, hspan⟩ := hj (e y)
  let W : Y'.affineOpens := ⟨e ⁻¹ᵁ U, hU.preimage_of_isIso e⟩
  have key := Scheme.ker_ideal_of_isPullback_of_isOpenImmersion j j' iU e H W
  have hWU : e ''ᵁ (W : Y'.Opens) = U := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.opensRange_of_isIso, top_inf_eq]
  suffices aux : ∀ (T : Y.Opens) (hT : IsAffineOpen T) (σ : Γ(Y, T) ≃+* Γ(Y', W)), T = U →
      j'.ker.ideal W = (j.ker.ideal ⟨T, hT⟩).comap (σ.symm : Γ(Y', W) →+* Γ(Y, T)) →
      ∃ U : Y'.affineOpens, y ∈ (U : Y'.Opens) ∧
        ∃ f : Γ(Y', U), f ∈ nonZeroDivisors Γ(Y', U) ∧ j'.ker.ideal U = Ideal.span {f} from
    aux _ _ (e.appIso (W : Y'.Opens)).commRingCatIsoToRingEquiv hWU key
  rintro T hT σ rfl hkey
  refine ⟨W, hyU, σ f, ?_, ?_⟩
  · rw [← MulEquivClass.map_nonZeroDivisors σ]
    exact Submonoid.mem_map_of_mem _ hf
  · rw [hkey, hspan]
    ext z
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton, ← map_dvd_iff σ]
    simp

/-- **The inverse image of a quasi-compact `i` along `e ≫ g`, `e` an isomorphism, is an effective
Cartier divisor if it is one along `g`.** -/
lemma InvImageEffCartier.iso_comp {W X Y Y' : Scheme.{u}} {i : W ⟶ X} [QuasiCompact i]
    {g : Y ⟶ X} (h : InvImageEffCartier i g) (e : Y' ⟶ Y) [IsIso e] :
    InvImageEffCartier i (e ≫ g) := by
  unfold InvImageEffCartier at h ⊢
  have hout : IsPullback (pullback.map i (e ≫ g) i g (𝟙 _) e (𝟙 _) (by simp) (by simp) ≫
      pullback.fst i g) (pullback.snd i (e ≫ g)) i (e ≫ g) := by
    rw [pullback.lift_fst, Category.comp_id]
    exact IsPullback.of_hasPullback i (e ≫ g)
  have hsq : IsPullback (pullback.map i (e ≫ g) i g (𝟙 _) e (𝟙 _) (by simp) (by simp))
      (pullback.snd i (e ≫ g)) (pullback.snd i g) e :=
    IsPullback.of_right hout (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback i g)
  exact isEffCartier_of_isPullback_isIso (pullback.snd i g) _ _ e hsq.flip h

/-- **A blow-up composed with an isomorphism of its source is a blow-up** (for a quasi-compact
centre; final objects are stable under isomorphism, and the effective Cartier condition is
transported by `InvImageEffCartier.iso_comp`). -/
lemma IsBlowUpAlong.iso_comp_source {W X X' X'' : Scheme.{u}} {b : X' ⟶ X} {i : W ⟶ X}
    [QuasiCompact i] (hb : IsBlowUpAlong b i) (e : X'' ≅ X') : IsBlowUpAlong (e.hom ≫ b) i := by
  refine ⟨hb.1.iso_comp e.hom, fun {Y} g hg => ?_⟩
  obtain ⟨h, hh, huniq⟩ := hb.2 g hg
  refine ⟨h ≫ e.inv, by simpa using hh, fun h' hh' => ?_⟩
  have : h' ≫ e.hom = h := huniq _ (by simpa using hh')
  rw [← this, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- **Transport of a blow-up at a closed point along an isomorphism of its source.** -/
lemma IsBlowUpAt.iso_comp_source {X X' X'' : Scheme.{u}} {b : X' ⟶ X} {x : X}
    (hx : IsClosed ({x} : Set X)) (hb : IsBlowUpAt b x) (e : X'' ≅ X') :
    IsBlowUpAt (e.hom ≫ b) x := by
  haveI : IsClosedImmersion (X.fromSpecResidueField x) :=
    isClosed_singleton_iff_isClosedImmersion.1 hx
  exact IsBlowUpAlong.iso_comp_source hb e

/-! ### H-projective schemes over `Spec O` and `ModelCode` -/

section HProj

variable (O : Type u) [CommRing O]

/-- **H-projective over `Spec O`** ([Stacks, Tag 01W8], Definition 29.44.1 (2), for `S = Spec O`,
with `𝐏ⁿ_O` read as tfg's `projSpace O n = Proj O[x₀, …, xₙ]`; module docstring): there are `n`
and a closed immersion `i : X ⟶ 𝐏ⁿ_O` over `Spec O`. -/
def IsHProjOver {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of O)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projSpace O n), IsClosedImmersion i ∧ i ≫ projSpace.toSpec O n = s

variable {O}

/-- **The scheme of a `ModelCode` is H-projective over `Spec O`** (by construction: the closed
immersion is `c.I.subschemeι`). -/
lemma isHProjOver_toSpec (c : ModelCode O) : IsHProjOver O c.toSpec :=
  ⟨c.m, c.I.subschemeι, inferInstanceAs (IsClosedImmersion c.I.subschemeι), rfl⟩

/-- **An H-projective `O`-scheme is isomorphic over `Spec O` to the scheme of a `ModelCode`**
(proved): for a closed immersion `i : X ⟶ 𝐏ⁿ_O`, the code `(n, ker i)` and the isomorphism
`i.toImage : X ≅ (ker i).subscheme`. -/
theorem exists_modelCode_of_isHProjOver {X : Scheme.{u}} {s : X ⟶ Spec (CommRingCat.of O)}
    (h : IsHProjOver O s) : ∃ (c : ModelCode O) (e : c.scheme ≅ X), e.hom ≫ s = c.toSpec := by
  obtain ⟨n, i, hi, rfl⟩ := h
  refine ⟨⟨n, i.ker⟩, (asIso i.toImage).symm, ?_⟩
  change inv i.toImage ≫ i ≫ projSpace.toSpec O n = i.imageι ≫ projSpace.toSpec O n
  rw [IsIso.inv_comp_eq, ← Category.assoc, Scheme.Hom.toImage_imageι]

end HProj

/-! ### The named statement and its equivalence with `PointBlowUpModel` -/

/-- **Named statement `PointBlowUpHProj`** (published, **not verbatim**: assembled from
[Stacks, Tags 01OG, 0806, 02NS, 01W9, 0C4P, 087S], quoted in the module docstring). For a Noetherian
ring `O`, a Noetherian scheme `X` with an H-projective `s : X ⟶ Spec O` and a closed point `x`
of `X`, there is a blowing up `b : X' ⟶ X` at `x` such that `b ≫ s` is H-projective. Equivalent
to `PointBlowUpModel` (`pointBlowUpModel_of_hProj`, `pointBlowUpHProj_of_model`, proved). -/
def PointBlowUpHProj : Prop :=
  ∀ (O : Type u) [CommRing O] [IsNoetherianRing O] (X : Scheme.{u}) [IsNoetherian X]
    (s : X ⟶ Spec (CommRingCat.of O)), IsHProjOver O s → ∀ x : X, IsClosed ({x} : Set X) →
      ∃ (X' : Scheme.{u}) (b : X' ⟶ X), IsBlowUpAt b x ∧ IsHProjOver O (b ≫ s)

/-- **`PointBlowUpModel` from `PointBlowUpHProj`** (proved: the bridge
`exists_modelCode_of_isHProjOver` and `IsBlowUpAt.iso_comp_source`). -/
theorem pointBlowUpModel_of_hProj (h : PointBlowUpHProj.{u}) : PointBlowUpModel.{u} := by
  intro O _ _ c x hx
  haveI : IsLocallyNoetherian c.scheme := LocallyOfFiniteType.isLocallyNoetherian c.toSpec
  haveI : CompactSpace c.scheme := QuasiCompact.compactSpace_of_compactSpace c.toSpec
  haveI : IsNoetherian c.scheme := {}
  obtain ⟨X', b, hb, hX'⟩ := h O c.scheme c.toSpec (isHProjOver_toSpec c) x hx
  obtain ⟨c', e, he⟩ := exists_modelCode_of_isHProjOver hX'
  exact ⟨c', e.hom ≫ b, hb.iso_comp_source hx e, by rw [Category.assoc, he]⟩

/-- **`PointBlowUpHProj` from `PointBlowUpModel`** (proved: the converse bridge; so the two
named statements are equivalent). -/
theorem pointBlowUpHProj_of_model (h : PointBlowUpModel.{u}) : PointBlowUpHProj.{u} := by
  intro O _ _ X _ s hs x hx
  obtain ⟨c, e, he⟩ := exists_modelCode_of_isHProjOver hs
  have hx' : IsClosed ({e.inv x} : Set c.scheme) := by
    rw [← Set.image_singleton]
    exact (Scheme.homeoOfIso e.symm).isClosedMap _ hx
  obtain ⟨c', b, hb, hbs⟩ := h O c (e.inv x) hx'
  refine ⟨c'.scheme, b ≫ e.hom, ?_, ?_⟩
  · have h' := hb.comp_iso e
    have hxx : e.hom (e.inv x) = x := by
      rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
      rfl
    rwa [hxx] at h'
  · rw [Category.assoc, he, hbs]
    exact isHProjOver_toSpec c'

end BlowUp

end PrimeStrip

end Multiradial

end Iut

skip_premise_index
