/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaClassValue
import Iut.EtaleTheta.ThetaClassPull
import Iut.EtaleTheta.Env.CuspBasePoint
import Iut.Multiradial.PrimeStrip.BasePoint
import TemperedFundamentalGroups.Andre.TateCuspInertia

/-!
# Moving the cusp computation of the theta class to an arbitrary base point (WP-F2)

MR14 computes the étale theta class on the inertia groups of the cusps (`CuspTameAt`,
[EtTh] Prop. 1.4 (i)). In the tempered group such inertia elements exist only at base points
`V'` dominated by a cusp place `W` (`inertiaToTempered` needs `V' ≤ W`). The base point
`Vv D v` of the genuine `Π_v` is tfg's unspecified choice, so the computation has to be moved
from `V'` to it. This file does that, along an isomorphism `η` of tempered fibre functors at the
two base points (an input here; at the genuine `Π_v` it exists by `nonempty_fibreIso_V`, from
the debts `PivCountable` and `PivGalSurj`).

The argument. Conjugation by `η` changes the image in the étale group `Π_X̲` only by an inner
automorphism, by some `e ∈ Π_X̲` (`PrimeStrip.temperedToEtale_conjEquiv`). The value of the
pulled-back theta class at an element acting trivially on `μ_n` only depends on that image
(`EtaleTheta.evalTriv_classAt_eq`). An inertia element of a cusp place `W''`, conjugated by a
lift of `e`, is an inertia element of the cusp place `W = e·W''`. So we take the inertia element
at `V' ≤ W` with the required value at `W''`, and move it to `V` by `η`. Concretely, for
`x := (conjEquiv η)⁻¹ (inertiaToTempered σ)` with `σ = ê τ^m ê⁻¹`:

* `x` is geometric (`augT x = 1`), and `χ(x) = 1` for every graph character `χ` of a Tate
  model (the deck character is invariant under conjugation by `η`, `deckCharacter_conjEquiv`,
  and inertia lies in `Π^tp_Y`);
* the value of `thetaClassPull` at `x²` is `ζ^{2m}`, `ζ` the value of the étale Kummer class of
  `η_j` at the inertia element `τ` of the cusp place `W''` (prescribed, by MR14's `CuspTameAt`
  in the specification of the chosen system and the surjectivity of the tame character).

The exponent `m` only makes `τ^m` fix the function field of the cover `X̲ → X`
(`exists_pow_fixes`); `2` makes `x²` lie in the kernel of the character `ε` of order `2`.

Everything is generic in the data `E`, `ℓ`, `M`, `C`, `t`, `s`, `O` of `ThetaClassPull.lean`
and in the two base points; the only external input is `η`.
-/

universe u v w

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.Kummer KummerTheory KummerTheory.Curve AffOrbicurve

noncomputable section

namespace Iut.Multiradial.MonoTheta

/-! ### Deck characters are invariant under conjugation by an isomorphism of fibre functors -/

section Deck

variable {C : Type u} [Category.{v} C] {Φ Φ' : C ⥤ Type w} {D : Type*} [CommGroup D]
  (c : C) (δ : D →* Aut c) (x₀ : Φ.obj c) (x₀' : Φ'.obj c)
  (h : TemperedFundamentalGroups.FibreAut.IsDeckTorsor (F := Φ) c δ)
  (h' : TemperedFundamentalGroups.FibreAut.IsDeckTorsor (F := Φ') c δ)

/-- **The deck character does not change under conjugation by `η : Φ ≅ Φ'`** (for a commutative
deck group, any base points): `η` commutes with the deck transformations, so it maps the
translation by `χ(σ)` at `Φ` to the translation by `χ(σ)` at `Φ'`. -/
theorem deckCharacter_conjEquiv (η : Φ ≅ Φ') (σ : Pi1.Orbifold.FibreAut Φ) :
    TemperedFundamentalGroups.FibreAut.deckCharacter (F := Φ') c δ x₀' h'
        (PrimeStrip.FibreIso.conjEquiv η σ) =
      TemperedFundamentalGroups.FibreAut.deckCharacter (F := Φ) c δ x₀ h σ := by
  obtain ⟨d₀, hd₀, -⟩ := h' (η.hom.app c x₀) x₀'
  have ha := TemperedFundamentalGroups.FibreAut.deckAct_deckCharacter (F := Φ) c δ x₀ h σ
  set a := TemperedFundamentalGroups.FibreAut.deckCharacter (F := Φ) c δ x₀ h σ
  have hnat : ∀ (d : D) (y : Φ.obj c), η.hom.app c
      (TemperedFundamentalGroups.FibreAut.deckAct (F := Φ) c δ d y) =
      TemperedFundamentalGroups.FibreAut.deckAct (F := Φ') c δ d (η.hom.app c y) :=
    fun d y => NatTrans.naturality_apply η.hom (δ d).hom y
  have hnat' : ∀ (d : D) (y : Φ'.obj c), η.inv.app c
      (TemperedFundamentalGroups.FibreAut.deckAct (F := Φ') c δ d y) =
      TemperedFundamentalGroups.FibreAut.deckAct (F := Φ) c δ d (η.inv.app c y) :=
    fun d y => NatTrans.naturality_apply η.inv (δ d).hom y
  refine TemperedFundamentalGroups.FibreAut.deckCharacterFun_eq (F := Φ') c δ x₀' h' ?_
  rw [PrimeStrip.FibreIso.conjEquiv_app, ← hd₀, hnat', Iso.hom_inv_id_app_apply,
    TemperedFundamentalGroups.FibreAut.app_deckAct, ← ha, hnat, hnat,
    ← TemperedFundamentalGroups.FibreAut.deckAct_mul (F := Φ'),
    ← TemperedFundamentalGroups.FibreAut.deckAct_mul (F := Φ'), mul_comm]

end Deck

/-! ### Translated places and inertia (generic) -/

section Place

variable {P Ω : Type u} [Field P] [Field Ω] [Algebra P Ω]

/-- The translated place `τW = {x | τ⁻¹ x ∈ W}`. -/
abbrev placeConj (τ : Ω ≃ₐ[P] Ω) (W : ValuationSubring Ω) : ValuationSubring Ω :=
  W.comap (τ.symm : Ω ≃ₐ[P] Ω).toAlgHom.toRingHom

lemma mem_placeConj {τ : Ω ≃ₐ[P] Ω} {W : ValuationSubring Ω} {x : Ω} :
    x ∈ placeConj τ W ↔ τ.symm x ∈ W := ValuationSubring.mem_comap

lemma placeConj_inv (τ : Ω ≃ₐ[P] Ω) (W : ValuationSubring Ω) :
    placeConj τ (placeConj τ⁻¹ W) = W := by
  ext x
  rw [mem_placeConj, mem_placeConj]
  change τ⁻¹⁻¹ (τ⁻¹ x) ∈ W ↔ x ∈ W
  rw [inv_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]

lemma valuation_placeConj_lt_one_iff (W : ValuationSubring Ω) (τ : Ω ≃ₐ[P] Ω) (y : Ω) :
    (placeConj τ W).valuation (τ y) < 1 ↔ W.valuation y < 1 := by
  rw [← ValuationSubring.mem_nonunits_iff, ← ValuationSubring.mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or, ValuationSubring.mem_nonunits_iff_or, mem_placeConj,
    map_inv₀, AlgEquiv.symm_apply_apply, map_eq_zero_iff _ τ.injective]

/-- **`τ I_W τ⁻¹ ⊆ I_{τW}`.** -/
lemma conj_mem_inertia_placeConj {W : ValuationSubring Ω} {σ : Ω ≃ₐ[P] Ω}
    (hσ : σ ∈ GaloisPi1.inertia W) (τ : Ω ≃ₐ[P] Ω) :
    τ * σ * τ⁻¹ ∈ GaloisPi1.inertia (placeConj τ W) := by
  intro a ha
  have h1 : (τ * σ * τ⁻¹) a - a = τ (σ (τ.symm a) - τ.symm a) := by
    rw [map_sub, AlgEquiv.apply_symm_apply]
    rfl
  rw [h1, valuation_placeConj_lt_one_iff]
  exact hσ _ (mem_placeConj.1 ha)

lemma algebraMap_mem_placeConj {W : ValuationSubring Ω} (hk : ∀ c : P, algebraMap P Ω c ∈ W)
    (τ : Ω ≃ₐ[P] Ω) (c : P) : algebraMap P Ω c ∈ placeConj τ W := by
  rw [mem_placeConj, AlgEquiv.commutes]
  exact hk c

end Place

/-! ### Powers of Galois elements fix a finite subextension (generic) -/

section Pow

variable {P Ω : Type u} [Field P] [Field Ω] [Algebra P Ω] [Normal P Ω]

/-- **A uniform power of every automorphism fixes a finite subextension**: for `F ⊆ Ω` finite
over `P` there is `m > 0` with `g^m` trivial on `F` for every `g ∈ Aut(Ω/P)` (`m` the order of
the Galois group of the normal closure of `F`). -/
theorem exists_pow_fixes (F : IntermediateField P Ω) [FiniteDimensional P F] :
    ∃ m : ℕ, 0 < m ∧ ∀ (g : Ω ≃ₐ[P] Ω), ∀ x ∈ F, (g ^ m) x = x := by
  set N := IntermediateField.normalClosure P F Ω
  haveI : FiniteDimensional P N := normalClosure.is_finiteDimensional P F Ω
  haveI : Normal P N := normalClosure.normal P F Ω
  refine ⟨Nat.card (N ≃ₐ[P] N), Nat.card_pos, fun g x hx => ?_⟩
  have hxN : x ∈ N := IntermediateField.le_normalClosure F hx
  have h1 : (AlgEquiv.restrictNormalHom N g) ^ Nat.card (N ≃ₐ[P] N) = 1 := pow_card_eq_one'
  have h2 := AlgEquiv.restrictNormal_commutes (g ^ Nat.card (N ≃ₐ[P] N)) N ⟨x, hxN⟩
  have h3' : AlgEquiv.restrictNormalHom N (g ^ Nat.card (N ≃ₐ[P] N)) = 1 := by
    rw [map_pow, h1]
  have h3 : (g ^ Nat.card (N ≃ₐ[P] N)).restrictNormal N = 1 := h3'
  rw [h3, AlgEquiv.one_apply] at h2
  exact h2.symm

end Pow

/-! ### Conjugation by an isomorphism of tempered fibre functors (generic Galois data) -/

section Move

open CuspInertia Kummer

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (DG : Pi1.Orbifold.GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω]
  (O : ValuationSubring k)
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)
  (V' : ValuationSubring Ω) (hV' : V'.comap (algebraMap k Ω) = O)
  (η : tempFibre O DG.R DG.A V hV ≅ tempFibre O DG.R DG.A V' hV')

/-- The image in `Π_U` of the étale element `etaleTransport η` by which `η` conjugates. -/
noncomputable def transportPi : Pi DG :=
  etaleToPi DG (PrimeStrip.etaleTransport O DG.R DG.A V hV V' hV' η)

set_option synthInstance.maxHeartbeats 200000 in
-- `DivisionMonoid (Pi DG)` (a quotient of a subgroup of a Galois group) is slow to find
/-- **`tempToPi` after moving an element from `V'` to `V` along `η`** is conjugated by
`transportPi η` (`PrimeStrip.temperedToEtale_conjEquiv`). -/
theorem tempToPi_conjEquiv_symm (x' : TempPi DG O V' hV') :
    tempToPi DG O V hV ((PrimeStrip.FibreIso.conjEquiv η).symm x') =
      (transportPi DG O V hV V' hV' η)⁻¹ * tempToPi DG O V' hV' x' *
        transportPi DG O V hV V' hV' η := by
  have h3 := PrimeStrip.temperedToEtale_conjEquiv O DG.R DG.A V hV V' hV' η
    ((PrimeStrip.FibreIso.conjEquiv η).symm x')
  rw [ContinuousMulEquiv.apply_symm_apply] at h3
  have h4 := congrArg (etaleToPi DG) h3
  rw [map_mul, map_mul, map_inv] at h4
  change tempToPi DG O V' hV' x' = transportPi DG O V hV V' hV' η *
    tempToPi DG O V hV ((PrimeStrip.FibreIso.conjEquiv η).symm x') *
      (transportPi DG O V hV V' hV' η)⁻¹ at h4
  rw [h4]
  group

omit [CharZero k] [IsGalois (K₀ k t) Ω] in
/-- **The graph character of a Tate model does not change when an element is moved from `V'` to
`V` along `η`** (`deckCharacter_conjEquiv`). -/
theorem character_conjEquiv_symm [Subsingleton DG.A] (T : TateObject.Data O DG.R)
    (x' : TempPi DG O V' hV') :
    TateObject.character (A := DG.A) T V hV ((PrimeStrip.FibreIso.conjEquiv η).symm x') =
      TateObject.character (A := DG.A) T V' hV' x' := by
  have h := deckCharacter_conjEquiv (TateObject.X₀ (A := DG.A) T) (TateObject.deck T)
    (TateObject.basePoint T V hV) (TateObject.basePoint T V' hV')
    (TateObject.isDeckTorsor T V hV) (TateObject.isDeckTorsor T V' hV') η
    ((PrimeStrip.FibreIso.conjEquiv η).symm x')
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  exact h.symm

end Move

end Iut.Multiradial.MonoTheta
