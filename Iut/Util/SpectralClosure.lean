/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Isometric automorphisms of the algebraic closure of a complete field (WP-DOV)

Let `C` be a complete nontrivially normed field with an ultrametric norm and `C̄` its algebraic
closure with the **spectral norm** (Mathlib's `spectralNorm C C̄`, the unique extension of the
norm). This file **proves**, with no named hypothesis:

* `specVSR C`: the unit ball `{z : ‖z‖_sp ≤ 1}` of `C̄` is a valuation subring, whose trace on `C`
  is the unit ball of `C` (`mem_specVSR_algebraMap`);
* `extendAut σ`: every ring automorphism `σ` of `C` extends to a ring automorphism `σ̄` of `C̄`
  (`extendAut_algebraMap`); if `σ` is isometric, so is `σ̄` for the spectral norm
  (`spectralNorm_extendAut`, via `minpoly C (σ̄ z) = (minpoly C z).map σ`);
* `exists_algEquiv_of_fix` (pull-back): for an algebraically closed field `Ω` algebraic over a
  field `L`, a ring map `ι : Ω → M` to a field and an automorphism `τ` of `M` fixing `ι(L)`
  pointwise, there is `h ∈ Aut(Ω/L)` with `ι ∘ h = τ ∘ ι`.
-/

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.SpectralClosure

/-! ### The pull-back of an automorphism along a map from an algebraically closed field -/

section Pullback

variable {L Ω M : Type*} [Field L] [Field Ω] [Field M] [Algebra L Ω] [IsAlgClosed Ω]
  [Algebra.IsAlgebraic L Ω]

/-- The image of a root: `τ(ι z)` is `ι` of some element of `Ω`. -/
lemma exists_preimage (ι : Ω →+* M) (τ : M →+* M)
    (hτ : ∀ a : L, τ (ι (algebraMap L Ω a)) = ι (algebraMap L Ω a)) (z : Ω) :
    ∃ z' : Ω, ι z' = τ (ι z) := by
  set p := minpoly L z
  have hint : IsIntegral L z := Algebra.IsIntegral.isIntegral z
  have hp0 : p ≠ 0 := minpoly.ne_zero hint
  set p' := p.map (algebraMap L Ω)
  have hsp : p'.Splits := IsAlgClosed.splits p'
  have hp'0 : p' ≠ 0 := Polynomial.map_ne_zero hp0
  -- `τ (ι z)` is a root of `p'.map ι`
  have hf : τ.comp (ι.comp (algebraMap L Ω)) = ι.comp (algebraMap L Ω) := RingHom.ext hτ
  have hroot : (p'.map ι).IsRoot (τ (ι z)) := by
    have h0 : p.eval₂ (algebraMap L Ω) z = 0 := minpoly.aeval L z
    rw [Polynomial.IsRoot, Polynomial.map_map, Polynomial.eval_map, ← hf,
      ← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂, h0, map_zero, map_zero]
  have hmem : τ (ι z) ∈ (p'.map ι).roots :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero hp'0)).2 hroot
  rw [hsp.roots_map ι, Multiset.mem_map] at hmem
  obtain ⟨z', -, hz'⟩ := hmem
  exact ⟨z', hz'⟩

/-- **The pull-back of `τ` along `ι`** (an `L`-algebra endomorphism of `Ω`, bijective). -/
def pullHom (ι : Ω →+* M) (τ : M →+* M)
    (hτ : ∀ a : L, τ (ι (algebraMap L Ω a)) = ι (algebraMap L Ω a)) : Ω →ₐ[L] Ω where
  toFun z := (exists_preimage ι τ hτ z).choose
  map_one' := ι.injective (by
    rw [(exists_preimage ι τ hτ 1).choose_spec]; simp)
  map_mul' a b := ι.injective (by
    rw [(exists_preimage ι τ hτ _).choose_spec, map_mul, map_mul, map_mul,
      (exists_preimage ι τ hτ a).choose_spec, (exists_preimage ι τ hτ b).choose_spec])
  map_zero' := ι.injective (by
    rw [(exists_preimage ι τ hτ 0).choose_spec]; simp)
  map_add' a b := ι.injective (by
    rw [(exists_preimage ι τ hτ _).choose_spec, map_add, map_add, map_add,
      (exists_preimage ι τ hτ a).choose_spec, (exists_preimage ι τ hτ b).choose_spec])
  commutes' a := ι.injective (by
    rw [(exists_preimage ι τ hτ _).choose_spec, hτ])

lemma pullHom_spec (ι : Ω →+* M) (τ : M →+* M)
    (hτ : ∀ a : L, τ (ι (algebraMap L Ω a)) = ι (algebraMap L Ω a)) (z : Ω) :
    ι (pullHom ι τ hτ z) = τ (ι z) :=
  (exists_preimage ι τ hτ z).choose_spec

/-- **Pull-back of an automorphism fixing `ι(L)`** (proved): some `h ∈ Aut(Ω/L)` with
`ι ∘ h = τ ∘ ι`. -/
def pullEquiv (ι : Ω →+* M) (τ : M →+* M)
    (hτ : ∀ a : L, τ (ι (algebraMap L Ω a)) = ι (algebraMap L Ω a)) : Ω ≃ₐ[L] Ω :=
  AlgEquiv.ofBijective (pullHom ι τ hτ) (Algebra.IsAlgebraic.algHom_bijective _)

lemma pullEquiv_spec (ι : Ω →+* M) (τ : M →+* M)
    (hτ : ∀ a : L, τ (ι (algebraMap L Ω a)) = ι (algebraMap L Ω a)) (z : Ω) :
    ι (pullEquiv ι τ hτ z) = τ (ι z) :=
  pullHom_spec ι τ hτ z

end Pullback

/-! ### The spectral unit ball -/

section Spectral

variable (C : Type*) [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C]

lemma spectralNorm_mul' (x y : AlgebraicClosure C) :
    spectralNorm C (AlgebraicClosure C) (x * y) =
      spectralNorm C (AlgebraicClosure C) x * spectralNorm C (AlgebraicClosure C) y := by
  simpa only [spectralMulAlgNorm_def] using map_mul (spectralMulAlgNorm C (AlgebraicClosure C)) x y

/-- **The spectral unit ball of `C̄`**, a valuation subring. -/
def specVSR : ValuationSubring (AlgebraicClosure C) where
  carrier := {z | spectralNorm C (AlgebraicClosure C) z ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    rw [spectralNorm_mul']
    exact mul_le_one₀ ha (spectralNorm_nonneg _) hb
  one_mem' := by
    simp only [Set.mem_setOf_eq, spectralNorm_one, le_refl]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    exact (isNonarchimedean_spectralNorm a b).trans (max_le ha hb)
  zero_mem' := by
    simp only [Set.mem_setOf_eq, spectralNorm_zero, zero_le_one]
  neg_mem' {a} ha := by
    simp only [Set.mem_setOf_eq] at *
    rwa [spectralNorm_neg (Algebra.IsAlgebraic.isAlgebraic a)]
  mem_or_inv_mem' z := by
    by_cases hz : spectralNorm C (AlgebraicClosure C) z ≤ 1
    · exact Or.inl hz
    · right
      have hz0 : z ≠ 0 := fun h => hz (by rw [h, spectralNorm_zero]; exact zero_le_one)
      have h1 := spectralNorm_mul' C z z⁻¹
      rw [mul_inv_cancel₀ hz0, spectralNorm_one] at h1
      change spectralNorm C (AlgebraicClosure C) z⁻¹ ≤ 1
      by_contra h
      have : 1 < spectralNorm C (AlgebraicClosure C) z * spectralNorm C (AlgebraicClosure C) z⁻¹ :=
        one_lt_mul_of_lt_of_le (lt_of_not_ge hz) (le_of_lt (lt_of_not_ge h))
      exact this.ne h1

lemma mem_specVSR {z : AlgebraicClosure C} :
    z ∈ specVSR C ↔ spectralNorm C (AlgebraicClosure C) z ≤ 1 := Iff.rfl

lemma mem_specVSR_algebraMap (c : C) :
    algebraMap C (AlgebraicClosure C) c ∈ specVSR C ↔ ‖c‖ ≤ 1 := by
  rw [mem_specVSR, spectralNorm_extends]

end Spectral

/-! ### Extending an automorphism of `C` to `C̄` -/

section Extend

variable {C : Type*} [Field C] (σ : C ≃+* C)

/-- `C̄` with the `C`-algebra structure twisted by `σ`. -/
def TwistAlg (_σ : C ≃+* C) : Type _ := AlgebraicClosure C

instance : Field (TwistAlg σ) := inferInstanceAs (Field (AlgebraicClosure C))

instance : IsAlgClosed (TwistAlg σ) := inferInstanceAs (IsAlgClosed (AlgebraicClosure C))

instance : Algebra C (TwistAlg σ) :=
  ((algebraMap C (AlgebraicClosure C)).comp σ.toRingHom).toAlgebra

instance : Algebra.IsAlgebraic C (TwistAlg σ) := by
  constructor
  intro z
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := C) (A := AlgebraicClosure C) z
  refine ⟨p.map σ.symm.toRingHom, (Polynomial.map_ne_zero_iff σ.symm.injective).2 hp0, ?_⟩
  change (p.map σ.symm.toRingHom).eval₂ ((algebraMap C (AlgebraicClosure C)).comp σ.toRingHom)
    z = 0
  rw [Polynomial.eval₂_map, RingHom.comp_assoc]
  have : σ.toRingHom.comp σ.symm.toRingHom = RingHom.id C := by
    ext c; simp
  rw [this, RingHom.comp_id]
  exact hp

instance : IsAlgClosure C (TwistAlg σ) := ⟨inferInstance, inferInstance⟩

/-- **The extension `σ̄` of `σ` to `C̄`.** -/
def extendAut : AlgebraicClosure C ≃+* AlgebraicClosure C :=
  (IsAlgClosure.equiv C (AlgebraicClosure C) (TwistAlg σ)).toRingEquiv

lemma extendAut_algebraMap (c : C) :
    extendAut σ (algebraMap C (AlgebraicClosure C) c) = algebraMap C (AlgebraicClosure C) (σ c) :=
  (IsAlgClosure.equiv C (AlgebraicClosure C) (TwistAlg σ)).commutes c

lemma extendAut_comp :
    (extendAut σ : AlgebraicClosure C →+* AlgebraicClosure C).comp
      (algebraMap C (AlgebraicClosure C)) = (algebraMap C (AlgebraicClosure C)).comp σ.toRingHom :=
  RingHom.ext (extendAut_algebraMap σ)

/-- `minpoly C (σ̄ z) = (minpoly C z).map σ`. -/
lemma minpoly_extendAut (z : AlgebraicClosure C) :
    minpoly C (extendAut σ z) = (minpoly C z).map σ.toRingHom := by
  have hint : IsIntegral C z := Algebra.IsIntegral.isIntegral z
  symm
  refine minpoly.eq_of_irreducible_of_monic ?_ ?_ ((minpoly.monic hint).map _)
  · have h := minpoly.irreducible hint
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv σ).toMulEquiv).2 h
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← extendAut_comp]
    calc _ = (extendAut σ : AlgebraicClosure C →+* AlgebraicClosure C)
          ((minpoly C z).eval₂ (algebraMap C _) z) := (Polynomial.hom_eval₂ _ _ _ _).symm
      _ = 0 := by rw [← Polynomial.aeval_def, minpoly.aeval, map_zero]

variable {C : Type*} [NontriviallyNormedField C] [CompleteSpace C] [IsUltrametricDist C]

lemma spectralValue_map {σ : C ≃+* C} (hσ : ∀ c, ‖σ c‖ = ‖c‖) (p : C[X]) :
    spectralValue (p.map σ.toRingHom) = spectralValue p := by
  unfold spectralValue spectralValueTerms
  rw [Polynomial.natDegree_map_eq_of_injective σ.injective]
  congr 1
  funext n
  rw [Polynomial.coeff_map]
  change (if n < p.natDegree then ‖σ (p.coeff n)‖ ^ _ else 0) = _
  rw [hσ]

/-- **`σ̄` is isometric for the spectral norm** when `σ` is isometric (proved). -/
lemma spectralNorm_extendAut {σ : C ≃+* C} (hσ : ∀ c, ‖σ c‖ = ‖c‖) (z : AlgebraicClosure C) :
    spectralNorm C (AlgebraicClosure C) (extendAut σ z) =
      spectralNorm C (AlgebraicClosure C) z := by
  unfold spectralNorm
  rw [minpoly_extendAut, spectralValue_map hσ]

lemma extendAut_mem_specVSR_iff {σ : C ≃+* C} (hσ : ∀ c, ‖σ c‖ = ‖c‖)
    (z : AlgebraicClosure C) : extendAut σ z ∈ specVSR C ↔ z ∈ specVSR C := by
  rw [mem_specVSR, mem_specVSR, spectralNorm_extendAut hσ]

end Extend

end Iut.SpectralClosure
