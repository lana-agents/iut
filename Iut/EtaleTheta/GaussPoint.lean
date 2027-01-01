/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.GaussTate
import Iut.Util.GaussField
import Iut.Util.SpectralClosure
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# The Gauss point of the Tate curve: the field `C` and its automorphisms (WP-DOV)

Let `k` be a complete nontrivially normed ultrametric field of characteristic `0`. This file
**constructs**

* `KBar k`: an algebraic closure of `k` with the spectral norm (a normed `k`-algebra);
* `GC k = GaussField (KBar k) ℚ`: the completion of `Frac(K̄[w^ℚ])` with the Gauss norm, a
  complete ultrametric normed `k`-algebra containing `K̄`; and `w = w^1 ∈ GC k`;
* for `N > 0` a character `chiN N : ℚ → K̄^×` with `χ(1) = 1`, `χ(1/N)` a primitive `N`-th root
  of unity, all values roots of unity (`exists_chi`, by Baer's criterion: `K̄^×` is divisible);
* `sigmaN N`: the isometric automorphism `w^r ↦ χ(r) w^r` of `GC k`, fixing `K̄` and `w`.

Everything is proved; no named hypothesis.
-/

open scoped NNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.EtaleTheta.GaussPoint

open Iut.GaussAlg

variable (k : Type*) [NontriviallyNormedField k] [CompleteSpace k] [IsUltrametricDist k]

/-- An algebraic closure of `k`, with the spectral norm. -/
def KBar : Type _ := AlgebraicClosure k

instance : Field (KBar k) := inferInstanceAs (Field (AlgebraicClosure k))

instance : Algebra k (KBar k) := inferInstanceAs (Algebra k (AlgebraicClosure k))

instance : IsAlgClosed (KBar k) := inferInstanceAs (IsAlgClosed (AlgebraicClosure k))

instance : Algebra.IsAlgebraic k (KBar k) :=
  inferInstanceAs (Algebra.IsAlgebraic k (AlgebraicClosure k))

instance : NormedField (KBar k) := spectralNorm.normedField k (KBar k)

instance : NormedAlgebra k (KBar k) := spectralNorm.normedAlgebra k (KBar k)

instance : IsUltrametricDist (KBar k) := IsUltrametricDist.of_normedAlgebra k

/-- **The Gauss field** `C = (Frac K̄[w^ℚ])^`. -/
abbrev GC : Type _ := GaussField (KBar k) ℚ

instance : NontriviallyNormedField (GC k) where
  __ := (inferInstance : NormedField (GC k))
  non_trivial :=
    let ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := k)
    ⟨algebraMap k (GC k) x, by rwa [norm_algebraMap']⟩

example : CompleteSpace (GC k) := inferInstance

example : NormedAlgebra k (GC k) := inferInstance

/-- The generic unit `w = w^1` of norm `1`. -/
def w : GC k := wpow (F := KBar k) (1 : ℚ)

lemma norm_w : ‖w k‖ = 1 := norm_wpow _

/-! ### Characters of `ℚ` with values in roots of unity -/

section Chi

variable {F : Type*} [Field F] [IsAlgClosed F]

instance divisibleBy_units : DivisibleBy (Additive Fˣ) ℤ :=
  divisibleByOfSMulRightSurj (Additive Fˣ) ℤ fun {n} hn a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq ((Additive.toMul a : Fˣ) : F)
      (Int.natAbs_pos.2 hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow (Int.natAbs_pos.2 hn).ne'] at hz
      exact (Additive.toMul a).ne_zero hz.symm
    rcases Int.natAbs_eq n with h | h
    · refine ⟨Additive.ofMul (Units.mk0 z hz0), ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul, h, zpow_natCast]
      exact Units.ext (by simpa using hz)
    · refine ⟨Additive.ofMul (Units.mk0 z hz0)⁻¹, ?_⟩
      apply Additive.toMul.injective
      rw [toMul_zsmul, toMul_ofMul, h, inv_zpow', neg_neg, zpow_natCast]
      exact Units.ext (by simpa using hz)

/-- **A character of `ℚ` through roots of unity, primitive at `1/N`** (proved). -/
theorem exists_chi [CharZero F] {N : ℕ} (hN : 0 < N) :
    ∃ χ : Multiplicative ℚ →* Fˣ, χ (Multiplicative.ofAdd 1) = 1 ∧
      IsPrimitiveRoot (χ (Multiplicative.ofAdd (1 / N : ℚ))) N ∧
      ∀ r, ∃ n : ℕ, 0 < n ∧ χ r ^ n = 1 := by
  haveI : NeZero (N : F) := ⟨Nat.cast_ne_zero.2 hN.ne'⟩
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic N F)
    (Polynomial.degree_cyclotomic_pos N F hN).ne'
  have hζp : IsPrimitiveRoot ζ N := (Polynomial.isRoot_cyclotomic_iff).1 hζ
  have hζ0 : ζ ≠ 0 := hζp.ne_zero hN.ne'
  set u : Fˣ := Units.mk0 ζ hζ0
  have hup : IsPrimitiveRoot u N := IsPrimitiveRoot.coe_units_iff.1 hζp
  -- `m ↦ m/N` and `m ↦ u^m`
  let f : ℤ →+ ℚ := (zmultiplesHom ℚ (1 / N : ℚ))
  have hf : Function.Injective f := fun a b h => by
    simp only [f, zmultiplesHom_apply, zsmul_eq_mul] at h
    have hN' : (1 / N : ℚ) ≠ 0 := by positivity
    exact_mod_cast mul_right_cancel₀ hN' h
  let g : ℤ →+ Additive Fˣ := zmultiplesHom (Additive Fˣ) (Additive.ofMul u)
  obtain ⟨χ', hχ'⟩ := (Module.Baer.of_divisible (Additive Fˣ)).extension_property_addMonoidHom
    f hf g
  have hχf : ∀ m : ℤ, χ' (m / N : ℚ) = Additive.ofMul (u ^ m) := fun m => by
    have := congrArg (fun φ => φ m) hχ'
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, f, g, zmultiplesHom_apply,
      zsmul_eq_mul, mul_one_div] at this
    rw [this]
    rfl
  let χ : Multiplicative ℚ →* Fˣ := AddMonoidHom.toMultiplicativeLeft χ'
  have hχ : ∀ r : ℚ, χ (Multiplicative.ofAdd r) = Additive.toMul (χ' r) := fun r => rfl
  refine ⟨χ, ?_, ?_, fun r => ?_⟩
  · rw [hχ]
    have := hχf N
    rw [show ((N : ℤ) : ℚ) / N = 1 by rw [Int.cast_natCast]; field_simp] at this
    rw [this, toMul_ofMul, zpow_natCast, hup.pow_eq_one]
  · rw [hχ]
    have := hχf 1
    rw [Int.cast_one] at this
    rw [this, toMul_ofMul, zpow_one]
    exact hup
  · refine ⟨N * (Multiplicative.toAdd r).den, by positivity, ?_⟩
    have h1 : χ r ^ (N * (Multiplicative.toAdd r).den) =
        Additive.toMul (χ' ((N * (Multiplicative.toAdd r).den : ℕ) • Multiplicative.toAdd r)) := by
      rw [map_nsmul, toMul_nsmul]
      rfl
    have h2 : ((N * (Multiplicative.toAdd r).den : ℕ) • Multiplicative.toAdd r : ℚ) =
        ((N * (N * (Multiplicative.toAdd r).num) : ℤ) : ℚ) / N := by
      have := Rat.mul_den_eq_num (Multiplicative.toAdd r)
      rw [nsmul_eq_mul]
      push_cast
      rw [← this]
      field_simp
    rw [h1, h2, hχf, toMul_ofMul, zpow_mul, zpow_natCast, hup.pow_eq_one, one_zpow]

end Chi

/-! ### The automorphisms `σ_N` of `C` -/

section Sigma

variable [CharZero k]

instance : CharZero (KBar k) := charZero_of_injective_algebraMap (algebraMap k (KBar k)).injective

instance : IsScalarTower k (KBar k) (GC k) := IsScalarTower.of_algebraMap_eq fun _ => rfl

instance : CharZero (GC k) := charZero_of_injective_algebraMap (algebraMap k (GC k)).injective

lemma norm_algebraMap_GC (a : k) : ‖algebraMap k (GC k) a‖ = ‖a‖ := norm_algebraMap' _ a

lemma tame_GC (h2 : ‖(2 : k)‖ = 1) : TateCurvesTheta.TameResidueChar (GC k) := by
  refine ⟨?_, ?_⟩
  · rw [← map_ofNat (algebraMap k (GC k)) 2, norm_algebraMap_GC, h2]
  · exact_mod_cast (show (12 : ℕ) ≠ 0 by norm_num)

variable {N : ℕ} (hN : 0 < N)

/-- The character of `ℚ` chosen for `N`. -/
def chiN : Multiplicative ℚ →* (KBar k)ˣ := (exists_chi (F := KBar k) hN).choose

lemma chiN_one : chiN k hN (Multiplicative.ofAdd 1) = 1 :=
  (exists_chi (F := KBar k) hN).choose_spec.1

lemma chiN_prim : IsPrimitiveRoot (chiN k hN (Multiplicative.ofAdd (1 / N : ℚ))) N :=
  (exists_chi (F := KBar k) hN).choose_spec.2.1

lemma norm_chiN (γ : Multiplicative ℚ) : ‖(chiN k hN γ : KBar k)‖ = 1 := by
  obtain ⟨n, hn, h⟩ := (exists_chi (F := KBar k) hN).choose_spec.2.2 γ
  have h' : ‖(chiN k hN γ : KBar k)‖ ^ n = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val]
    change ‖(((exists_chi (F := KBar k) hN).choose γ ^ n : (KBar k)ˣ) : KBar k)‖ = 1
    rw [h, Units.val_one, norm_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 h'

/-- **`σ_N : w^r ↦ χ_N(r) w^r`**, an isometric ring automorphism of `C`. -/
def sigmaN : GC k ≃+* GC k := twistFieldEquiv (chiN k hN) (norm_chiN k hN)

lemma sigmaN_apply (z : GC k) : sigmaN k hN z = twistField (chiN k hN) (norm_chiN k hN) z := rfl

lemma norm_sigmaN (z : GC k) : ‖sigmaN k hN z‖ = ‖z‖ := norm_twistField (norm_chiN k hN) z

lemma sigmaN_algebraMap (c : KBar k) :
    sigmaN k hN (algebraMap (KBar k) (GC k) c) = algebraMap (KBar k) (GC k) c :=
  twistField_algebraMap (norm_chiN k hN) c

lemma sigmaN_algebraMap_k (a : k) :
    sigmaN k hN (algebraMap k (GC k) a) = algebraMap k (GC k) a := by
  rw [IsScalarTower.algebraMap_apply k (KBar k) (GC k), sigmaN_algebraMap]

lemma sigmaN_wpow (r : ℚ) :
    sigmaN k hN (wpow r) =
      algebraMap (KBar k) (GC k) (chiN k hN (Multiplicative.ofAdd r) : KBar k) * wpow r :=
  twistField_wpow (norm_chiN k hN) r

lemma sigmaN_w : sigmaN k hN (w k) = w k := by
  rw [w, sigmaN_wpow, chiN_one, Units.val_one, map_one, one_mul]

/-- `σ_N` as a `k`-algebra automorphism. -/
def sigmaAlg : GC k ≃ₐ[k] GC k :=
  { sigmaN k hN with commutes' := sigmaN_algebraMap_k k hN }

lemma sigmaAlg_apply (z : GC k) : sigmaAlg k hN z = sigmaN k hN z := rfl

end Sigma

end Iut.EtaleTheta.GaussPoint
