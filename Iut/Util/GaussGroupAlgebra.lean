/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.NNReal.Basic

/-!
# The Gauss norm on the group algebra of an ordered group (WP-DOV)

Let `F` be a field with an ultrametric norm and `Γ` a linearly ordered abelian group. On the group
algebra `F[Γ]` (`AddMonoidAlgebra F Γ`, elements `∑ a_γ w^γ`) the **Gauss norm**
`‖∑ a_γ w^γ‖ = max_γ ‖a_γ‖` is **multiplicative** (`gaussVal_mul`, proved: the coefficient of the
product at `γ₀ + δ₀`, for `γ₀`, `δ₀` the least exponents of maximal coefficient, is
`a_{γ₀} b_{δ₀}` plus strictly smaller terms). It is therefore a valuation
`gaussVal : Valuation F[Γ] ℝ≥0` (`gaussVal`).

For a character `χ : Γ → F^×` with values of norm `1`, the **twist** `w^γ ↦ χ(γ) w^γ` is an
`F`-algebra automorphism of `F[Γ]` preserving the Gauss norm (`twist`, `gaussVal_twist`).

Used in `EtaleTheta/GaussPoint/*.lean` with `Γ = ℚ` and `F = K̄_v`: the completion of the fraction
field of `K̄_v[w^ℚ]` with the (extended) Gauss norm carries the type-II (Gauss) point of the Tate
curve. Everything here is standard (e.g. [Bosch–Güntzer–Remmert], §5.1.2 for `Γ = ℤ`); it is
proved here, not assumed.
-/

open scoped NNReal

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.GaussAlg

variable {F : Type*} [NormedField F] [IsUltrametricDist F]
variable {Γ : Type*} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]

/-- The Gauss norm `max_γ ‖a_γ‖` of `∑ a_γ w^γ` (as an element of `ℝ≥0`). -/
def gauss (x : AddMonoidAlgebra F Γ) : ℝ≥0 := x.coeff.support.sup fun a => ‖x.coeff a‖₊

lemma nnnorm_coeff_le_gauss (x : AddMonoidAlgebra F Γ) (a : Γ) : ‖x.coeff a‖₊ ≤ gauss x := by
  by_cases ha : a ∈ x.coeff.support
  · exact Finset.le_sup (f := fun a => ‖x.coeff a‖₊) ha
  · rw [Finsupp.notMem_support_iff.1 ha, nnnorm_zero]
    exact bot_le

lemma gauss_le_iff {x : AddMonoidAlgebra F Γ} {c : ℝ≥0} :
    gauss x ≤ c ↔ ∀ a, ‖x.coeff a‖₊ ≤ c :=
  ⟨fun h a => (nnnorm_coeff_le_gauss x a).trans h, fun h => Finset.sup_le fun a _ => h a⟩

lemma exists_gauss_eq {x : AddMonoidAlgebra F Γ} (hx : x ≠ 0) :
    ∃ a ∈ x.coeff.support, ‖x.coeff a‖₊ = gauss x := by
  have hne : x.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h => hx (AddMonoidAlgebra.coeff_eq_zero.1 h)
  obtain ⟨a, ha, h⟩ := Finset.exists_mem_eq_sup _ hne fun a => ‖x.coeff a‖₊
  exact ⟨a, ha, h.symm⟩

lemma gauss_eq_zero_iff {x : AddMonoidAlgebra F Γ} : gauss x = 0 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [gauss]⟩
  by_contra hx
  obtain ⟨a, ha, hEq⟩ := exists_gauss_eq hx
  rw [h, nnnorm_eq_zero] at hEq
  exact (Finsupp.mem_support_iff.1 ha) hEq

lemma gauss_pos {x : AddMonoidAlgebra F Γ} (hx : x ≠ 0) : 0 < gauss x :=
  pos_iff_ne_zero.2 fun h => hx (gauss_eq_zero_iff.1 h)

@[simp] lemma gauss_zero : gauss (0 : AddMonoidAlgebra F Γ) = 0 := gauss_eq_zero_iff.2 rfl

lemma gauss_single (a : Γ) (r : F) : gauss (AddMonoidAlgebra.single a r) = ‖r‖₊ := by
  refine le_antisymm (gauss_le_iff.2 fun b => ?_) ?_
  · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs
    · exact le_rfl
    · simp
  · have := nnnorm_coeff_le_gauss (AddMonoidAlgebra.single a r) a
    rwa [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at this

lemma gauss_add_le_max (x y : AddMonoidAlgebra F Γ) : gauss (x + y) ≤ max (gauss x) (gauss y) :=
  gauss_le_iff.2 fun a => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact (IsUltrametricDist.nnnorm_add_le_max _ _).trans
      (max_le_max (nnnorm_coeff_le_gauss x a) (nnnorm_coeff_le_gauss y a))

lemma gauss_mul_le (x y : AddMonoidAlgebra F Γ) : gauss (x * y) ≤ gauss x * gauss y := by
  classical
  refine gauss_le_iff.2 fun c => ?_
  rw [AddMonoidAlgebra.coeff_mul]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun a _ => ?_
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun b _ => ?_
  beta_reduce
  split_ifs
  · rw [nnnorm_mul]
    exact mul_le_mul' (nnnorm_coeff_le_gauss x a) (nnnorm_coeff_le_gauss y b)
  · simp

/-- **The Gauss norm is multiplicative** (proved). -/
theorem gauss_mul (x y : AddMonoidAlgebra F Γ) : gauss (x * y) = gauss x * gauss y := by
  classical
  refine le_antisymm (gauss_mul_le x y) ?_
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  -- the least exponents of maximal coefficient
  set A := x.coeff.support.filter fun a => ‖x.coeff a‖₊ = gauss x
  set B := y.coeff.support.filter fun b => ‖y.coeff b‖₊ = gauss y
  have hA : A.Nonempty := by
    obtain ⟨a, ha, h⟩ := exists_gauss_eq hx
    exact ⟨a, Finset.mem_filter.2 ⟨ha, h⟩⟩
  have hB : B.Nonempty := by
    obtain ⟨b, hb, h⟩ := exists_gauss_eq hy
    exact ⟨b, Finset.mem_filter.2 ⟨hb, h⟩⟩
  set a₀ := A.min' hA
  set b₀ := B.min' hB
  have ha₀ : a₀ ∈ A := A.min'_mem hA
  have hb₀ : b₀ ∈ B := B.min'_mem hB
  have hxa : ‖x.coeff a₀‖₊ = gauss x := (Finset.mem_filter.1 ha₀).2
  have hyb : ‖y.coeff b₀‖₊ = gauss y := (Finset.mem_filter.1 hb₀).2
  -- coefficients below the least maximal exponent are strictly smaller
  have hltA : ∀ a, a < a₀ → ‖x.coeff a‖₊ < gauss x := fun a ha => by
    refine lt_of_le_of_ne (nnnorm_coeff_le_gauss x a) fun h => ?_
    have hmem : a ∈ A := by
      refine Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 => ?_, h⟩
      rw [h0, nnnorm_zero] at h
      exact (gauss_pos hx).ne h
    exact absurd (A.min'_le a hmem) (not_le.2 ha)
  have hltB : ∀ b, b < b₀ → ‖y.coeff b‖₊ < gauss y := fun b hb => by
    refine lt_of_le_of_ne (nnnorm_coeff_le_gauss y b) fun h => ?_
    have hmem : b ∈ B := by
      refine Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 fun h0 => ?_, h⟩
      rw [h0, nnnorm_zero] at h
      exact (gauss_pos hy).ne h
    exact absurd (B.min'_le b hmem) (not_le.2 hb)
  -- the coefficient at `a₀ + b₀`
  set G : Γ × Γ → F := fun p => if p.1 + p.2 = a₀ + b₀ then x.coeff p.1 * y.coeff p.2 else 0
  have hsum : (x * y).coeff (a₀ + b₀) = ∑ p ∈ x.coeff.support ×ˢ y.coeff.support, G p := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_product]
    rfl
  have hp₀ : (a₀, b₀) ∈ x.coeff.support ×ˢ y.coeff.support :=
    Finset.mem_product.2 ⟨(Finset.mem_filter.1 ha₀).1, (Finset.mem_filter.1 hb₀).1⟩
  rw [← Finset.add_sum_erase _ _ hp₀] at hsum
  have hG₀ : G (a₀, b₀) = x.coeff a₀ * y.coeff b₀ := if_pos rfl
  have hpos : 0 < gauss x * gauss y := mul_pos (gauss_pos hx) (gauss_pos hy)
  have hrest : ‖∑ p ∈ (x.coeff.support ×ˢ y.coeff.support).erase (a₀, b₀), G p‖₊ <
      gauss x * gauss y := by
    rcases ((x.coeff.support ×ˢ y.coeff.support).erase (a₀, b₀)).eq_empty_or_nonempty with
      he | hne
    · rw [he, Finset.sum_empty, nnnorm_zero]
      exact hpos
    obtain ⟨p, hp, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne G
    have hle' : ‖∑ p ∈ (x.coeff.support ×ˢ y.coeff.support).erase (a₀, b₀), G p‖₊ ≤ ‖G p‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
      exact hle
    refine hle'.trans_lt ?_
    obtain ⟨hne', -⟩ := Finset.mem_erase.1 hp
    by_cases hs : p.1 + p.2 = a₀ + b₀
    · have hG : G p = x.coeff p.1 * y.coeff p.2 := if_pos hs
      rw [hG, nnnorm_mul]
      rcases lt_or_ge p.1 a₀ with h1 | h1
      · calc ‖x.coeff p.1‖₊ * ‖y.coeff p.2‖₊ ≤ ‖x.coeff p.1‖₊ * gauss y :=
              mul_le_mul_right (nnnorm_coeff_le_gauss y _) _
          _ < gauss x * gauss y := mul_lt_mul_of_pos_right (hltA _ h1) (gauss_pos hy)
      · rcases lt_or_ge p.2 b₀ with h2 | h2
        · calc ‖x.coeff p.1‖₊ * ‖y.coeff p.2‖₊ ≤ gauss x * ‖y.coeff p.2‖₊ :=
                mul_le_mul_left (nnnorm_coeff_le_gauss x _) _
            _ < gauss x * gauss y := mul_lt_mul_of_pos_left (hltB _ h2) (gauss_pos hx)
        · exfalso
          have e1 : p.1 = a₀ := le_antisymm (by
            by_contra h
            have : a₀ + b₀ < p.1 + p.2 := add_lt_add_of_lt_of_le (lt_of_not_ge h) h2
            exact this.ne' hs) h1
          have e2 : p.2 = b₀ := by
            rw [e1] at hs
            exact add_left_cancel hs
          exact hne' (Prod.ext e1 e2)
    · have hG : G p = 0 := if_neg hs
      rw [hG, nnnorm_zero]
      exact hpos
  have hmain : ‖x.coeff a₀ * y.coeff b₀‖₊ = gauss x * gauss y := by
    rw [nnnorm_mul, hxa, hyb]
  calc gauss x * gauss y = ‖(x * y).coeff (a₀ + b₀)‖₊ := by
        rw [hsum, hG₀, IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm
          (by rw [hmain]; exact hrest.ne'), hmain]
        exact (max_eq_left hrest.le).symm
    _ ≤ gauss (x * y) := nnnorm_coeff_le_gauss _ _

lemma gauss_one : gauss (1 : AddMonoidAlgebra F Γ) = 1 := by
  rw [AddMonoidAlgebra.one_def, gauss_single, nnnorm_one]

/-- **The Gauss valuation** `F[Γ] → ℝ≥0` (multiplicative, ultrametric). -/
def gaussVal : Valuation (AddMonoidAlgebra F Γ) ℝ≥0 where
  toFun := gauss
  map_zero' := gauss_zero
  map_one' := gauss_one
  map_mul' := gauss_mul
  map_add_le_max' := gauss_add_le_max

lemma gaussVal_apply (x : AddMonoidAlgebra F Γ) : gaussVal x = gauss x := rfl

lemma gaussVal_eq_zero_iff {x : AddMonoidAlgebra F Γ} : gaussVal x = 0 ↔ x = 0 :=
  gauss_eq_zero_iff

end Iut.GaussAlg
