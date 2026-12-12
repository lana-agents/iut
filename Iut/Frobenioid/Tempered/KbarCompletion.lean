/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Frobenioid.Tempered.EllDiv
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-!
# The completion `𝕂` of `k̄` (MR18, wave 1 T5)

`TateGalSigma`, `TateFrobK` and `PivTateFrob` work with an analytic field `𝕂 ⊇ k` given as a
parameter: a complete nonarchimedean field with an isometric `k`-algebra structure, a dense
`k`-embedding `ι : k̄ → 𝕂` of the algebraic closure `k̄ = kbar k Ω` of `k` in `Ω`, and
`ValueGroupRat` (the values of `𝕂` lie in `‖q‖^ℚ`). This file builds the intended instance,
following Mathlib's `ℂ_p` (`Mathlib/NumberTheory/Padics/Complex.lean`), for any complete
nonarchimedean field `k`:

* `KbarSp k Ω`: `k̄` with the spectral norm (Mathlib `spectralNorm.normedField`), a normed
  `k`-algebra (the norm extends the norm of `k`), ultrametric;
* **`KbarCompl k Ω`** `= 𝕂`: its completion, a complete, ultrametric, nontrivially normed field
  and a normed `k`-algebra (`NormedAlgebra k 𝕂`);
* **`kbarToCompl k Ω : k̄ →ₐ[k] 𝕂`**, with `denseRange_kbarToCompl` and
  `norm_kbarToCompl` (`‖ι y‖ = spectralNorm k k̄ y`);
* **`valueGroupRat_kbarCompl`**: `ValueGroupRat t` for a Tate parameter `t` of `𝕂` with
  `q = q₀ ∈ k`, as soon as the values of `k^×` lie in `‖q₀‖^ℚ` (`‖y‖ = ‖a₀‖^{1/d}` for the
  minimal polynomial of `y ∈ k̄`, density and the ultrametric inequality);
* `adicCompletion_logb_rat`: the values of `K_v^×` lie in `‖q₀‖^ℚ` for every `q₀` with
  `0 < ‖q₀‖ < 1`, for the completion `K_v` of a number field at a finite place (the norm is
  `N(v)^{ℤ}`).
-/

noncomputable section

namespace Iut.Frobenioid.BAn

open TateCurvesTheta

universe u

section KbarCompl

variable (k : Type u) [NontriviallyNormedField k] [CompleteSpace k] [IsUltrametricDist k]
  (Ω : Type u) [Field Ω] [Algebra k Ω]

/-- **`k̄` with the spectral norm**: a type synonym of `k̄ = algebraicClosure k Ω` (the algebraic
closure of `k` in `Ω`, `KummerTheory.Curve.kbar k Ω`), so that the norm is not an instance on
`k̄` itself. -/
def KbarSp : Type u := algebraicClosure k Ω

instance : Field (KbarSp k Ω) := inferInstanceAs (Field (algebraicClosure k Ω))

instance : Algebra k (KbarSp k Ω) := inferInstanceAs (Algebra k (algebraicClosure k Ω))

instance : Algebra.IsAlgebraic k (KbarSp k Ω) :=
  inferInstanceAs (Algebra.IsAlgebraic k (algebraicClosure k Ω))

/-- The spectral norm on `k̄`. -/
instance KbarSp.normedField : NormedField (KbarSp k Ω) := spectralNorm.normedField k _

/-- `k̄` is a normed `k`-algebra (the spectral norm extends the norm of `k`). -/
instance KbarSp.normedAlgebra : NormedAlgebra k (KbarSp k Ω) := spectralNorm.normedAlgebra k _

instance : IsUltrametricDist (KbarSp k Ω) := IsUltrametricDist.of_normedAlgebra k

instance : UniformContinuousConstSMul k (KbarSp k Ω) :=
  uniformContinuousConstSMul_of_continuousConstSMul k _

/-- The identification `algebraicClosure k Ω ≃ₐ[k] KbarSp k Ω`. -/
def KbarSp.equiv : algebraicClosure k Ω ≃ₐ[k] KbarSp k Ω := AlgEquiv.refl

lemma KbarSp.norm_equiv (y : algebraicClosure k Ω) :
    ‖KbarSp.equiv k Ω y‖ = spectralNorm k (algebraicClosure k Ω) y :=
  rfl

/-- **`𝕂 = ` the completion of `k̄`** for the spectral norm. -/
abbrev KbarCompl : Type u := UniformSpace.Completion (KbarSp k Ω)

instance : IsUltrametricDist (KbarCompl k Ω) := IsUltrametricDist.of_normedAlgebra k

instance : NontriviallyNormedField (KbarCompl k Ω) :=
  { (inferInstance : NormedField (KbarCompl k Ω)) with
    non_trivial := by
      obtain ⟨x, hx⟩ := NontriviallyNormedField.non_trivial (α := k)
      refine ⟨algebraMap k (KbarCompl k Ω) x, ?_⟩
      rwa [norm_algebraMap'] }

example : CompleteSpace (KbarCompl k Ω) := inferInstance

example : NormedAlgebra k (KbarCompl k Ω) := inferInstance

/-- **The dense embedding `ι : k̄ →ₐ[k] 𝕂`.** -/
def kbarToCompl : algebraicClosure k Ω →ₐ[k] KbarCompl k Ω where
  __ := (UniformSpace.Completion.coeRingHom : KbarSp k Ω →+* KbarCompl k Ω).comp
    (KbarSp.equiv k Ω).toRingEquiv.toRingHom
  commutes' _ := rfl

lemma kbarToCompl_apply (y : algebraicClosure k Ω) :
    kbarToCompl k Ω y = ((KbarSp.equiv k Ω y : KbarSp k Ω) : KbarCompl k Ω) := rfl

theorem denseRange_kbarToCompl : DenseRange (kbarToCompl k Ω) :=
  UniformSpace.Completion.denseRange_coe.comp (KbarSp.equiv k Ω).surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

/-- **`‖ι y‖` is the spectral norm of `y`.** -/
theorem norm_kbarToCompl (y : algebraicClosure k Ω) :
    ‖kbarToCompl k Ω y‖ = spectralNorm k (algebraicClosure k Ω) y := by
  rw [kbarToCompl_apply, UniformSpace.Completion.norm_coe]
  rfl

variable {k Ω}

/-- **Every nonzero `x ∈ 𝕂` has the norm of some nonzero `y ∈ k̄`** (density and the ultrametric
inequality). -/
theorem exists_norm_kbarToCompl_eq (x : KbarCompl k Ω) (hx : x ≠ 0) :
    ∃ y : algebraicClosure k Ω, y ≠ 0 ∧ ‖kbarToCompl k Ω y‖ = ‖x‖ := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨y, hy⟩ := (denseRange_kbarToCompl k Ω).exists_dist_lt x hpos
  have hyx : ‖kbarToCompl k Ω y - x‖ < ‖x‖ := by rwa [← dist_eq_norm, dist_comm]
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyx
  refine ⟨y, hy0, ?_⟩
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hyx.ne'
  rw [add_sub_cancel, max_eq_left hyx.le] at h
  exact h

/-- **The value group of `𝕂` lies in `‖q₀‖^ℚ`** when that of `k` does. -/
theorem logb_rat_kbarCompl {q₀ : k} (hk : ∀ a : k, a ≠ 0 → ∃ m : ℚ, Real.logb ‖q₀‖ ‖a‖ = m)
    (x : KbarCompl k Ω) (hx : x ≠ 0) : ∃ m : ℚ, Real.logb ‖q₀‖ ‖x‖ = m := by
  obtain ⟨y, hy0, hy⟩ := exists_norm_kbarToCompl_eq x hx
  have hint : IsIntegral k y := (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have hc : (minpoly k y).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hy0
  obtain ⟨m, hm⟩ := hk _ hc
  refine ⟨(1 / (minpoly k y).natDegree : ℚ) * m, ?_⟩
  rw [← hy, norm_kbarToCompl, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow,
    Real.logb_rpow_eq_mul_logb_of_pos (norm_pos_iff.mpr hc), hm]
  push_cast
  ring

/-- **`ValueGroupRat t` for `𝕂`** when `q ∈ k` and the values of `k^×` lie in `‖q‖^ℚ`. -/
theorem valueGroupRat_kbarCompl (t : TateParameter (KbarCompl k Ω)) {q₀ : k}
    (hq₀ : algebraMap k (KbarCompl k Ω) q₀ = t.q)
    (hk : ∀ a : k, a ≠ 0 → ∃ m : ℚ, Real.logb ‖q₀‖ ‖a‖ = m) : ValueGroupRat t := by
  intro c hc
  rw [← hq₀, norm_algebraMap']
  exact logb_rat_kbarCompl hk c hc

end KbarCompl

/-! ### The value group of `K_v` -/

section Adic

open NumberField IsDedekindDomain

variable {F : Type*} [Field F] [NumberField F] (w : HeightOneSpectrum (RingOfIntegers F))

/-- **The norm of a nonzero element of `K_v` is an integral power of `N(v)`.** -/
theorem adicCompletion_norm_eq_zpow {x : w.adicCompletion F} (hx : x ≠ 0) :
    ∃ n : ℤ, ‖x‖ = (Ideal.absNorm w.asIdeal : ℝ) ^ n := by
  have hv : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  refine ⟨(WithZero.unzero hv).toAdd, ?_⟩
  rw [FinitePlace.norm_def, WithZeroMulInt.toNNReal_neg_apply _ hv]
  push_cast
  rfl

/-- **The values of `K_v^×` lie in `‖q₀‖^ℚ`** for every `q₀` with `0 < ‖q₀‖ < 1`. -/
theorem adicCompletion_logb_rat {q₀ : w.adicCompletion F} (hq₀ : q₀ ≠ 0) (hq₁ : ‖q₀‖ < 1)
    (a : w.adicCompletion F) (ha : a ≠ 0) : ∃ m : ℚ, Real.logb ‖q₀‖ ‖a‖ = m := by
  obtain ⟨n, hn⟩ := adicCompletion_norm_eq_zpow w ha
  obtain ⟨n₀, hn₀⟩ := adicCompletion_norm_eq_zpow w hq₀
  have he : (1 : ℝ) < Ideal.absNorm w.asIdeal := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm w
  have hlog : 0 < Real.log (Ideal.absNorm w.asIdeal : ℝ) := Real.log_pos he
  have hn₀0 : n₀ ≠ 0 := by
    rintro rfl
    rw [hn₀, zpow_zero] at hq₁
    exact lt_irrefl _ hq₁
  refine ⟨(n : ℚ) / n₀, ?_⟩
  rw [Real.logb, hn, hn₀, Real.log_zpow, Real.log_zpow]
  push_cast
  field_simp

end Adic

end Iut.Frobenioid.BAn
