/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.Values
import Mathlib.NumberTheory.LocalField.Basic
import Iut.Concrete.LocalConstruct.LocalField

/-!
# Values of κ-coric functions over `(F_mod)_v` (IUT I, Rem. 3.1.7 (ii), local case) (WP-KAPPA2)

**Paper.** IUT I, Remark 3.1.7 (ii) (`references/iut1.txt` l.4001–4012): "it follows immediately
from the elementary theory of polynomial functions on the affine line [i.e., `|C_L|`] over `L`
[together with "Hensel's lemma" — cf., e.g., the method of proof of [AbsTopII], Lemma 2.1] [...]
that every element of `L` [...] appears as a value of some κ-coric rational function on `C_L` at
some `L`- [...] valued point of `C_L` that is not critical." Here `L = (F_mod)_v`; the case
`L = F_mod` is `Kappa/Values.lean`.

## The construction (honesty requirement (1))

For `c = 1`, `f = 1`. For `c ≠ 1`: `f = f_sol(a, α) = 1 + α g(x)/(x - a)⁴` with `a ∈ {0, …, 3}`
not a root of `g` and `α = t^N ∈ F_mod` (`t` the inverse of a uniformizer, `N` large, `α` not the
exceptional value `alphaBad g a`). Then `f(b) = c` is the quartic `(b - a)⁴ = (α/(c - 1)) g(b)`;
with `M = α g₃/(c - 1)` and `b = M w` it becomes `(w - e)⁴ - w³ - e₂ w² - e₁ w - e₀ = 0` with
`e, e₀, e₁, e₂` of valuation `< 1`, which has a root `w` of valuation `1` by Hensel's lemma
(`hensel_quartic`: Mathlib's `HenselianRing` instance for the valuation ring of a non-archimedean
local field). The zeroes and the pole of `f` are algebraic over `ℚ` because `a, α ∈ F_mod`. The
construction uses `F_mod ⊆ (F_mod)_v ⊆ \bar{(F_mod)_v}`, the 2-torsion polynomial `g_L ∈ F_mod[x]`
and the valuation of `(F_mod)_v` only. As in `Kappa/Values.lean`, the point `b` is an
`L`-point of the coarse space `|C_L| = 𝔸¹_x`.

## Results (all **proved**, no named hypothesis)

* `hensel_quartic` (generic local field).
* `exists_value_eq_local` (generic: `F₀ ⊆ L` algebraic over `ℚ` with an element of valuation `> 1`).
* **`Genuine.exists_value_eq_FmodV`**: the claim of the paper for `L = (F_mod)_v`, with
  `M^κ_v = MKappaV D v` (`Kappa/Genuine.lean`); `exists_one_lt_valuation`.

## Not done

* `L^□` (a solvably closed field between `L` and `\bar{L}`; the paper uses `f_sol` and the
  solvability of `S₄`).
-/

open Polynomial ValuativeRel

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Kappa.Local

variable {L : Type*} [Field L] [ValuativeRel L] [UniformSpace L] [IsUniformAddGroup L]
  [IsNonarchimedeanLocalField L]

lemma mem_maximalIdeal_iff {x : 𝒪[L]} : x ∈ 𝓂[L] ↔ valuation L x < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact Valuation.Integer.not_isUnit_iff_valuation_lt_one

/-- **Hensel's lemma for the quartic `(w - e)⁴ - w³ - e₂ w² - e₁ w - e₀`** with `e, e₀, e₁, e₂` of
valuation `< 1`: it is `≡ w³ (w - 1)` modulo the maximal ideal, so the simple root `1` of the
reduction lifts to a root `w` with `v(w) = 1`. Proved (Mathlib's `HenselianRing` instance for the
valuation ring of a non-archimedean local field). -/
theorem hensel_quartic (e e₂ e₁ e₀ : L) (he : valuation L e < 1) (h₂ : valuation L e₂ < 1)
    (h₁ : valuation L e₁ < 1) (h₀ : valuation L e₀ < 1) :
    ∃ w : L, valuation L w = 1 ∧ (w - e) ^ 4 - w ^ 3 - e₂ * w ^ 2 - e₁ * w - e₀ = 0 := by
  let E : 𝒪[L] := ⟨e, he.le⟩
  let E₂ : 𝒪[L] := ⟨e₂, h₂.le⟩
  let E₁ : 𝒪[L] := ⟨e₁, h₁.le⟩
  let E₀ : 𝒪[L] := ⟨e₀, h₀.le⟩
  have hE : E ∈ 𝓂[L] := mem_maximalIdeal_iff.2 he
  have hE₂ : E₂ ∈ 𝓂[L] := mem_maximalIdeal_iff.2 h₂
  have hE₁ : E₁ ∈ 𝓂[L] := mem_maximalIdeal_iff.2 h₁
  have hE₀ : E₀ ∈ 𝓂[L] := mem_maximalIdeal_iff.2 h₀
  let q : (𝒪[L])[X] := X ^ 3 + C E₂ * X ^ 2 + C E₁ * X + C E₀
  let f : (𝒪[L])[X] := (X - C E) ^ 4 - q
  have hq : q.degree < 4 := by
    have : q.degree ≤ 3 := by simp only [q]; compute_degree
    exact this.trans_lt (by norm_num)
  have hmon : f.Monic := by
    apply Monic.sub_of_left ((monic_X_sub_C E).pow 4)
    rw [degree_pow, degree_X_sub_C]
    simpa using hq
  have hf1 : f.eval 1 ∈ 𝓂[L] := by
    have e1 : f.eval 1 = E * (E ^ 3 - 4 * E ^ 2 + 6 * E - 4) - E₂ - E₁ - E₀ := by
      simp only [f, q, eval_sub, eval_pow, eval_X, eval_C, eval_add, eval_mul, one_pow, mul_one]
      ring
    rw [e1]
    exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hE) hE₂) hE₁)
      hE₀
  have hu : IsUnit (Ideal.Quotient.mk 𝓂[L] (f.derivative.eval 1)) := by
    have e1 : f.derivative.eval 1 - 1 =
        E * (-4 * E ^ 2 + 12 * E - 12) - 2 * E₂ - E₁ := by
      simp only [f, q, derivative_sub, derivative_pow, derivative_add,
        derivative_mul, derivative_C, derivative_X, eval_sub, eval_add, eval_mul, eval_pow,
        eval_X, eval_C, eval_one, eval_zero, one_pow, mul_one, zero_mul, add_zero,
        Nat.cast_ofNat]
      ring
    have hm : f.derivative.eval 1 - 1 ∈ 𝓂[L] := by
      rw [e1]
      exact Ideal.sub_mem _ (Ideal.sub_mem _ (Ideal.mul_mem_right _ _ hE)
        (Ideal.mul_mem_left _ _ hE₂)) hE₁
    rw [Ideal.Quotient.eq.2 hm, map_one]
    exact isUnit_one
  obtain ⟨a, ha, ha1⟩ := HenselianRing.is_henselian f hmon 1 hf1 hu
  refine ⟨a, ?_, ?_⟩
  · have hv : valuation L ((a : L) - 1) < 1 := by
      have := mem_maximalIdeal_iff.1 ha1
      simpa using this
    have : (a : L) = 1 + ((a : L) - 1) := by ring
    rw [this, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one])]
    exact map_one _
  · have h0 := congrArg Subtype.val ha.eq_zero
    simp only [f, q, eval_sub, eval_pow, eval_X, eval_C, eval_add, eval_mul] at h0
    simp only [E, E₂, E₁, E₀] at h0
    push_cast at h0
    linear_combination h0

/-- **Every element of a non-archimedean local field `L` is a value of a κ-coric function defined
over a subfield `F₀ ⊆ L` algebraic over `ℚ`** (generic form of IUT I, Rem. 3.1.7 (ii) for
`L = (F_mod)_v`): `ι₀ : F₀ → L`, `j : L → \bar{L}`, `g ∈ F₀[x]` of degree `3`, and some `t ∈ F₀`
with `v(t) > 1`. For every `c ∈ L` there are `f₀ ∈ F₀(x)` and `b ∈ L` with `g(b) ≠ 0` such that
the image `f` of `f₀` in `\bar{L}(x)` is κ-coric for `g`, regular at `b`, and `f(b) = c`.
Proved: `f₀ = f_sol(a, α) = 1 + α g/(x - a)⁴` with `α = t^N` of large valuation; `f(b) = c` is the
quartic `(b - a)⁴ = (α/(c - 1)) g(b)`, whose root of large valuation exists by Hensel's lemma
(`hensel_quartic`) — "the method of proof of [AbsTopII], Lemma 2.1" in the paper. -/
theorem exists_value_eq_local {F₀ Lb : Type*} [Field F₀] [Field Lb] [IsAlgClosed Lb] [CharZero Lb]
    (ι₀ : F₀ →+* L) (j : L →+* Lb) (gL : F₀[X]) (hg3 : gL.natDegree = 3)
    (halg : ∀ x : F₀, IsAlgebraic ℚ (j (ι₀ x))) {t : F₀} (ht : 1 < valuation L (ι₀ t)) (c : L) :
    ∃ f₀ : RatFunc F₀, ∃ b : L, IsKappaCoric (gL.map (j.comp ι₀)) (mapL (j.comp ι₀) f₀) ∧
      ¬ (gL.map (j.comp ι₀)).IsRoot (j b) ∧ 0 ≤ ordAt (j b) (mapL (j.comp ι₀) f₀) ∧
      value (j b) (mapL (j.comp ι₀) f₀) = j c := by
  haveI : CharZero L := RingHom.charZero j
  haveI : CharZero F₀ := RingHom.charZero ι₀
  set ι := j.comp ι₀ with hι
  have hg0 : gL ≠ 0 := by rintro rfl; simp at hg3
  have hk3 : (gL.map ι).natDegree = 3 := by
    rw [natDegree_map_eq_of_injective ι.injective, hg3]
  have hgl : gL.map ι ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ Lb) Lb) :=
    lifts_of_coeff_isAlgebraic fun n => by rw [coeff_map]; exact halg _
  obtain ⟨a, -, hga⟩ := exists_nat_not_root hg0 hg3.le
  have evalι : ∀ (x : F₀) , (gL.map ι).eval (ι x) = ι (gL.eval x) := fun x => by
    rw [eval_map, eval₂_at_apply]
  set g' : L[X] := gL.map ι₀ with hg'
  have evalj : ∀ y : L, (gL.map ι).eval (j y) = j (g'.eval y) := fun y => by
    rw [hι, ← Polynomial.map_map, eval_map, eval₂_at_apply]
  by_cases hc : c = 1
  · -- `f = 1`
    subst hc
    refine ⟨1, ι₀ a, ?_, ?_, ?_, ?_⟩
    · rw [map_one, ← RatFunc.C.map_one]
      exact IsKappaCoric.C_of_isOfFinOrder IsOfFinOrder.one
    · rw [IsRoot.def, evalj, hg', eval_map, eval₂_at_apply]
      simpa using hga
    · rw [map_one, ordAt_one]
    · rw [map_one, value_one, map_one]
  -- `c ≠ 1`
  have hd : c - 1 ≠ 0 := sub_ne_zero.2 hc
  have hg'3 : g'.natDegree = 3 := by rw [hg', natDegree_map_eq_of_injective ι₀.injective, hg3]
  have hg30 : g'.coeff 3 ≠ 0 := by
    have h0 : g' ≠ 0 := by intro h; rw [h, natDegree_zero] at hg'3; omega
    have := leadingCoeff_ne_zero.2 h0
    rwa [leadingCoeff, hg'3] at this
  have heval : ∀ y : L, g'.eval y =
      g'.coeff 3 * y ^ 3 + g'.coeff 2 * y ^ 2 + g'.coeff 1 * y + g'.coeff 0 := by
    intro y
    rw [eval_eq_sum_range, hg'3]
    simp [Finset.sum_range_succ]
    ring
  set v := valuation L with hv
  set R₀ : ValueGroupWithZero L := max 1 (max (v (a : L)) (max (v (g'.coeff 2 / g'.coeff 3))
    (max (v (g'.coeff 1 / g'.coeff 3)) (v (g'.coeff 0 / g'.coeff 3))))) with hR₀
  set C₀ : ValueGroupWithZero L := v (g'.coeff 3 / (c - 1)) with hC₀def
  have hC₀ : C₀ ≠ 0 := by
    rw [hC₀def, Ne, map_eq_zero]; exact div_ne_zero hg30 hd
  have hvt0 : v (ι₀ t) ≠ 0 := ne_of_gt (lt_trans zero_lt_one ht)
  obtain ⟨N, hN⟩ := MulArchimedean.arch (R₀ * C₀⁻¹) ht
  -- two candidates, at least one of which avoids `alphaBad`
  have hcand : ∀ m, N < m → R₀ * C₀⁻¹ < v (ι₀ (t ^ m)) := by
    intro m hm
    rw [map_pow, map_pow]
    calc R₀ * C₀⁻¹ ≤ v (ι₀ t) ^ N := hN
      _ < v (ι₀ t) ^ m := pow_lt_pow_right₀ ht hm
  obtain ⟨α, hαN, hαbad⟩ : ∃ α : F₀, R₀ * C₀⁻¹ < v (ι₀ α) ∧ α ≠ alphaBad gL a := by
    by_cases h1 : t ^ (N + 1) = alphaBad gL a
    · refine ⟨t ^ (N + 2), hcand _ (by omega), fun h2 => ?_⟩
      have ht0 : t ≠ 0 := by rintro rfl; simp at ht
      have : t ^ (N + 1) * t = t ^ (N + 1) * 1 := by rw [mul_one, ← pow_succ, h1, h2]
      have ht1 := mul_left_cancel₀ (pow_ne_zero _ ht0) this
      rw [ht1, map_one, map_one] at ht
      exact lt_irrefl _ ht
    · exact ⟨t ^ (N + 1), hcand _ (by omega), h1⟩
  have hα0 : α ≠ 0 := by
    rintro rfl; rw [map_zero, map_zero] at hαN; exact absurd hαN (not_lt.2 zero_le)
  set M : L := ι₀ α * g'.coeff 3 / (c - 1) with hM
  have hM0 : M ≠ 0 := div_ne_zero (mul_ne_zero ((map_ne_zero ι₀).2 hα0) hg30) hd
  have hvM : R₀ < v M := by
    have : v M = v (ι₀ α) * C₀ := by rw [hM, hC₀def, mul_div_assoc, map_mul]
    rw [this]
    have h := mul_lt_mul_of_pos_right hαN (zero_lt_iff.2 hC₀)
    rwa [mul_assoc, inv_mul_cancel₀ hC₀, mul_one] at h
  have h1M : 1 < v M := lt_of_le_of_lt (le_max_left _ _) hvM
  have hvM0 : v M ≠ 0 := ne_of_gt (lt_trans zero_lt_one h1M)
  have hle : ∀ x : L, v x ≤ R₀ → ∀ k : ℕ, 0 < k → v (x / M ^ k) < 1 := by
    intro x hx k hk
    rw [map_div₀, map_pow, div_lt_one₀ (pow_pos (zero_lt_iff.2 hvM0) k)]
    calc v x ≤ R₀ := hx
      _ < v M := hvM
      _ = v M ^ 1 := (pow_one _).symm
      _ ≤ v M ^ k := pow_le_pow_right₀ h1M.le hk
  have hR1 : v (a : L) ≤ R₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR2 : v (g'.coeff 2 / g'.coeff 3) ≤ R₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hR3 : v (g'.coeff 1 / g'.coeff 3) ≤ R₀ :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
  have hR4 : v (g'.coeff 0 / g'.coeff 3) ≤ R₀ :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_right _ _)
  obtain ⟨w, hw1, hw⟩ := hensel_quartic ((a : L) / M ^ 1) (g'.coeff 2 / g'.coeff 3 / M ^ 1)
    (g'.coeff 1 / g'.coeff 3 / M ^ 2) (g'.coeff 0 / g'.coeff 3 / M ^ 3)
    (hle _ hR1 1 one_pos) (hle _ hR2 1 one_pos) (hle _ hR3 2 two_pos) (hle _ hR4 3 (by norm_num))
  set b : L := M * w with hb
  -- `(b - a)⁴ = (M / g₃) g(b)`
  have hkey : (b - a) ^ 4 = M / g'.coeff 3 * g'.eval b := by
    rw [heval]
    have : (b - a) ^ 4 - M / g'.coeff 3 * (g'.coeff 3 * b ^ 3 + g'.coeff 2 * b ^ 2 +
        g'.coeff 1 * b + g'.coeff 0) = M ^ 4 * ((w - (a : L) / M ^ 1) ^ 4 - w ^ 3 -
          g'.coeff 2 / g'.coeff 3 / M ^ 1 * w ^ 2 - g'.coeff 1 / g'.coeff 3 / M ^ 2 * w -
          g'.coeff 0 / g'.coeff 3 / M ^ 3) := by
      rw [hb]; field_simp; ring
    rw [hw, mul_zero, sub_eq_zero] at this
    exact this
  have hvb : v b = v M := by rw [hb, map_mul, hw1, mul_one]
  have hba : b ≠ (a : L) := by
    intro h
    have : v M ≤ R₀ := by rw [← hvb, h]; exact hR1
    exact absurd hvM (not_lt.2 this)
  have hba0 : (b - a) ^ 4 ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hba)
  have hgb : g'.eval b ≠ 0 := by
    intro h; rw [h, mul_zero] at hkey; exact hba0 hkey
  -- `(b - a)⁴ + α g(b) = c (b - a)⁴`
  have hcb : (b - a) ^ 4 + ι₀ α * g'.eval b = c * (b - a) ^ 4 := by
    have h2 : M / g'.coeff 3 = ι₀ α / (c - 1) := by
      rw [hM]; field_simp
    rw [h2] at hkey
    have : ι₀ α * g'.eval b = (c - 1) * (b - a) ^ 4 := by
      rw [hkey]; field_simp
    rw [this]; ring
  have hjb : j b ≠ ι a := by
    intro h; apply hba; apply j.injective; rw [h, hι, RingHom.comp_apply, map_natCast, map_natCast]
  refine ⟨fsol gL a α, b, ?_, ?_, ?_, ?_⟩
  · rw [map_fsol]
    have hga' : (gL.map ι).eval (ι a) ≠ 0 := by
      rw [evalι]; exact (map_ne_zero ι).2 (by simpa using hga)
    refine (isKappaCoric_fsol_of_two_roots hk3 (by simpa using hga') (halg _)
      ((map_ne_zero ι).2 hα0) (halg _) hgl
      (exists_two_roots_of_ne_alphaBad hk3 _ ((map_ne_zero ι).2 hα0) ?_)).1
    rw [show j (ι₀ (a : F₀)) = ι (a : F₀) from rfl, alphaBad_map]
    exact fun h => hαbad (ι.injective h)
  · rw [IsRoot.def, evalj]; exact (map_ne_zero j).2 hgb
  · rw [map_fsol, show ι (a : F₀) = ((a : ℕ) : Lb) by simp]
    rw [ordAt_fsol_of_ne hk3 (by simpa using hjb)]
    positivity
  · rw [map_fsol, value_fsol (by simpa using hjb), evalj]
    have e1 : ι (a : F₀) = j (a : L) := by simp
    have e2 : ι α = j (ι₀ α) := rfl
    rw [e1, e2, ← map_sub, ← map_pow, ← map_mul, ← map_add, hcb, map_mul, mul_div_assoc,
      div_self ((map_ne_zero j).2 hba0), mul_one]

end Iut.Multiradial.Kappa.Local

namespace Iut.Multiradial.Kappa.Genuine

open Local IsDedekindDomain

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace (Fmod D))

/-- **`F_mod` has elements of valuation `> 1` in `(F_mod)_v`** (the inverse of a uniformizer).
Proved. -/
theorem exists_one_lt_valuation :
    ∃ t : Fmod D, 1 < ValuativeRel.valuation (FmodV D v) (algebraMap (Fmod D) (FmodV D v) t) := by
  obtain ⟨π, hπ⟩ := v.maximalIdeal.valuation_exists_uniformizer (Fmod D)
  refine ⟨π⁻¹, ?_⟩
  rw [← (ValuativeRel.valuation (FmodV D v)).one_vlt_iff,
    (Valued.v : Valuation (FmodV D v) _).one_vlt_iff, map_inv₀, map_inv₀]
  change 1 < (Valued.v ((π : Fmod D) : FmodV D v))⁻¹
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ]
  decide

/-- **IUT I, Rem. 3.1.7 (ii), for `L = (F_mod)_v` of the genuine initial Θ-data: "every element of
`L` appears as a value of some κ-coric rational function on `C_L` at some `L`-valued point of
`C_L` that is not critical"** (`\bar{L} = AlgebraicClosure (F_mod)_v`, `g = gModV D v`). For
every `c ∈ (F_mod)_v` there are `f₀ ∈ F_mod(x)` and `b ∈ (F_mod)_v`, not a root of `g`, such that
the image of `f₀` lies in `M^κ_v = MKappaV D v`, is regular at `b` and takes the value `c` there;
`f₀` is even defined over `F_mod` (the paper asks for `L_C = (F_mod)_v(x)`). Proved, no named hypothesis
(`exists_value_eq_local`, Hensel's lemma for `(F_mod)_v` from Mathlib). -/
theorem exists_value_eq_FmodV (c : FmodV D v) :
    ∃ f₀ : RatFunc (Fmod D), ∃ b : FmodV D v, mapL (ιV D v) f₀ ∈ MKappaV D v ∧
      ¬ (gModV D v).IsRoot (algebraMap (FmodV D v) (FmodVbar D v) b) ∧
      0 ≤ ordAt (algebraMap (FmodV D v) (FmodVbar D v) b) (mapL (ιV D v) f₀) ∧
      value (algebraMap (FmodV D v) (FmodVbar D v) b) (mapL (ιV D v) f₀) =
        algebraMap (FmodV D v) (FmodVbar D v) c := by
  obtain ⟨t, ht⟩ := exists_one_lt_valuation D v
  exact exists_value_eq_local (algebraMap (Fmod D) (FmodV D v))
    (algebraMap (FmodV D v) (FmodVbar D v)) (gL D) (natDegree_gL D)
    (fun x => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom (ιV D v).toRatAlgHom) ht c

end Iut.Multiradial.Kappa.Genuine
