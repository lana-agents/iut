/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.Genuine

/-!
# Every element of `F_mod` is a value of a κ-coric function (IUT I, Rem. 3.1.7 (ii)) (WP-KAPPA2)

**Paper.** IUT I, Remark 3.1.7 (ii) (`references/iut1.txt` l.3994–4012):

> "In particular, it follows immediately from the elementary theory of polynomial functions on
> the affine line [i.e., `|C_L|`] over `L` [together with "Hensel's lemma" — cf., e.g., the method
> of proof of [AbsTopII], Lemma 2.1] (respectively, from the existence of `f_sol` [together with
> the well-known fact that the symmetric group on 4 letters is solvable]) that
>
>   every element of `L` (respectively, `L^□`) appears as a value of some κ-coric rational
>   function on `C_L` at some `L`- (respectively, `L^□`-) valued point of `C_L` that is not
>   critical."

Here `L = F_mod` or `L = (F_mod)_v`. "Hensel's lemma" is needed for `L = (F_mod)_v` only: the
divisor of a κ-coric function is defined over a number field, so for `c ∈ (F_mod)_v`
transcendental over `ℚ` the equation `f(b) = c` has degree `≥ 2` in `b`. For `L = F_mod` (more
generally, for any `L` algebraic over `ℚ`) the claim is elementary, and this file proves it.

## The construction (honesty requirement (1))

For `c = 1`, `f = 1`. For `c ≠ 1`: `f = f_sol(a, α) = 1 + α g(x)/(x - a)⁴` with `a ∈ {0, …, 3}`
not a root of `g`, `b ∈ {0, …, 8}` and `α = (c - 1)(b - a)⁴ / g(b) ∈ L`, so that `f(b) = c`. The
point `b` is chosen so that `g(b) ≠ 0` (`b` is not critical), `b ≠ a`, and `α` is not the unique
value `alphaBad g a` for which the numerator `(x - a)⁴ + α g` is a fourth power
(`exists_two_roots_of_ne_alphaBad`). Then `f` is κ-coric (`isKappaCoric_fsol_of_two_roots`,
`Kappa/InfKappa.lean`). `f` is defined over `L` **by its formula**: it is the image of an element
of `L(x)`. The construction uses `L`, the embedding `L → \bar{L}` and the 2-torsion polynomial
`g_L ∈ L[x]` only.

"An `L`-valued point of `C_L` that is not critical" is read as an `L`-point `b` of the coarse
space `|C_L| = 𝔸¹_x` that is not a root of `g` (the cusp `∞` is not an `L`-point of `𝔸¹`). Whether
`b` lifts to an `L`-point of the stack `C_L` itself is not addressed.

## Results

* `exists_two_roots_of_ne_alphaBad` (generic, **proved**): for `α ∉ {0, alphaBad g a}` the
  numerator of `f_sol(a, α)` has two distinct zeroes.
* `exists_value_eq` (generic, **proved**): for `ι : L → k` (`k` algebraically closed of
  characteristic `0`), `g_L ∈ L[x]` of degree `3`, every element of `L` algebraic over `ℚ` (through
  `ι`): every `c ∈ L` is the value at a non-critical `b ∈ L` of the image of some `f ∈ L(x)`
  which is κ-coric for `ι(g_L)`.
* **`Genuine.exists_value_eq_Fmod`** (**proved**, no named hypothesis): the claim of the paper for
  `L = F_mod` of the genuine initial Θ-data, with `\bar{L} = F̄` and `g = gMod D`.

## Not done

* `L = (F_mod)_v` (needs Hensel's lemma, as the paper says; Mathlib has `HenselianLocalRing` for
  the valuation rings of non-archimedean local fields, but the argument of [AbsTopII] Lemma 2.1 is
  not formalised).
* `L^□` (a solvably closed field between `L` and `\bar{L}`; the paper uses that `S₄` is solvable).
-/

open Polynomial

noncomputable section

namespace Iut.Multiradial.Kappa

variable {k : Type*} [Field k] [CharZero k] {g : k[X]}

/-! ### When is the numerator of `f_sol` a fourth power? -/

variable (g) in
/-- **The unique non-zero `α` for which `(x - a)⁴ + α g(x)` can be a fourth power `(x - r)⁴`**
(compare the coefficients of `x³` and `x²`). -/
def alphaBad (a : k) : k := 8 * (g.coeff 2 + 3 * a * g.coeff 3) / (3 * g.coeff 3 ^ 2)

/-- **For `α ∉ {0, alphaBad g a}`, the numerator of `f_sol(a, α)` has two distinct zeroes.**
Proved. -/
theorem exists_two_roots_of_ne_alphaBad [IsAlgClosed k] (hg3 : g.natDegree = 3) (a : k) {α : k}
    (hα0 : α ≠ 0) (hα : α ≠ alphaBad g a) :
    ∃ b c, b ≠ c ∧ (fsolNum g a α).IsRoot b ∧ (fsolNum g a α).IsRoot c := by
  by_contra hcon
  obtain ⟨r, hr⟩ := eq_X_sub_C_pow_four (fsolNum_monic a α hg3) (fsolNum_natDegree a α hg3) hcon
  have hg30 : g.coeff 3 ≠ 0 := by
    have h0 : g ≠ 0 := by rintro rfl; simp at hg3
    have := leadingCoeff_ne_zero.2 h0
    rwa [leadingCoeff, hg3] at this
  have c3 := congrArg (fun p : k[X] => p.coeff 3) hr
  have c2 := congrArg (fun p : k[X] => p.coeff 2) hr
  simp only [fsolNum, coeff_add, coeff_C_mul, coeff_X_sub_C_pow_four_three] at c3
  simp only [fsolNum, coeff_add, coeff_C_mul, coeff_X_sub_C_pow_four_two] at c2
  have hr' : r = a - α * g.coeff 3 / 4 := by linear_combination (1 / 4 : k) * c3
  subst hr'
  apply hα
  have key : α * (g.coeff 2 + 3 * a * g.coeff 3 - 3 / 8 * α * g.coeff 3 ^ 2) = 0 := by
    linear_combination c2
  have h2 := (mul_eq_zero.1 key).resolve_left hα0
  unfold alphaBad
  field_simp
  linear_combination (-8 : k) * h2

/-- The value of `f_sol(a, α)` at `b ≠ a`: `((b - a)⁴ + α g(b)) / (b - a)⁴`. -/
theorem value_fsol {a α b : k} (hb : b ≠ a) :
    value b (fsol g a α) = ((b - a) ^ 4 + α * g.eval b) / (b - a) ^ 4 := by
  unfold fsol
  rw [value_div b (by simp [sub_ne_zero.2 hb]), fsolNum_eval]
  simp

/-- **A non-zero polynomial does not vanish at one of `0, 1, …, deg p`.** -/
theorem exists_nat_le_not_root {p : k[X]} (hp : p ≠ 0) :
    ∃ n : ℕ, n ≤ p.natDegree ∧ p.eval (n : k) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : k)) ⊆
      p.roots.toFinset := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact hcon n (by simpa [Nat.lt_succ_iff] using hn)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
  have := (Multiset.toFinset_card_le p.roots).trans (card_roots' p)
  omega

/-! ### Every element of an algebraic `L` is a value of a κ-coric function -/

section Values

variable {L : Type*} [Field L] (ι : L →+* k)

/-- The base change `L(x) → k(x)` along `ι`. -/
abbrev mapL : RatFunc L →* RatFunc k :=
  RatFunc.map (Polynomial.mapRingHom ι) (le_comap_mapRingHom ι)

omit [CharZero k] in
lemma alphaBad_map (gL : L[X]) (a : L) : alphaBad (gL.map ι) (ι a) = ι (alphaBad gL a) := by
  simp [alphaBad, coeff_map, map_div₀, map_ofNat]

/-- **IUT I, Rem. 3.1.7 (ii), "every element of `L` appears as a value of some κ-coric rational
function on `C_L` at some `L`-valued point of `C_L` that is not critical", for `L` algebraic over
`ℚ`** (generic form): `ι : L → k`, `k` algebraically closed of characteristic `0`, `g_L ∈ L[x]` of
degree `3`. Every `c ∈ L` is the value `f(b)` at a point `b ∈ L` with `g_L(b) ≠ 0` of
`f = ι_*(f_L)` for some `f_L ∈ L(x)`, with `f` κ-coric for `ι(g_L)` and regular at `b`. Proved. -/
theorem exists_value_eq [IsAlgClosed k] (gL : L[X]) (hg3 : gL.natDegree = 3)
    (halg : ∀ x : L, IsAlgebraic ℚ (ι x)) (c : L) :
    ∃ fL : RatFunc L, ∃ b : L, IsKappaCoric (gL.map ι) (mapL ι fL) ∧
      ¬ (gL.map ι).IsRoot (ι b) ∧ 0 ≤ ordAt (ι b) (mapL ι fL) ∧
      value (ι b) (mapL ι fL) = ι c := by
  haveI : CharZero L := RingHom.charZero ι
  have hg0 : gL ≠ 0 := by rintro rfl; simp at hg3
  have hk3 : (gL.map ι).natDegree = 3 := by
    rw [natDegree_map_eq_of_injective ι.injective, hg3]
  have hgl : gL.map ι ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ k) k) :=
    lifts_of_coeff_isAlgebraic fun n => by rw [coeff_map]; exact halg _
  obtain ⟨a, -, hga⟩ := exists_nat_not_root hg0 hg3.le
  by_cases hc : c = 1
  · -- `f = 1`
    subst hc
    refine ⟨1, a, ?_, ?_, ?_, ?_⟩
    · rw [map_one, ← RatFunc.C.map_one]
      exact IsKappaCoric.C_of_isOfFinOrder IsOfFinOrder.one
    · rw [IsRoot.def, eval_map, eval₂_at_apply]
      simpa using hga
    · rw [map_one, ordAt_one]
    · rw [map_one, value_one, map_one]
  · -- `f = f_sol(a, α)` with `α = (c - 1)(b - a)⁴ / g(b)`
    have hc1 : c - 1 ≠ 0 := sub_ne_zero.2 hc
    set Q : L[X] := C (c - 1) * (X - C (a : L)) ^ 4 - C (alphaBad gL a) * gL with hQ
    have hQ4 : Q.coeff 4 = c - 1 := by
      have h4 : gL.coeff 4 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      have : ((X - C (a : L)) ^ 4 : L[X]).coeff 4 = 1 := by
        have := (monic_X_sub_C (a : L)).pow 4
        rw [Monic, leadingCoeff, natDegree_pow, natDegree_X_sub_C] at this
        simpa using this
      rw [hQ, coeff_sub, coeff_C_mul, coeff_C_mul, this, h4]
      ring
    have hQ0 : Q ≠ 0 := fun h => hc1 (by rw [← hQ4, h, coeff_zero])
    set P : L[X] := Q * gL * (X - C (a : L)) with hP
    have hP0 : P ≠ 0 := mul_ne_zero (mul_ne_zero hQ0 hg0) (X_sub_C_ne_zero _)
    obtain ⟨b, -, hPb⟩ := exists_nat_le_not_root hP0
    simp only [hP, eval_mul, eval_sub, eval_X, eval_C, mul_ne_zero_iff] at hPb
    obtain ⟨⟨hQb, hgb⟩, hba⟩ := hPb
    have hba' : (b : L) ≠ a := sub_ne_zero.1 hba
    set α : L := (c - 1) * ((b : L) - a) ^ 4 / gL.eval (b : L) with hα
    have hα0 : α ≠ 0 := div_ne_zero (mul_ne_zero hc1 (pow_ne_zero _ hba)) hgb
    have hαbad : α ≠ alphaBad gL a := by
      intro h
      apply hQb
      simp only [hQ, eval_sub, eval_mul, eval_C, eval_pow, eval_X, ← h, hα]
      field_simp
      ring
    refine ⟨fsol gL a α, b, ?_, ?_, ?_, ?_⟩
    · rw [map_fsol]
      have hga' : (gL.map ι).eval (ι a) ≠ 0 := by
        rw [eval_map, eval₂_at_apply]; simpa using hga
      refine (isKappaCoric_fsol_of_two_roots hk3 hga' (halg _)
        ((map_ne_zero ι).2 hα0) (halg _) hgl
        (exists_two_roots_of_ne_alphaBad hk3 _ ((map_ne_zero ι).2 hα0) ?_)).1
      rw [alphaBad_map]
      exact fun h => hαbad (ι.injective h)
    · rw [IsRoot.def, eval_map, eval₂_at_apply]
      simpa using hgb
    · rw [map_fsol]
      have hne : ι b ≠ ι a := fun h => hba' (ι.injective h)
      rw [ordAt_fsol_of_ne hk3 hne]
      positivity
    · rw [map_fsol]
      have hne : ι b ≠ ι a := fun h => hba' (ι.injective h)
      rw [value_fsol hne, eval_map, eval₂_at_apply]
      have hbane : ((b : L) - a) ^ 4 ≠ 0 := pow_ne_zero _ hba
      have hcα : ((b : L) - a) ^ 4 + α * gL.eval (b : L) = c * ((b : L) - a) ^ 4 := by
        rw [hα]; field_simp; ring
      rw [← map_sub, ← map_pow, ← map_mul, ← map_add, hcα, map_mul, mul_div_assoc,
        div_self ((map_ne_zero ι).2 hbane), mul_one]

end Values

/-! ### The genuine `L = F_mod` -/

namespace Genuine

variable (D : InitialThetaData.{0})

/-- **IUT I, Rem. 3.1.7 (ii), for `L = F_mod` of the genuine initial Θ-data: "every element of `L`
appears as a value of some κ-coric rational function on `C_L` at some `L`-valued point of `C_L`
that is not critical"**, with `\bar{L} = F̄`, `C_L = (E_mod ∖ O)/±1` read through the
`x`-coordinate (`Kappa/Genuine.lean`; the coordinate is a choice, `Kappa/Coordinate.lean`). For
every `c ∈ F_mod` there are `f_L ∈ L_C = F_mod(x)` and `b ∈ F_mod` (an `F_mod`-point of
`|C_L| = 𝔸¹`, not critical) such that the image of `f_L` in `F̄(x)` lies in `MKappa D`, is regular
at `b` and takes the value `c` there. Proved, no named hypothesis. -/
theorem exists_value_eq_Fmod (c : Fmod D) :
    ∃ fL : RatFunc (Fmod D), ∃ b : Fmod D,
      mapL (algebraMap (Fmod D) D.Fbar) fL ∈ MKappa D ∧
      ¬ (gMod D).IsRoot (algebraMap (Fmod D) D.Fbar b) ∧
      0 ≤ ordAt (algebraMap (Fmod D) D.Fbar b) (mapL (algebraMap (Fmod D) D.Fbar) fL) ∧
      value (algebraMap (Fmod D) D.Fbar b) (mapL (algebraMap (Fmod D) D.Fbar) fL) =
        algebraMap (Fmod D) D.Fbar c :=
  exists_value_eq (algebraMap (Fmod D) D.Fbar) (gL D) (natDegree_gL D)
    (fun _ => Algebra.IsAlgebraic.isAlgebraic _) c

end Genuine

end Iut.Multiradial.Kappa
