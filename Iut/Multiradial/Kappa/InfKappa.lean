/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.Basic
import Mathlib.FieldTheory.AlgebraicClosure

/-!
# ∞κ- and ∞κ×-coric functions, and the κ-coric `f_sol` (IUT I, Remark 3.1.7 (ii)) (WP-KAPPA)

**Paper.** IUT I, Remark 3.1.7 (ii) (`references/iut1.txt` l.3994–4031):

> "Observe that, since `|C_L|^cpt` has precisely 4 critical points, it follows immediately from
> the elementary theory of polynomial functions on the affine line over `\bar{L}` [...] that there
> exists a κ-coric `f_sol ∈ L_C` [...] of degree 4. [...] If `L = F_mod`, then write `U_L` for the
> group `L^×` of nonzero elements of `L`; if `L = (F_mod)_v` for some `v ∈ V_mod`, then write `U_L`
> for the group of units [...] of `L`. We shall say that an element `f ∈ \bar{L}_C` is ∞κ-coric if
> there exists a positive integer `n` such that `fⁿ` is a κ-coric element of `\bar{L} · L_C`; we
> shall say that an element `f ∈ \bar{L}_C` is ∞κ×-coric if there exists an element `c ∈ U_L`
> such that `c · f ∈ \bar{L}_C` is ∞κ-coric. Thus, an element `f ∈ \bar{L} · L_C` is κ-coric if
> and only if it is ∞κ-coric. Also, one verifies immediately that an ∞κ×-coric element
> `f ∈ \bar{L}_C` is ∞κ-coric if and only if it restricts to a root of unity at some [or,
> equivalently, every] strictly critical point [...]. Finally, one verifies immediately that the
> operation of multiplication determines a structure of pseudo-monoid [cf. §0] on the sets of κ-,
> ∞κ-, and ∞κ×-coric rational functions; moreover, in the case of ∞κ- and ∞κ×-coric rational
> functions, the resulting pseudo-monoid is divisible and cyclotomic."

**The model.** `k = \bar{L}` (algebraically closed, characteristic `0`), `k(x) = \bar{L} · L_C`
(`RatFunc k`, `Kappa/Basic.lean`), and `M` any field extension of `k(x)` (for `\bar{L}_C`, an
algebraic closure, e.g. `AlgebraicClosure (RatFunc k)`; it is an algebraic closure of `L_C` as
well, since `k(x)` is algebraic over `L(x)`). `U_L` is a subgroup `U ≤ kˣ` (the instantiation
supplies `F_mod^×` resp. the units of `(F_mod)_v`).

## Contents (honesty labels)

* `IsInfKappaCoric g f`, `IsInfKappaCoricTimes g U f` for `f ∈ M`: the paper's definitions
  (definitions; no theorem is carried).
* **Proved:** `isInfKappaCoric_algebraMap_iff` ("an element `f ∈ \bar{L}·L_C` is κ-coric iff it
  is ∞κ-coric"); divisibility (`IsInfKappaCoric.pow`, `isInfKappaCoric_of_pow`,
  `exists_pow_eq`: in `M` every element has `n`-th roots, and `a` is ∞κ-coric iff `aⁿ` is);
  cyclotomic part (`isInfKappaCoric_of_isOfFinOrder`: every root of unity of `M` is ∞κ-coric;
  `IsInfKappaCoric.mul_of_isOfFinOrder`: `μ_M · P ⊆ P`), and the same for ∞κ×. The claim
  `μ_M ≅ ℚ/ℤ` of the paper's definition of "cyclotomic" (§0) is the standard structure of the roots
  of unity of an algebraically closed field of characteristic `0` and is **not** formalised here.
  **Partial products** (the pseudo-monoid structure: `f · f'` is defined when it lies in the set)
  are just the multiplication of `M`; nothing is to be proved.
* **Proved:** `IsInfKappaCoricTimes.isInfKappaCoric_iff` (the "one verifies immediately" claim).
  "`f` restricts to a root of unity at `e`" is read as: some power `fⁿ = h ∈ k(x)` has no zero or
  pole at `e` and `h(e)` is a root of unity. This does not depend on the choice of the point over
  `e`, because roots of unity are closed under `n`-th roots.
* **Proved: the radial/coric decoupling of IUT III, Rem. 2.3.2** at the level of the
  pseudo-monoids. The paper: "the reconstruction of ∞κ-coric structures from ∞κ×-structures via
  restriction of Kummer classes [...] may be regarded as a decoupling into radial [...] and coric
  [i.e., the quotient of `‡M^×_{∞κ×v_j} ≅ ‡M^×_{v_j}` by its torsion subgroup] components".
  `constSet g f` is the set of constants `c` with `c · f` ∞κ-coric. Two such constants differ by
  a root of unity (`isOfFinOrder_div_of_mem_constSet`), and `μ · constSet ⊆ constSet`
  (`mul_mem_constSet`). So `f ↦ (constSet f)⁻¹ μ ∈ k^×/μ` is well defined on `M^{∞κ×}`, with
  values in `U_L μ/μ`, and its kernel is `M^{∞κ}`
  (`isInfKappaCoric_iff_isOfFinOrder_of_mem_constSet`). The map itself is not packaged as a
  function into a quotient group.
* **Proved:** `exists_fsol_isKappaCoric` (existence of a κ-coric `f_sol` of degree 4).
  `f_sol = ((x - a)⁴ + α g(x)) / (x - a)⁴`, with `a` not a root of `g` and `α ∈ {1, 2}`. Its only
  pole is `a` (order `4`), its value at each strictly critical point is `1`, it is regular and
  non-zero at the cusp `∞`, and for one of `α = 1, 2` its four zeroes are not all equal. It is
  defined over every subfield containing `a` and the coefficients of `g`, **by its formula**; for
  the genuine `g` this is `F_mod`, see `Kappa/Genuine.lean`.
-/

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Kappa

variable {k : Type*} [Field k] [CharZero k] {g : k[X]}

/-! ### ∞κ- and ∞κ×-coric elements of an extension `M` of `k(x)` -/

section InfKappa

variable {M : Type*} [Field M] [Algebra (RatFunc k) M]

variable (g) in
/-- **∞κ-coric** (IUT I, Rem. 3.1.7 (ii)): some positive power of `f` is (the image of) a κ-coric
element of `\bar{L} · L_C = k(x)`. A definition. -/
def IsInfKappaCoric (f : M) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ h : RatFunc k, IsKappaCoric g h ∧ algebraMap (RatFunc k) M h = f ^ n

variable (g) in
/-- **∞κ×-coric** (IUT I, Rem. 3.1.7 (ii)): `c · f` is ∞κ-coric for some `c ∈ U_L` (`U ≤ kˣ`).
A definition. -/
def IsInfKappaCoricTimes (U : Subgroup kˣ) (f : M) : Prop :=
  ∃ c ∈ U, IsInfKappaCoric g (algebraMap (RatFunc k) M (RatFunc.C (c : k)) * f)

/-- **"Thus, an element `f ∈ \bar{L} · L_C` is κ-coric if and only if it is ∞κ-coric"** (IUT I,
Rem. 3.1.7 (ii)). Proved. -/
theorem isInfKappaCoric_algebraMap_iff [IsAlgClosed k] {h : RatFunc k} :
    IsInfKappaCoric g (algebraMap (RatFunc k) M h) ↔ IsKappaCoric g h := by
  constructor
  · rintro ⟨n, hn, h', hh', he⟩
    rw [← map_pow] at he
    have he' := (algebraMap (RatFunc k) M).injective he
    subst he'
    have h0 : h ≠ 0 := fun h0 => hh'.ne_zero (by rw [h0, zero_pow hn.ne'])
    exact isKappaCoric_of_pow hn h0 hh'
  · intro hh
    exact ⟨1, one_pos, h, hh, by rw [pow_one]⟩

/-- **Divisibility, one direction**: positive powers of ∞κ-coric elements are ∞κ-coric. -/
theorem IsInfKappaCoric.pow {f : M} (hf : IsInfKappaCoric g f) {m : ℕ} (hm : 0 < m) :
    IsInfKappaCoric g (f ^ m) := by
  obtain ⟨n, hn, h, hh, he⟩ := hf
  exact ⟨n, hn, h ^ m, hh.pow hm, by rw [map_pow, he, ← pow_mul, ← pow_mul, mul_comm]⟩

/-- **Divisibility, other direction**: if `fᵐ` is ∞κ-coric (`m > 0`), so is `f`. -/
theorem isInfKappaCoric_of_pow {f : M} {m : ℕ} (hm : 0 < m) (hf : IsInfKappaCoric g (f ^ m)) :
    IsInfKappaCoric g f := by
  obtain ⟨n, hn, h, hh, he⟩ := hf
  exact ⟨m * n, Nat.mul_pos hm hn, h, hh, by rw [he, pow_mul]⟩

/-- **`a` is ∞κ-coric iff `aⁿ` is** (`n > 0`): the divisibility condition of IUT I, §0. -/
theorem isInfKappaCoric_pow_iff {f : M} {m : ℕ} (hm : 0 < m) :
    IsInfKappaCoric g (f ^ m) ↔ IsInfKappaCoric g f :=
  ⟨isInfKappaCoric_of_pow hm, fun h => h.pow hm⟩

/-- In an algebraically closed `M` (e.g. `\bar{L}_C`) every element has `n`-th roots, and every
`n`-th root of an ∞κ-coric element is ∞κ-coric. -/
theorem exists_pow_eq [IsAlgClosed M] {f : M} (hf : IsInfKappaCoric g f) {m : ℕ} (hm : 0 < m) :
    ∃ r : M, r ^ m = f ∧ IsInfKappaCoric g r := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq f hm
  exact ⟨r, hr, isInfKappaCoric_of_pow hm (hr ▸ hf)⟩

/-- **Cyclotomic, `μ_M ⊆ P`**: every root of unity of `M` is ∞κ-coric. -/
theorem isInfKappaCoric_of_isOfFinOrder {ζ : M} (hζ : IsOfFinOrder ζ) : IsInfKappaCoric g ζ := by
  obtain ⟨m, hm, hζm⟩ := (isOfFinOrder_iff_pow_eq_one).1 hζ
  refine ⟨m, hm, 1, ?_, by rw [map_one, hζm]⟩
  simpa using IsKappaCoric.C_of_isOfFinOrder (g := g) (c := (1 : k)) IsOfFinOrder.one

/-- **Cyclotomic, `μ_M · P ⊆ P`.** -/
theorem IsInfKappaCoric.mul_of_isOfFinOrder {f ζ : M} (hf : IsInfKappaCoric g f)
    (hζ : IsOfFinOrder ζ) : IsInfKappaCoric g (ζ * f) := by
  obtain ⟨m, hm, hζm⟩ := (isOfFinOrder_iff_pow_eq_one).1 hζ
  obtain ⟨n, hn, h, hh, he⟩ := hf
  refine ⟨n * m, Nat.mul_pos hn hm, h ^ m, hh.pow hm, ?_⟩
  have hz : ζ ^ (n * m) = 1 := by rw [mul_comm, pow_mul, hζm, one_pow]
  rw [map_pow, he, mul_pow, hz, one_mul, ← pow_mul]

/-- ∞κ-coric elements are ∞κ×-coric (`c = 1`). -/
theorem IsInfKappaCoric.isInfKappaCoricTimes {f : M} (hf : IsInfKappaCoric g f)
    (U : Subgroup kˣ) : IsInfKappaCoricTimes g U f :=
  ⟨1, U.one_mem, by simpa using hf⟩

/-- **Divisibility for ∞κ×**: `a` is ∞κ×-coric iff `aᵐ` is (`m > 0`), for `U` closed under
`m`-th roots in the needed direction only through `c ↦ cᵐ`; here: `aᵐ` ∞κ×-coric if `a` is. -/
theorem IsInfKappaCoricTimes.pow {U : Subgroup kˣ} {f : M} (hf : IsInfKappaCoricTimes g U f)
    {m : ℕ} (hm : 0 < m) : IsInfKappaCoricTimes g U (f ^ m) := by
  obtain ⟨c, hc, h⟩ := hf
  refine ⟨c ^ m, U.pow_mem hc m, ?_⟩
  have := h.pow hm
  rwa [mul_pow, ← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val] at this

/-- **Cyclotomic for ∞κ×**: `μ_M · P ⊆ P`. -/
theorem IsInfKappaCoricTimes.mul_of_isOfFinOrder {U : Subgroup kˣ} {f ζ : M}
    (hf : IsInfKappaCoricTimes g U f) (hζ : IsOfFinOrder ζ) :
    IsInfKappaCoricTimes g U (ζ * f) := by
  obtain ⟨c, hc, h⟩ := hf
  refine ⟨c, hc, ?_⟩
  rw [mul_left_comm]
  exact h.mul_of_isOfFinOrder hζ

/-- **IUT I, Rem. 3.1.7 (ii): "an ∞κ×-coric element `f ∈ \bar{L}_C` is ∞κ-coric if and only if
it restricts to a root of unity at some [or, equivalently, every] strictly critical point"**, at
a given strictly critical point `e` (a root of `g`); "restricts to a root of unity at `e`" is read
as in the module docstring. Since the right side holds at every `e` as soon as `f` is ∞κ-coric,
the "some"/"every" equivalence follows. Proved. -/
theorem IsInfKappaCoricTimes.isInfKappaCoric_iff {U : Subgroup kˣ} {f : M}
    (hf : IsInfKappaCoricTimes g U f) {e : k} (he : g.IsRoot e) :
    IsInfKappaCoric g f ↔ ∃ n : ℕ, 0 < n ∧ ∃ h : RatFunc k, h ≠ 0 ∧
      algebraMap (RatFunc k) M h = f ^ n ∧ ordAt e h = 0 ∧ IsOfFinOrder (value e h) := by
  constructor
  · rintro ⟨n, hn, h, hh, he'⟩
    exact ⟨n, hn, h, hh.ne_zero, he', hh.avoid_root e he, hh.root_of_unity e he⟩
  · rintro ⟨n, hn, h, h0, hfn, hord, hval⟩
    obtain ⟨c, -, m, hm, h₀, hh₀, he₀⟩ := hf
    -- `h₀ⁿ = cᵐⁿ hᵐ` in `k(x)`
    have key : h₀ ^ n = RatFunc.C ((c : k) ^ (m * n)) * h ^ m := by
      apply (algebraMap (RatFunc k) M).injective
      simp only [map_pow, he₀, map_mul, hfn]
      ring
    -- evaluate at `e`
    have hm' : 0 ≤ ordAt e (h ^ m) := by rw [ordAt_pow e h0, hord, mul_zero]
    have hv := congrArg (value e) key
    rw [value_pow e hh₀.ne_zero (hh₀.avoid_root e he).ge,
      value_mul e (by rw [RatFunc.denom_C]; simp) (denom_eval_ne_zero (pow_ne_zero _ h0) hm'),
      value_C,
      value_pow e h0 hord.ge] at hv
    have hv0 : value e h ^ m ≠ 0 := pow_ne_zero _ (ne_zero_of_isOfFinOrder hval)
    have hc : IsOfFinOrder ((c : k) ^ (m * n)) := by
      have : (c : k) ^ (m * n) = value e h₀ ^ n * (value e h ^ m)⁻¹ := by
        rw [hv, mul_assoc, mul_inv_cancel₀ hv0, mul_one]
      rw [this]
      exact isOfFinOrder_mul ((hh₀.root_of_unity e he).pow) (isOfFinOrder_inv' hval.pow)
    obtain ⟨r, hr, hcr⟩ := (isOfFinOrder_iff_pow_eq_one).1 hc
    -- `(c f)^(m · (m n r)) = h₀^(m n r)` and `c^(m n r) = 1`
    refine ⟨m * (m * n * r), Nat.mul_pos hm (Nat.mul_pos (Nat.mul_pos hm hn) hr),
      h₀ ^ (m * n * r), hh₀.pow (Nat.mul_pos (Nat.mul_pos hm hn) hr), ?_⟩
    have hcN : (c : k) ^ (m * n * r) = 1 := by rw [pow_mul]; exact hcr
    have hA : (algebraMap (RatFunc k) M (RatFunc.C (c : k))) ^ (m * n * r) = 1 := by
      rw [← map_pow, ← map_pow, hcN, map_one, map_one]
    rw [map_pow, he₀, ← pow_mul, mul_pow, mul_comm m (m * n * r),
      pow_mul (algebraMap (RatFunc k) M (RatFunc.C (c : k))) (m * n * r) m, hA, one_pow, one_mul]

/-! ### The radial/coric decoupling of ∞κ×-coric elements (IUT III, Rem. 2.3.2) -/

/-- **The constants `c ∈ k^×` with `c · f` ∞κ-coric** ("the reconstruction of ∞κ-coric structures
from ∞κ×-structures", IUT III, Rem. 2.3.2). A definition. -/
def constSet (g : k[X]) (f : M) : Set kˣ :=
  {c | IsInfKappaCoric g (algebraMap (RatFunc k) M (RatFunc.C (c : k)) * f)}

/-- **Two constants making `f` ∞κ-coric differ by a root of unity** (given a strictly critical
point `e`). From IUT I, Rem. 3.1.7 (i) (`IsKappaCoric.isOfFinOrder_of_mul`). Proved. -/
theorem isOfFinOrder_div_of_mem_constSet {f : M} {c c' : kˣ} (hc : c ∈ constSet g f)
    (hc' : c' ∈ constSet g f) {e : k} (he : g.IsRoot e) : IsOfFinOrder (c / c') := by
  obtain ⟨n, hn, h, hh, hhe⟩ := hc
  obtain ⟨m, hm, h', hh', hhe'⟩ := hc'
  -- `hᵐ = (c/c')^{nm} h'ⁿ` in `k(x)`
  have key : h ^ m = RatFunc.C (((c / c' : kˣ) : k) ^ (n * m)) * h' ^ n := by
    apply (algebraMap (RatFunc k) M).injective
    have ha' : algebraMap (RatFunc k) M (RatFunc.C (c' : k)) ≠ 0 :=
      (_root_.map_ne_zero _).2 ((_root_.map_ne_zero _).2 c'.ne_zero)
    simp only [map_pow, map_mul, hhe, hhe', Units.val_div_eq_div_val, map_div₀]
    rw [div_pow, ← pow_mul, ← pow_mul, mul_pow, mul_pow, mul_comm m n, div_mul_eq_mul_div,
      eq_div_iff (pow_ne_zero _ ha')]
    ring
  have h1 := isOfFinOrder_of_pow (Nat.mul_pos hn hm)
    (IsKappaCoric.isOfFinOrder_of_mul (hh'.pow hn) (key ▸ hh.pow hm) he)
  exact Units.isOfFinOrder_val.1 h1

/-- **Root-of-unity multiples stay in `constSet`.** Proved. -/
theorem mul_mem_constSet {f : M} {c ζ : kˣ} (hc : c ∈ constSet g f) (hζ : IsOfFinOrder ζ) :
    ζ * c ∈ constSet g f := by
  have hζ' : IsOfFinOrder (algebraMap (RatFunc k) M (RatFunc.C (ζ : k))) :=
    (algebraMap (RatFunc k) M).toMonoidHom.isOfFinOrder
      ((RatFunc.C (K := k)).toMonoidHom.isOfFinOrder (Units.isOfFinOrder_val.2 hζ))
  have := IsInfKappaCoric.mul_of_isOfFinOrder hc hζ'
  unfold constSet
  rwa [Set.mem_setOf_eq, Units.val_mul, map_mul, map_mul, mul_assoc]

/-- **The decoupling (IUT III, Rem. 2.3.2), kernel part**: an ∞κ×-coric `f` is ∞κ-coric iff the
constants making it ∞κ-coric are roots of unity, i.e. iff its class in `k^×/μ` is trivial (given
a strictly critical point). So `f ↦ (constSet f)⁻¹ ∈ k^×/μ` is well defined on `M^{∞κ×}` (by
`isOfFinOrder_div_of_mem_constSet`, `mul_mem_constSet`), lands in `U_L · μ / μ`, and has kernel
`M^{∞κ}`. Proved. -/
theorem isInfKappaCoric_iff_isOfFinOrder_of_mem_constSet {f : M} {c : kˣ}
    (hc : c ∈ constSet g f) {e : k} (he : g.IsRoot e) :
    IsInfKappaCoric g f ↔ IsOfFinOrder c := by
  constructor
  · intro hf
    have h1 : (1 : kˣ) ∈ constSet g f := by simpa [constSet] using hf
    simpa using isOfFinOrder_div_of_mem_constSet hc h1 he
  · intro hcf
    have := mul_mem_constSet hc hcf.inv
    simpa [constSet] using this

end InfKappa

/-! ### Algebraicity of roots of polynomials with algebraic coefficients -/

/-- A root of a non-zero polynomial whose coefficients are algebraic over `ℚ` is algebraic over
`ℚ`. -/
theorem isAlgebraic_of_root {p : k[X]} (hp : p ≠ 0)
    (hlift : p ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ k) k)) {z : k}
    (hz : p.IsRoot z) : IsAlgebraic ℚ z := by
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).1 hlift
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq; exact hp hq.symm
  have : IsAlgebraic (algebraicClosure ℚ k) z :=
    ⟨q, hq0, by rw [aeval_def, eval₂_eq_eval_map, hq]; exact hz⟩
  have hz' : z ∈ algebraicClosure (algebraicClosure ℚ k) k := mem_algebraicClosure_iff.2 this
  rw [algebraicClosure.algebraicClosure_eq_bot, IntermediateField.mem_bot] at hz'
  obtain ⟨y, rfl⟩ := hz'
  exact mem_algebraicClosure_iff.1 y.2

/-! ### The κ-coric function `f_sol` of degree 4 -/

section FSol

variable (g) in
/-- The numerator `(x - a)⁴ + α g(x)` of `f_sol`. -/
def fsolNum (a α : k) : k[X] := (X - C a) ^ 4 + C α * g

variable (g) in
/-- **`f_sol = ((x - a)⁴ + α g(x)) / (x - a)⁴`** (IUT I, Rem. 3.1.7 (ii): "a κ-coric `f_sol`
[...] of degree 4"; see `fsol_isKappaCoric`). -/
def fsol (a α : k) : RatFunc k :=
  algebraMap k[X] (RatFunc k) (fsolNum g a α) / algebraMap k[X] (RatFunc k) ((X - C a) ^ 4)

lemma natDegree_C_mul_lt_four (α : k) (hg3 : g.natDegree = 3) : (C α * g).natDegree < 4 := by
  calc (C α * g).natDegree ≤ g.natDegree := natDegree_C_mul_le α g
    _ < 4 := by omega

lemma fsolNum_monic (a α : k) (hg3 : g.natDegree = 3) : (fsolNum g a α).Monic := by
  unfold fsolNum
  apply Monic.add_of_left ((monic_X_sub_C a).pow 4)
  apply degree_lt_degree
  rw [natDegree_pow, natDegree_X_sub_C]
  exact natDegree_C_mul_lt_four α hg3

lemma fsolNum_natDegree (a α : k) (hg3 : g.natDegree = 3) : (fsolNum g a α).natDegree = 4 := by
  unfold fsolNum
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · rw [natDegree_pow, natDegree_X_sub_C]
  · rw [natDegree_pow, natDegree_X_sub_C]; exact natDegree_C_mul_lt_four α hg3

lemma fsolNum_eval (a α e : k) : (fsolNum g a α).eval e = (e - a) ^ 4 + α * g.eval e := by
  simp [fsolNum]

lemma fsolNum_ne_zero (a α : k) (hg3 : g.natDegree = 3) : fsolNum g a α ≠ 0 :=
  (fsolNum_monic a α hg3).ne_zero

lemma X_sub_C_pow_ne_zero (a : k) : ((X - C a) ^ 4 : k[X]) ≠ 0 :=
  pow_ne_zero _ (X_sub_C_ne_zero a)

lemma fsol_ne_zero (a α : k) (hg3 : g.natDegree = 3) : fsol g a α ≠ 0 :=
  div_ne_zero (algebraMap_ne_zero (fsolNum_ne_zero a α hg3))
    (algebraMap_ne_zero (X_sub_C_pow_ne_zero a))

lemma ordAt_fsol (a α b : k) (hg3 : g.natDegree = 3) :
    ordAt b (fsol g a α) = ((fsolNum g a α).rootMultiplicity b : ℤ) -
      (((X - C a) ^ 4 : k[X]).rootMultiplicity b : ℤ) :=
  ordAt_div b (fsolNum_ne_zero a α hg3) (X_sub_C_pow_ne_zero a)

open scoped Classical in
lemma rootMultiplicity_X_sub_C_pow_four (a b : k) :
    ((X - C a) ^ 4 : k[X]).rootMultiplicity b = if b = a then 4 else 0 := by
  split_ifs with h
  · subst h; exact rootMultiplicity_X_sub_C_pow b 4
  · exact rootMultiplicity_eq_zero (by simp [sub_eq_zero, h])

/-- The pole of `f_sol`: order `-4` at `a`. -/
theorem ordAt_fsol_self {a α : k} (hg3 : g.natDegree = 3) (hga : g.eval a ≠ 0) (hα : α ≠ 0) :
    ordAt a (fsol g a α) = -4 := by
  rw [ordAt_fsol a α a hg3, rootMultiplicity_X_sub_C_pow_four, if_pos rfl,
    rootMultiplicity_eq_zero (by rw [IsRoot.def, fsolNum_eval]; simp [hα, hga])]
  norm_num

theorem ordAt_fsol_of_ne {a α b : k} (hg3 : g.natDegree = 3) (hb : b ≠ a) :
    ordAt b (fsol g a α) = (fsolNum g a α).rootMultiplicity b := by
  rw [ordAt_fsol a α b hg3, rootMultiplicity_X_sub_C_pow_four, if_neg hb]
  simp

theorem ordInf_fsol {a α : k} (hg3 : g.natDegree = 3) : ordInf (fsol g a α) = 0 := by
  unfold ordInf fsol
  rw [div_eq_mul_inv, RatFunc.intDegree_mul (algebraMap_ne_zero (fsolNum_ne_zero a α hg3))
    (inv_ne_zero (algebraMap_ne_zero (X_sub_C_pow_ne_zero a))), RatFunc.intDegree_inv,
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial, fsolNum_natDegree a α hg3,
    natDegree_pow, natDegree_X_sub_C]
  norm_num

/-- The expansion of `(x - r)⁴`. -/
lemma X_sub_C_pow_four_eq (r : k) :
    ((X - C r) ^ 4 : k[X]) =
      X ^ 4 - C (4 * r) * X ^ 3 + C (6 * r ^ 2) * X ^ 2 - C (4 * r ^ 3) * X + C (r ^ 4) := by
  simp only [map_mul, map_pow, map_ofNat]
  ring

lemma coeff_X_sub_C_pow_four_three (r : k) : ((X - C r) ^ 4 : k[X]).coeff 3 = -(4 * r) := by
  rw [X_sub_C_pow_four_eq]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

lemma coeff_X_sub_C_pow_four_two (r : k) : ((X - C r) ^ 4 : k[X]).coeff 2 = 6 * r ^ 2 := by
  rw [X_sub_C_pow_four_eq]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
  norm_num

/-- A monic quartic over an algebraically closed field without two distinct roots is a fourth
power `(x - r)⁴`. -/
lemma eq_X_sub_C_pow_four [IsAlgClosed k] {p : k[X]} (hp : p.Monic) (h4 : p.natDegree = 4)
    (h : ¬ ∃ b c, b ≠ c ∧ p.IsRoot b ∧ p.IsRoot c) : ∃ r, p = (X - C r) ^ 4 := by
  have hcard : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨r, hr⟩ : ∃ r, r ∈ p.roots :=
    Multiset.card_pos_iff_exists_mem.1 (by rw [hcard, h4]; norm_num)
  have hall : ∀ b ∈ p.roots, b = r := by
    intro b hb
    by_contra hne
    exact h ⟨b, r, hne, (mem_roots hp.ne_zero).1 hb, (mem_roots hp.ne_zero).1 hr⟩
  have hrep : p.roots = Multiset.replicate 4 r :=
    Multiset.eq_replicate.2 ⟨by rw [hcard, h4], hall⟩
  refine ⟨r, ?_⟩
  rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp hcard, hrep, Multiset.map_replicate,
    Multiset.prod_replicate]

/-- **For `α = 1` or `α = 2`, the numerator of `f_sol` has two distinct zeroes.** If both were
fourth powers `(x - r₁)⁴`, `(x - r₂)⁴`, then `2(x - r₁)⁴ - (x - r₂)⁴ = (x - a)⁴`; the coefficients
of `x³` and `x²` give `r₁ = r₂`, hence `g = 0`. -/
theorem exists_two_roots_fsolNum [IsAlgClosed k] (hg3 : g.natDegree = 3) (a : k) :
    ∃ α : k, (α = 1 ∨ α = 2) ∧
      ∃ b c, b ≠ c ∧ (fsolNum g a α).IsRoot b ∧ (fsolNum g a α).IsRoot c := by
  by_contra hcon
  push Not at hcon
  have h1' : ¬ ∃ b c, b ≠ c ∧ (fsolNum g a 1).IsRoot b ∧ (fsolNum g a 1).IsRoot c := by
    rintro ⟨b, c, hbc, hb, hc⟩; exact hcon 1 (Or.inl rfl) b c hbc hb hc
  have h2' : ¬ ∃ b c, b ≠ c ∧ (fsolNum g a 2).IsRoot b ∧ (fsolNum g a 2).IsRoot c := by
    rintro ⟨b, c, hbc, hb, hc⟩; exact hcon 2 (Or.inr rfl) b c hbc hb hc
  obtain ⟨r₁, h1⟩ := eq_X_sub_C_pow_four (fsolNum_monic a 1 hg3) (fsolNum_natDegree a 1 hg3) h1'
  obtain ⟨r₂, h2⟩ := eq_X_sub_C_pow_four (fsolNum_monic a 2 hg3) (fsolNum_natDegree a 2 hg3) h2'
  simp only [fsolNum, map_one, one_mul, map_ofNat] at h1 h2
  have E : ((X - C r₁) ^ 4 + (X - C r₁) ^ 4 - (X - C r₂) ^ 4 : k[X]) = (X - C a) ^ 4 := by
    linear_combination (-2 : k[X]) * h1 + h2
  have c3 := congrArg (fun p : k[X] => p.coeff 3) E
  have c2 := congrArg (fun p : k[X] => p.coeff 2) E
  simp only [coeff_add, coeff_sub, coeff_X_sub_C_pow_four_three] at c3
  simp only [coeff_add, coeff_sub, coeff_X_sub_C_pow_four_two] at c2
  have ha : a = 2 * r₁ - r₂ := by linear_combination (1 / 4 : k) * c3
  subst ha
  have hsq : (r₁ - r₂) ^ 2 = 0 := by linear_combination (-1 / 12 : k) * c2
  have hr : r₁ = r₂ := sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 hsq)
  subst hr
  have hg : g = 0 := by linear_combination h2 - h1
  rw [hg, natDegree_zero] at hg3
  exact absurd hg3 (by norm_num)

lemma fsolNum_mem_lifts {a α : k} (ha : IsAlgebraic ℚ a) (hα : IsAlgebraic ℚ α)
    (hgl : g ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ k) k)) :
    fsolNum g a α ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ k) k) := by
  obtain ⟨g', hg'⟩ := (Polynomial.mem_lifts g).1 hgl
  let a' : algebraicClosure ℚ k := ⟨a, mem_algebraicClosure_iff.2 ha⟩
  let α' : algebraicClosure ℚ k := ⟨α, mem_algebraicClosure_iff.2 hα⟩
  refine (Polynomial.mem_lifts _).2 ⟨(X - C a') ^ 4 + C α' * g', ?_⟩
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul,
    map_X, map_C, hg', fsolNum]
  rfl

/-- **`f_sol(a, α)` is κ-coric whenever its numerator has two distinct zeroes** (`g` of degree
`3` with algebraic coefficients, `a`, `α ≠ 0` algebraic over `ℚ`, `g(a) ≠ 0`); its only pole is `a`,
of order `4`. Proved. -/
theorem isKappaCoric_fsol_of_two_roots [IsAlgClosed k] (hg3 : g.natDegree = 3) {a α : k}
    (hga : g.eval a ≠ 0) (ha : IsAlgebraic ℚ a) (hα0 : α ≠ 0) (hαalg : IsAlgebraic ℚ α)
    (hgl : g ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ k) k))
    (h2 : ∃ b c, b ≠ c ∧ (fsolNum g a α).IsRoot b ∧ (fsolNum g a α).IsRoot c) :
    IsKappaCoric g (fsol g a α) ∧ ordAt a (fsol g a α) = -4 ∧
      ∀ b, b ≠ a → 0 ≤ ordAt b (fsol g a α) := by
  obtain ⟨b, c, hbc, hb, hc⟩ := h2
  have hNa : (fsolNum g a α).eval a ≠ 0 := by rw [fsolNum_eval]; simp [hα0, hga]
  have hne : ∀ {z}, (fsolNum g a α).IsRoot z → z ≠ a := by
    rintro z hz rfl; exact hNa hz
  have hpos : ∀ {z}, (fsolNum g a α).IsRoot z → 0 < ordAt z (fsol g a α) := by
    intro z hz
    rw [ordAt_fsol_of_ne hg3 (hne hz)]
    exact_mod_cast (rootMultiplicity_pos (fsolNum_ne_zero a α hg3)).2 hz
  have hself := ordAt_fsol_self hg3 hga hα0 (g := g)
  have hnonneg : ∀ b, b ≠ a → 0 ≤ ordAt b (fsol g a α) := by
    intro b hb; rw [ordAt_fsol_of_ne hg3 hb]; positivity
  -- at a root `e` of `g`: `N(e) = (e - a)⁴ ≠ 0`
  have hroot : ∀ {e}, g.IsRoot e → e ≠ a := by
    rintro e he rfl; exact hga he
  refine ⟨?_, hself, hnonneg⟩
  exact
    { ne_zero := fsol_ne_zero a α hg3
      poles := fun _ => by
        refine ⟨⟨some a, by simp [hself], fun P hP => ?_⟩, some b, some c, by simpa using hbc,
          by simpa using hpos hb, by simpa using hpos hc⟩
        cases P with
        | none => simp [ordInf_fsol hg3] at hP
        | some z =>
          by_contra hz
          have := hnonneg z (fun h => hz (by rw [h]))
          simp only [ord_some] at hP
          omega
      algebraic := fun z hz => by
        by_cases hza : z = a
        · rw [hza]; exact ha
        · rw [ordAt_fsol_of_ne hg3 hza] at hz
          have : (fsolNum g a α).IsRoot z := by
            by_contra hnr
            exact hz (by simp [rootMultiplicity_eq_zero hnr])
          exact isAlgebraic_of_root (fsolNum_ne_zero a α hg3)
            (fsolNum_mem_lifts ha hαalg hgl) this
      avoid_inf := ordInf_fsol hg3
      avoid_root := fun e he => by
        rw [ordAt_fsol_of_ne hg3 (hroot he)]
        have : ¬ (fsolNum g a α).IsRoot e := by
          rw [IsRoot.def, fsolNum_eval, he.eq_zero, mul_zero, add_zero]
          exact pow_ne_zero _ (sub_ne_zero.2 (hroot he))
        simp [rootMultiplicity_eq_zero this]
      root_of_unity := fun e he => by
        have hd : ((X - C a) ^ 4 : k[X]).eval e ≠ 0 := by
          simp [sub_ne_zero.2 (hroot he)]
        unfold fsol
        rw [value_div e hd, fsolNum_eval, he.eq_zero, mul_zero, add_zero]
        simp only [eval_pow, eval_sub, eval_X, eval_C]
        rw [div_self (pow_ne_zero _ (sub_ne_zero.2 (hroot he)))]
        exact IsOfFinOrder.one }

/-- **IUT I, Rem. 3.1.7 (ii): "there exists a κ-coric `f_sol ∈ L_C` [...] of degree 4".**
For `g` of degree `3` with coefficients algebraic over `ℚ` and `a` algebraic over `ℚ` with
`g(a) ≠ 0`, one of `f_sol(a, 1)`, `f_sol(a, 2)` is κ-coric, with its only pole at `a`, of order `4`
(so of degree `4`). Proved. -/
theorem exists_fsol_isKappaCoric [IsAlgClosed k] (hg3 : g.natDegree = 3) {a : k}
    (hga : g.eval a ≠ 0) (ha : IsAlgebraic ℚ a)
    (hgl : g ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ k) k)) :
    ∃ α : k, (α = 1 ∨ α = 2) ∧ IsKappaCoric g (fsol g a α) ∧ ordAt a (fsol g a α) = -4 ∧
      ∀ b, b ≠ a → 0 ≤ ordAt b (fsol g a α) := by
  obtain ⟨α, hα12, h2⟩ := exists_two_roots_fsolNum hg3 a
  have hα0 : α ≠ 0 := by rcases hα12 with rfl | rfl <;> norm_num
  have hαalg : IsAlgebraic ℚ α := by
    rcases hα12 with rfl | rfl
    · exact isAlgebraic_one
    · simpa using isAlgebraic_algebraMap (R := ℚ) (A := k) 2
  exact ⟨α, hα12, isKappaCoric_fsol_of_two_roots hg3 hga ha hα0 hαalg hgl h2⟩

end FSol

end Iut.Multiradial.Kappa
