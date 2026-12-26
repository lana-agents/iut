/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.Genuine
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ

/-!
# κ-coricity does not depend on the chosen Weierstrass model (WP-KAPPA)

`Kappa/Genuine.lean` reads `|C_{F_mod}|` through the `x`-coordinate of the model
`E_mod = ofJ j` (a choice). Any other Weierstrass model `W` over `F̄` with the same `j`-invariant
(for instance `E_F` itself, `D.E`) differs from `E_mod` by a change of variables
`x = u² x' + r` (Mathlib's `exists_variableChange_of_j_eq`). This file shows that the κ-coric
functions defined from `W` are exactly the transports of those defined from `E_mod` along this
affine change of coordinate. So `MKappa D` depends on the choice only through this canonical
identification. IUT I, Rem. 3.1.7 (i): "the strictly critical points [...] may be thought of as the
"most fundamental/canonical non-cuspidal points" of `|C_L|^cpt`": they are the images of the
non-zero 2-torsion points, in every model.

## Results (all **proved**; no named hypothesis)

* `affSubst u r hu : k(x) →ₐ[k] k(x)`, `x ↦ u x + r` (`u ≠ 0`), with `ordAt_subst`
  (`ord_b(f ∘ φ) = ord_{φ(b)} f`), `ordInf_subst`, `value_subst`, `subst_subst` (inverse).
* `IsKappaCoric.subst`: for `u`, `r` algebraic over `ℚ`, `f` κ-coric for `g` implies `f ∘ φ`
  κ-coric for `g ∘ φ`; `isKappaCoric_C_mul_iff`: scaling `g` does not matter.
* `twoTorsion_variableChange`: the 2-torsion polynomial of `C • W` is
  `u⁻⁶ · g_W(u² x' + r)` (from Mathlib's `variableChange_b₂`, `_b₄`, `_b₆`).
* **`Genuine.mem_MKappa_iff_model`**: for every elliptic `W` over `F̄` with `j(W) = j(E_F)`, there
  are `u ∈ F̄^×`, `r ∈ F̄` such that `f ∈ MKappa D` iff `f(u² x' + r)` is κ-coric for the 2-torsion
  polynomial of `W`. `Genuine.mem_MKappa_iff_EF` is the case `W = E_F ×_F F̄`.
-/

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Kappa

variable {k : Type*} [Field k]

/-! ### Affine substitutions `x ↦ u x + r` -/

section Subst

lemma comp_linear_ne_zero {p : k[X]} (hp : p ≠ 0) {u : k} (hu : u ≠ 0) (r : k) :
    p.comp (C u * X + C r) ≠ 0 := by
  intro h
  rcases comp_eq_zero_iff.1 h with h | ⟨-, h⟩
  · exact hp h
  · have := congrArg (fun q : k[X] => q.coeff 1) h
    simp only [coeff_add, coeff_C_mul_X, coeff_C, if_true, one_ne_zero, if_false, add_zero] at this
    exact hu this

lemma natDegree_comp_linear (p : k[X]) {u : k} (hu : u ≠ 0) (r : k) :
    (p.comp (C u * X + C r)).natDegree = p.natDegree := by
  rw [natDegree_comp, natDegree_add_C, natDegree_C_mul_X u hu, mul_one]

/-- The substitution on polynomials, into `k(x)`. -/
def substPoly (u r : k) : k[X] →ₐ[k] RatFunc k :=
  (IsScalarTower.toAlgHom k k[X] (RatFunc k)).comp (Polynomial.aeval (C u * X + C r))

lemma substPoly_apply (u r : k) (p : k[X]) :
    substPoly u r p = algebraMap k[X] (RatFunc k) (p.comp (C u * X + C r)) := by
  simp [substPoly, comp_eq_aeval]

lemma le_comap_substPoly {u : k} (hu : u ≠ 0) (r : k) :
    nonZeroDivisors k[X] ≤ (nonZeroDivisors (RatFunc k)).comap (substPoly u r) := by
  intro p hp
  rw [Submonoid.mem_comap, substPoly_apply]
  exact mem_nonZeroDivisors_of_ne_zero
    (algebraMap_ne_zero (comp_linear_ne_zero (nonZeroDivisors.ne_zero hp) hu r))

/-- **The affine substitution `f(x) ↦ f(u x + r)`** on `k(x)` (`u ≠ 0`). -/
def affSubst (u r : k) (hu : u ≠ 0) : RatFunc k →ₐ[k] RatFunc k :=
  RatFunc.liftAlgHom (substPoly u r) (le_comap_substPoly hu r)

lemma subst_div {u : k} (hu : u ≠ 0) (r : k) (p q : k[X]) :
    affSubst u r hu (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q) =
      algebraMap k[X] (RatFunc k) (p.comp (C u * X + C r)) /
        algebraMap k[X] (RatFunc k) (q.comp (C u * X + C r)) := by
  rw [affSubst, RatFunc.liftAlgHom_apply_div, substPoly_apply, substPoly_apply]

lemma subst_eq {u : k} (hu : u ≠ 0) (r : k) (f : RatFunc k) :
    affSubst u r hu f = algebraMap k[X] (RatFunc k) (f.num.comp (C u * X + C r)) /
      algebraMap k[X] (RatFunc k) (f.denom.comp (C u * X + C r)) := by
  conv_lhs => rw [eq_num_div_denom f]
  exact subst_div hu r _ _

lemma subst_ne_zero {u : k} (hu : u ≠ 0) (r : k) {f : RatFunc k} (hf : f ≠ 0) :
    affSubst u r hu f ≠ 0 := by
  rw [subst_eq]
  exact div_ne_zero (algebraMap_ne_zero (comp_linear_ne_zero (RatFunc.num_ne_zero hf) hu r))
    (algebraMap_ne_zero (comp_linear_ne_zero f.denom_ne_zero hu r))

/-- `ord_b(f(u x + r)) = ord_{u b + r}(f)`. -/
theorem ordAt_subst {u : k} (hu : u ≠ 0) (r : k) {f : RatFunc k} (hf : f ≠ 0) (b : k) :
    ordAt b (affSubst u r hu f) = ordAt (u * b + r) f := by
  rw [subst_eq, ordAt_div _ (comp_linear_ne_zero (RatFunc.num_ne_zero hf) hu r)
    (comp_linear_ne_zero f.denom_ne_zero hu r),
    rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (IsUnit.mk0 u hu),
    rootMultiplicity_comp_C_mul_X_add_C _ _ _ _ (IsUnit.mk0 u hu)]
  rfl

theorem ordInf_subst {u : k} (hu : u ≠ 0) (r : k) {f : RatFunc k} (hf : f ≠ 0) :
    ordInf (affSubst u r hu f) = ordInf f := by
  have key : ∀ (p q : k[X]), p ≠ 0 → q ≠ 0 →
      ordInf (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q) =
        (q.natDegree : ℤ) - p.natDegree := by
    intro p q hp hq
    unfold ordInf
    rw [div_eq_mul_inv, RatFunc.intDegree_mul (algebraMap_ne_zero hp)
      (inv_ne_zero (algebraMap_ne_zero hq)), RatFunc.intDegree_inv,
      RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
    ring
  rw [subst_eq, key _ _ (comp_linear_ne_zero (RatFunc.num_ne_zero hf) hu r)
    (comp_linear_ne_zero f.denom_ne_zero hu r), natDegree_comp_linear _ hu,
    natDegree_comp_linear _ hu]
  conv_rhs => rw [eq_num_div_denom f]
  rw [key _ _ (RatFunc.num_ne_zero hf) f.denom_ne_zero]

theorem value_subst {u : k} (hu : u ≠ 0) (r : k) {f : RatFunc k} (hf : f ≠ 0) {b : k}
    (hb : 0 ≤ ordAt (u * b + r) f) : value b (affSubst u r hu f) = value (u * b + r) f := by
  have hd := denom_eval_ne_zero hf hb
  rw [subst_eq, value_div _ (by rw [eval_comp]; simpa using hd), eval_comp, eval_comp, value_def]
  simp

/-- `(u x + r) ∘ (u⁻¹ x - u⁻¹ r) = x`. -/
lemma linear_comp_inv {u : k} (hu : u ≠ 0) (r : k) :
    (C u * X + C r).comp (C u⁻¹ * X + C (-(u⁻¹ * r))) = X := by
  simp only [add_comp, mul_comp, C_comp, X_comp]
  rw [mul_add, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hu, C_1, one_mul, ← C_mul, add_assoc,
    ← C_add]
  rw [show u * -(u⁻¹ * r) + r = 0 by field_simp; ring, C_0, add_zero]

/-- **The substitution with the inverse affine map undoes `affSubst`.** -/
theorem subst_subst {u : k} (hu : u ≠ 0) (r : k) (f : RatFunc k) :
    affSubst u⁻¹ (-(u⁻¹ * r)) (inv_ne_zero hu) (affSubst u r hu f) = f := by
  rw [subst_eq hu r f, subst_div, comp_assoc, comp_assoc, linear_comp_inv hu, comp_X, comp_X,
    ← eq_num_div_denom]

end Subst

/-! ### Transport of κ-coricity -/

section Transport

variable [CharZero k]

lemma isAlgebraic_affine {u r b : k} (hu : u ≠ 0) (hua : IsAlgebraic ℚ u) (hra : IsAlgebraic ℚ r)
    (h : IsAlgebraic ℚ (u * b + r)) : IsAlgebraic ℚ b := by
  have hA : ∀ {x : k}, IsAlgebraic ℚ x ↔ x ∈ algebraicClosure ℚ k := mem_algebraicClosure_iff.symm
  rw [hA] at hua hra h ⊢
  have : b = (u * b + r - r) / u := by field_simp; ring
  rw [this]
  exact div_mem (sub_mem h hra) hua

/-- **κ-coricity is transported by affine changes of coordinate** with algebraic coefficients:
if `f` is κ-coric for `g`, then `f(u x + r)` is κ-coric for `g(u x + r)`. Proved. -/
theorem IsKappaCoric.subst [IsAlgClosed k] {u r : k} (hu : u ≠ 0) (hua : IsAlgebraic ℚ u)
    (hra : IsAlgebraic ℚ r) {g : k[X]} {f : RatFunc k} (hf : IsKappaCoric g f) :
    IsKappaCoric (g.comp (C u * X + C r)) (affSubst u r hu f) := by
  have hF := subst_ne_zero hu r hf.ne_zero
  -- the affine bijection on points and its inverse
  let a : k → k := fun b => u * b + r
  let a' : k → k := fun c => u⁻¹ * c + -(u⁻¹ * r)
  have haa' : ∀ c, a (a' c) = c := fun c => by simp only [a, a']; field_simp; ring
  have ha'a : ∀ b, a' (a b) = b := fun b => by simp only [a, a']; field_simp; ring
  have hord : ∀ P : Option k, ord P (affSubst u r hu f) = ord (P.map a) f := by
    intro P
    cases P with
    | none => exact ordInf_subst hu r hf.ne_zero
    | some b => exact ordAt_subst hu r hf.ne_zero b
  have hmap : ∀ P : Option k, (P.map a').map a = P := by
    intro P; cases P <;> simp [haa']
  refine
    { ne_zero := hF
      poles := fun hc => ?_
      algebraic := fun b hb => ?_
      avoid_inf := by rw [ordInf_subst hu r hf.ne_zero]; exact hf.avoid_inf
      avoid_root := fun e he => ?_
      root_of_unity := fun e he => ?_ }
  · have hfc : f ∉ Set.range RatFunc.C := by
      intro hfc
      apply hc
      apply mem_range_C_of_ordAt_eq_zero hF
      intro b
      rw [ordAt_subst hu r hf.ne_zero]
      simpa using IsKappaCoric.ord_eq_zero_of_mem_range hf.ne_zero hfc (some (u * b + r))
    obtain ⟨⟨P, hP, hu'⟩, Q, R, hQR, hQ, hR⟩ := hf.poles hfc
    refine ⟨⟨P.map a', by change ord (P.map a') _ < 0; rw [hord, hmap]; exact hP,
      fun P' hP' => ?_⟩, Q.map a', R.map a',
      fun h => hQR (by rw [← hmap Q, ← hmap R, h]), by rw [hord, hmap]; exact hQ,
      by rw [hord, hmap]; exact hR⟩
    have e := hu' (P'.map a) (by change ord (P'.map a) f < 0; rw [← hord]; exact hP')
    rw [← e]
    cases P' <;> simp [ha'a]
  · rw [ordAt_subst hu r hf.ne_zero] at hb
    exact isAlgebraic_affine hu hua hra (hf.algebraic _ hb)
  · rw [ordAt_subst hu r hf.ne_zero]
    exact hf.avoid_root _ (by simpa [IsRoot.def, eval_comp] using he)
  · have he' : g.IsRoot (u * e + r) := by simpa [IsRoot.def, eval_comp] using he
    rw [value_subst hu r hf.ne_zero (hf.avoid_root _ he').ge]
    exact hf.root_of_unity _ he'

/-- **Scaling `g` by a non-zero scalar does not change κ-coricity** (same roots). Proved. -/
theorem isKappaCoric_C_mul_iff {c : k} (hc : c ≠ 0) {g : k[X]} {f : RatFunc k} :
    IsKappaCoric (C c * g) f ↔ IsKappaCoric g f := by
  have hr : ∀ e, (C c * g).IsRoot e ↔ g.IsRoot e := fun e => by
    simp [IsRoot.def, hc]
  constructor
  · intro h
    exact ⟨h.ne_zero, h.poles, h.algebraic, h.avoid_inf, fun e he => h.avoid_root e ((hr e).2 he),
      fun e he => h.root_of_unity e ((hr e).2 he)⟩
  · intro h
    exact ⟨h.ne_zero, h.poles, h.algebraic, h.avoid_inf, fun e he => h.avoid_root e ((hr e).1 he),
      fun e he => h.root_of_unity e ((hr e).1 he)⟩

/-- **κ-coricity is invariant under affine changes of coordinate**: `f` is κ-coric for `g` iff
`f(u x + r)` is κ-coric for `g(u x + r)` (`u`, `r` algebraic). Proved. -/
theorem isKappaCoric_subst_iff [IsAlgClosed k] {u r : k} (hu : u ≠ 0) (hua : IsAlgebraic ℚ u)
    (hra : IsAlgebraic ℚ r) {g : k[X]} {f : RatFunc k} :
    IsKappaCoric (g.comp (C u * X + C r)) (affSubst u r hu f) ↔ IsKappaCoric g f := by
  refine ⟨fun h => ?_, fun h => h.subst hu hua hra⟩
  have hua' : IsAlgebraic ℚ u⁻¹ := hua.inv
  have hra' : IsAlgebraic ℚ (-(u⁻¹ * r)) := by
    rw [← mem_algebraicClosure_iff] at hua' hra ⊢
    exact neg_mem (mul_mem hua' hra)
  have := h.subst (inv_ne_zero hu) hua' hra'
  rwa [subst_subst, comp_assoc, linear_comp_inv hu, comp_X] at this

end Transport

/-! ### The 2-torsion polynomial under a change of variables -/

section VariableChange

variable {F : Type*} [Field F]

lemma twoTorsion_toPoly (W : WeierstrassCurve F) :
    W.twoTorsionPolynomial.toPoly =
      C 4 * X ^ 3 + C W.b₂ * X ^ 2 + C (2 * W.b₄) * X + C W.b₆ := rfl

/-- **The 2-torsion polynomial of `C • W`** is `u⁻⁶ · g_W(u² x' + r)` (`x = u² x' + r`). Proved
(over an infinite field, by comparing values; from Mathlib's `variableChange_b₂`, `_b₄`, `_b₆`). -/
theorem twoTorsion_variableChange [Infinite F] (W : WeierstrassCurve F)
    (V : WeierstrassCurve.VariableChange F) :
    (V • W).twoTorsionPolynomial.toPoly =
      C ((V.u⁻¹ : Fˣ) ^ 6 : F) *
        W.twoTorsionPolynomial.toPoly.comp (C ((V.u : F) ^ 2) * X + C V.r) := by
  apply Polynomial.funext
  intro x
  rw [twoTorsion_toPoly, twoTorsion_toPoly, WeierstrassCurve.variableChange_b₂,
    WeierstrassCurve.variableChange_b₄, WeierstrassCurve.variableChange_b₆]
  have hu : (V.u : F) ≠ 0 := V.u.ne_zero
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_comp, Units.val_inv_eq_inv_val]
  field_simp
  ring

end VariableChange

/-! ### The genuine data: independence of the model -/

namespace Genuine

variable (D : InitialThetaData.{0})

/-- The 2-torsion polynomial of `E_mod ×_{F_mod} F̄` is `gMod D`. -/
lemma twoTorsion_baseChange_Emod :
    ((Emod D).baseChange D.Fbar).twoTorsionPolynomial.toPoly = gMod D := by
  rw [twoTorsion_toPoly, gMod, gL, twoTorsion_toPoly]
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
    WeierstrassCurve.map_b₆, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C,
    map_X, map_mul, map_ofNat, Polynomial.map_ofNat]

/-- **`MKappa D` does not depend on the chosen model**: for every elliptic Weierstrass curve `W`
over `F̄` with `j(W) = j(E_F)` there are `u ∈ F̄^×`, `r ∈ F̄` (the change of variables
`x = u² x' + r` from `E_mod` to `W`) such that `f` is κ-coric for `E_mod` iff `f(u² x' + r)` is
κ-coric for the 2-torsion polynomial of `W`. Proved. -/
theorem mem_MKappa_iff_model (W : WeierstrassCurve D.Fbar) [W.IsElliptic]
    (hj : W.j = algebraMap (Fmod D) D.Fbar (jMod D)) :
    ∃ (u : D.Fbarˣ) (r : D.Fbar), ∀ f : RatFunc D.Fbar, f ∈ MKappa D ↔
      IsKappaCoric W.twoTorsionPolynomial.toPoly
        (affSubst ((u : D.Fbar) ^ 2) r (pow_ne_zero _ u.ne_zero) f) := by
  classical
  haveI : (Emod D).IsElliptic := by unfold Emod; infer_instance
  have hj0 : ((Emod D).baseChange D.Fbar).j = W.j := by
    change ((Emod D).map (algebraMap (Fmod D) D.Fbar)).j = W.j
    rw [hj, WeierstrassCurve.map_j]
    unfold Emod
    rw [WeierstrassCurve.ofJ_j]
  obtain ⟨V, hV⟩ := WeierstrassCurve.exists_variableChange_of_j_eq _ _ hj0
  refine ⟨V.u, V.r, fun f => ?_⟩
  rw [← hV, twoTorsion_variableChange, twoTorsion_baseChange_Emod,
    isKappaCoric_C_mul_iff (by simp),
    isKappaCoric_subst_iff _ (Algebra.IsAlgebraic.isAlgebraic _)
      (Algebra.IsAlgebraic.isAlgebraic _)]
  rfl

/-- **The case `W = E_F ×_F F̄`**: the κ-coric functions defined from `E_F` itself (its
2-torsion points give the strictly critical points) correspond to `MKappa D` under the change of
coordinate from `E_mod` to `E_F`. Proved. -/
theorem mem_MKappa_iff_EF :
    ∃ (u : D.Fbarˣ) (r : D.Fbar), ∀ f : RatFunc D.Fbar, f ∈ MKappa D ↔
      IsKappaCoric (D.E.baseChange D.Fbar).twoTorsionPolynomial.toPoly
        (affSubst ((u : D.Fbar) ^ 2) r (pow_ne_zero _ u.ne_zero) f) := by
  apply mem_MKappa_iff_model
  change (D.E.map (algebraMap D.F D.Fbar)).j = _
  rw [WeierstrassCurve.map_j, IsScalarTower.algebraMap_apply (Fmod D) D.F D.Fbar]
  rfl

end Genuine

end Iut.Multiradial.Kappa
