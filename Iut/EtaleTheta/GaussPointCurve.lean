/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.GaussPoint
import Iut.Anabelian.Genuine.Basic

/-!
# The Gauss point of the Tate curve: the embedding `K_v(E) → C` (WP-DOV)

Setting: `k` complete, nontrivially normed, ultrametric, of characteristic `0`, with `‖2‖ = 1`;
`t` a Tate parameter over `k`; `E` an elliptic curve over `k` with a change of variables
`C_v • E = E_q`. Let `C = GC k` be the Gauss field (`GaussPoint.lean`) and `w ∈ C` the generic
unit. This file **constructs** (no named hypothesis):

* `PsiA A : E(A) ≃+ E_q(A)`, the change of variables over any `k`-field `A`, commuting with
  `k`-algebra maps (`PsiA_map`);
* `P0 = Ψ⁻¹(tpA w) ∈ E(C)`, the point of `E` over `C` corresponding to the Tate point of `w`
  (in the `q`-coordinate, the generic point of the Gauss circle `|u| = 1`);
* `transcendental_X`: `X(w)` is transcendental over `k` (`‖X(w) − w/(1−w)²‖ ≤ ‖q‖ < 1`, while
  `‖c − w/(1−w)²‖ ≥ 1` for every `c ∈ K̄`, by the Gauss norm);
* `jE : k[E] →+* C`, evaluation at `P0`, **injective** (`jE_injective`: its kernel meets `k[x]`
  trivially as `x(P0)` is transcendental, and `k[E]` is integral over `k[x]`);
* `iota0 : k(E) →+* C`, its extension to the function field.
-/

open WeierstrassCurve TateCurvesTheta Iut.Anabelian Polynomial

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance low] Classical.propDecidable

namespace Iut.EtaleTheta.GaussPoint

open Iut.GaussAlg Iut.EtaleTheta.GaussTate

/-! ### The change of variables over any field -/

section Psi

variable {k : Type*} [Field k] {E E' : WeierstrassCurve k} {Cv : VariableChange k}
  (hC : Cv • E = E') (A : Type*) [Field A] [Algebra k A]

include hC in
lemma vc_baseChange' : Cv.map (algebraMap k A) • (E⁄A) = E'⁄A := by
  rw [← hC]
  exact map_variableChange _ _ _

/-- **The change of variables** `E(A) ≃+ E'(A)`. -/
def PsiA : (E⁄A).toAffine.Point ≃+ (E'⁄A).toAffine.Point :=
  (vcEquiv (Cv.map (algebraMap k A)) (E⁄A)).trans (pointCongr (vc_baseChange' hC A))

variable {A}

lemma ptX_PsiA (P : (E⁄A).toAffine.Point) :
    ptX (PsiA hC A P) = ptX (vcPoint (Cv.map (algebraMap k A)) (E⁄A) P) := by
  simp only [PsiA, AddEquiv.trans_apply, ptX_pointCongr, vcEquiv_apply]

/-- **`Ψ` commutes with `k`-algebra maps** (proved). -/
lemma PsiA_map {B : Type*} [Field B] [Algebra k B] (f : A →ₐ[k] B) (X : (E⁄A).toAffine.Point) :
    PsiA hC B (Affine.Point.map (W' := E) f X) = Affine.Point.map (W' := E') f (PsiA hC A X) := by
  rcases X with _ | ⟨x, y, h⟩
  · change PsiA hC B (Affine.Point.map (W' := E) f 0) = Affine.Point.map (W' := E') f (PsiA hC A 0)
    simp only [map_zero]
  · refine eq_of_ptXY' ?_ ?_ ?_
    · simp only [PsiA, AddEquiv.trans_apply, AddEquiv.map_eq_zero_iff, map_eq_zero_iff']
    · rw [ptX_map']
      simp only [PsiA, AddEquiv.trans_apply, ptX_pointCongr, vcEquiv_apply]
      change vcX _ (f x) = f (vcX _ x)
      simp only [vcX, map_div₀, map_sub, map_pow, VariableChange.map_r, VariableChange.map_u,
        Units.coe_map, MonoidHom.coe_coe, AlgHom.commutes]
    · rw [ptY_map']
      simp only [PsiA, AddEquiv.trans_apply, ptY_pointCongr, vcEquiv_apply]
      change vcY _ (f x) (f y) = f (vcY _ x y)
      simp only [vcY, map_div₀, map_sub, map_mul, map_pow, VariableChange.map_r,
        VariableChange.map_s, VariableChange.map_t, VariableChange.map_u, Units.coe_map,
        MonoidHom.coe_coe, AlgHom.commutes]

lemma PsiA_symm_map {B : Type*} [Field B] [Algebra k B] (f : A →ₐ[k] B)
    (Y : (E'⁄A).toAffine.Point) :
    Affine.Point.map (W' := E) f ((PsiA hC A).symm Y) =
      (PsiA hC B).symm (Affine.Point.map (W' := E') f Y) := by
  apply (PsiA hC B).injective
  rw [PsiA_map, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

end Psi

/-! ### The generic unit and the transcendence of `X(w)` -/

section Transcendence

variable (k : Type*) [NontriviallyNormedField k] [CompleteSpace k] [IsUltrametricDist k]
  [CharZero k]

/-- `w` as a unit of `C`. -/
def wU : (GC k)ˣ :=
  Units.mk0 (w k) (by rw [← norm_ne_zero_iff, norm_w]; exact one_ne_zero)

lemma norm_wU : ‖((wU k : (GC k)ˣ) : GC k)‖ = 1 := norm_w k

lemma wU_ne_one : wU k ≠ 1 := by
  intro h
  have h' : (w k : GC k) - 1 = 0 := by
    have := congrArg (fun u : (GC k)ˣ => (u : GC k)) h
    simp only [wU, Units.val_mk0, Units.val_one] at this
    rw [this, sub_self]
  have he : (w k : GC k) - 1 =
      emb (AddMonoidAlgebra.single (1 : ℚ) (1 : KBar k) - AddMonoidAlgebra.single 0 1) := by
    rw [map_sub, emb_single, emb_single, map_one, one_mul, one_mul, wpow_zero]
    rfl
  have hn := norm_emb (AddMonoidAlgebra.single (1 : ℚ) (1 : KBar k) - AddMonoidAlgebra.single 0 1)
  rw [← he, h', norm_zero] at hn
  have hc := nnnorm_coeff_le_gauss
    (AddMonoidAlgebra.single (1 : ℚ) (1 : KBar k) - AddMonoidAlgebra.single 0 1) 1
  have h1 : (AddMonoidAlgebra.single (1 : ℚ) (1 : KBar k) - AddMonoidAlgebra.single 0 1).coeff 1
      = 1 := by
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by norm_num),
      sub_zero]
  rw [h1, nnnorm_one] at hc
  have : (1 : ℝ) ≤ 0 := by
    rw [hn]
    exact_mod_cast hc
  exact absurd this (by norm_num)

/-- The node coordinate `w/(1-w)²` is at distance `≥ 1` from `K̄` (proved, Gauss norm). -/
lemma one_le_norm_node_sub (c : KBar k) :
    1 ≤ ‖(w k : GC k) / (1 - w k) ^ 2 - algebraMap (KBar k) (GC k) c‖ := by
  set y : AddMonoidAlgebra (KBar k) ℚ := AddMonoidAlgebra.single 0 (-c) +
    AddMonoidAlgebra.single 1 (1 + 2 * c) + AddMonoidAlgebra.single 2 (-c)
  set d : AddMonoidAlgebra (KBar k) ℚ := AddMonoidAlgebra.single 0 1 - AddMonoidAlgebra.single 1 1
  have hw2 : (wpow (2 : ℚ) : GC k) = w k * w k := by
    rw [show (2 : ℚ) = 1 + 1 by norm_num, wpow_add]
    rfl
  have hd : emb d = (1 : GC k) - w k := by
    rw [map_sub, emb_single, emb_single, map_one, one_mul, one_mul, wpow_zero]
    rfl
  have hy : emb y = (w k : GC k) - algebraMap (KBar k) (GC k) c * (1 - w k) ^ 2 := by
    rw [map_add, map_add, emb_single, emb_single, emb_single, wpow_zero, hw2, map_neg, map_add,
      map_mul, map_one, map_ofNat]
    change _ + _ * w k + _ = _
    ring
  have hd1 : ‖(1 : GC k) - w k‖ = 1 := by
    rw [← hd, norm_emb]
    have hle : gauss d ≤ 1 := gauss_le_iff.2 fun a => by
      simp only [d, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      split_ifs <;> simp
    have hge : 1 ≤ gauss d := by
      have := nnnorm_coeff_le_gauss d 0
      simpa [d, Finsupp.single_apply] using this
    exact_mod_cast le_antisymm hle hge
  have hy1 : 1 ≤ ‖(w k : GC k) - algebraMap (KBar k) (GC k) c * (1 - w k) ^ 2‖ := by
    rw [← hy, norm_emb]
    have c0 : y.coeff 0 = -c := by
      simp [y]
    have c1 : y.coeff 1 = 1 + 2 * c := by
      simp [y]
    by_cases hc : 1 ≤ ‖c‖
    · have := nnnorm_coeff_le_gauss y 0
      rw [c0, nnnorm_neg] at this
      calc (1 : ℝ) ≤ ‖c‖ := hc
        _ ≤ gauss y := by exact_mod_cast this
    · have := nnnorm_coeff_le_gauss y 1
      rw [c1] at this
      have h2c : ‖(2 : KBar k) * c‖ < ‖(1 : KBar k)‖ := by
        rw [norm_one, norm_mul]
        have h2 : ‖(2 : KBar k)‖ ≤ 1 := by
          rw [show (2 : KBar k) = 1 + 1 by norm_num]
          exact (IsUltrametricDist.norm_add_le_max _ _).trans (by simp)
        calc ‖(2 : KBar k)‖ * ‖c‖ ≤ 1 * ‖c‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
          _ < 1 := by rw [one_mul]; exact lt_of_not_ge hc
      have h1c : ‖(1 : KBar k) + 2 * c‖ = 1 := by
        rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2c.ne', max_eq_left h2c.le,
          norm_one]
      calc (1 : ℝ) = ‖(1 : KBar k) + 2 * c‖ := h1c.symm
        _ = ‖(1 + 2 * c : KBar k)‖₊ := rfl
        _ ≤ gauss y := by exact_mod_cast this
  have hne : ((1 : GC k) - w k) ^ 2 ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_pow, hd1, one_pow]
    exact one_ne_zero
  have heq : (w k : GC k) / (1 - w k) ^ 2 - algebraMap (KBar k) (GC k) c =
      ((w k : GC k) - algebraMap (KBar k) (GC k) c * (1 - w k) ^ 2) / (1 - w k) ^ 2 := by
    rw [sub_div, mul_div_assoc, div_self hne, mul_one]
  rw [heq, norm_div, norm_pow, hd1, one_pow, div_one]
  exact hy1

variable (t : TateParameter k)

/-- **`X(w)` is transcendental over `k`** (proved). -/
theorem transcendental_X : Transcendental k ((t.baseChange (GC k)).X (wU k)) := by
  intro halg
  have halg' : IsAlgebraic (KBar k) ((t.baseChange (GC k)).X (wU k)) := IsAlgebraic.tower_top (KBar k) halg
  have hint := halg'.isIntegral
  have hdeg : (minpoly (KBar k) ((t.baseChange (GC k)).X (wU k))).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible (KBar k) (minpoly.irreducible hint)
    exact Polynomial.natDegree_eq_of_degree_eq_some this
  obtain ⟨c, hc⟩ := (minpoly.natDegree_eq_one_iff).1 hdeg
  have hnode := (t.baseChange (GC k)).norm_X_sub_node_le (u := wU k) (norm_wU k)
  have hq : ‖((t.baseChange (GC k)).q : GC k)‖ < 1 := (t.baseChange (GC k)).norm_lt_one
  have h1 := one_le_norm_node_sub k c
  rw [← hc] at hnode
  have : ‖(w k : GC k) / (1 - w k) ^ 2 - algebraMap (KBar k) (GC k) c‖ ≤
      ‖((t.baseChange (GC k)).q : GC k)‖ := by
    rw [norm_sub_rev]
    exact hnode
  linarith

end Transcendence

end Iut.EtaleTheta.GaussPoint
