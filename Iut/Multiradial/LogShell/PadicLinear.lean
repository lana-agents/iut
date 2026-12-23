/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Additive automorphisms preserving a bounded open subgroup are `ℚ_p`-linear (MR30 WP-A3)

Let `k` be a normed field with a continuous `ℚ_p`-algebra structure, in which `‖p‖ < 1` (e.g. a
finite extension of `ℚ_p`). An additive automorphism `f` of `k` that maps a bounded open additive
subgroup `L` (e.g. the log-shell `𝓘_k`) onto itself is

* **continuous** (`continuous_of_preserves`): it commutes with multiplication by `p^n`, so it
  preserves the neighbourhood basis `{p^n · L}` of `0`;
* **`ℚ_p`-linear** (`map_smul_of_preserves`): it is `ℚ`-linear, continuous, and `ℚ` is dense in
  `ℚ_p`.

This applies to the action of `Aut(G_v)` on `K_v` obtained by transporting the action on
`𝒪^×(G_v) ⊗ ℚ` through the Kummer identification `𝒪^×(G_v) ⊗ ℚ ≅ K_v`
(`LogShell/KummerAction.lean`). Such an automorphism need not be induced by a field automorphism
(`Aut(G_v)` is larger than `Aut(K_v)` in general), but it preserves the log-shell. So the
`ℚ_p`-structure of the tensor packets `⊗_{ℚ_p} K_v` of IUT III, Proposition 3.2 is respected by
the indeterminacies of the identifications.
-/

namespace Iut.Multiradial.LogShell

open Metric Filter Topology

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [NormedField k] [Algebra ℚ_[p] k]

omit [Algebra ℚ_[p] k] in
theorem map_natCast_mul (f : k ≃+ k) (n : ℕ) (x : k) : f ((n : k) * x) = (n : k) * f x := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

omit hp [Algebra ℚ_[p] k] in
/-- **Continuity**: an additive automorphism of `k` mapping the bounded open subgroup `L` onto
itself is continuous. -/
theorem continuous_of_preserves (hpk : ‖(p : k)‖ < 1) (hp0 : (p : k) ≠ 0) (L : AddSubgroup k)
    (hL : IsOpen (L : Set k)) (hb : Bornology.IsBounded (L : Set k)) (f : k ≃+ k)
    (hf : ∀ x, f x ∈ L ↔ x ∈ L) : Continuous f := by
  refine continuous_of_continuousAt_zero f.toAddMonoidHom ?_
  obtain ⟨r, hr, hrL⟩ := Metric.isOpen_iff.1 hL 0 L.zero_mem
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hpos : 0 < ‖(p : k)‖ := norm_pos_iff.2 hp0
  have hlim : Tendsto (fun n : ℕ => ‖(p : k)‖ ^ n * (|R| + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hpos.le hpk).mul_const (|R| + 1)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  refine ⟨‖(p : k)‖ ^ n * r, mul_pos (pow_pos hpos n) hr, fun {x} hx => ?_⟩
  simp only [dist_zero_right, AddEquiv.coe_toAddMonoidHom, map_zero] at hx ⊢
  set y : k := ((p : k) ^ n)⁻¹ * x with hy
  have hpn : (p : k) ^ n ≠ 0 := pow_ne_zero n hp0
  have hxy : x = ((p ^ n : ℕ) : k) * y := by
    rw [hy, Nat.cast_pow, mul_inv_cancel_left₀ hpn]
  have hyL : y ∈ L := by
    apply hrL
    rw [mem_ball_zero_iff, hy, norm_mul, norm_inv, norm_pow]
    rw [inv_mul_lt_iff₀ (pow_pos hpos n)]
    exact hx
  have hfy : f y ∈ L := (hf y).2 hyL
  have hfyR : ‖f y‖ ≤ |R| + 1 := by
    have := hR hfy
    rw [mem_closedBall_zero_iff] at this
    linarith [le_abs_self R]
  rw [hxy, map_natCast_mul, norm_mul, Nat.cast_pow, norm_pow]
  calc ‖(p : k)‖ ^ n * ‖f y‖ ≤ ‖(p : k)‖ ^ n * (|R| + 1) :=
        mul_le_mul_of_nonneg_left hfyR (pow_nonneg hpos.le n)
    _ < ε := hn

omit [Algebra ℚ_[p] k] in
theorem map_ratCast_mul [CharZero k] (f : k ≃+ k) (q : ℚ) (x : k) :
    f ((q : k) * x) = (q : k) * f x := by
  rw [← Rat.smul_def, map_rat_smul, Rat.smul_def]

/-- **`ℚ_p`-linearity**: a continuous additive automorphism of `k` is `ℚ_p`-linear, for a
continuous `ℚ_p`-algebra structure (`ℚ` is dense in `ℚ_p`). -/
theorem map_smul_of_continuous [CharZero k] (hc : Continuous (algebraMap ℚ_[p] k)) (f : k ≃+ k)
    (hf : Continuous f) (c : ℚ_[p]) (x : k) : f (c • x) = c • f x := by
  have h : (fun c : ℚ_[p] => f (algebraMap ℚ_[p] k c * x)) =
      fun c => algebraMap ℚ_[p] k c * f x :=
    (Padic.denseRange_ratCast p).equalizer (hf.comp (hc.mul continuous_const))
      (hc.mul continuous_const) (funext fun q => by
        simp only [Function.comp_apply, map_ratCast]
        exact map_ratCast_mul f q x)
  rw [Algebra.smul_def, Algebra.smul_def]
  exact congrFun h c

/-- **The `ℚ_p`-linear automorphism** underlying an additive automorphism of `k` that maps the
bounded open subgroup `L` onto itself. -/
noncomputable def linearEquivOfPreserves [CharZero k] (hc : Continuous (algebraMap ℚ_[p] k))
    (hpk : ‖(p : k)‖ < 1) (L : AddSubgroup k) (hL : IsOpen (L : Set k))
    (hb : Bornology.IsBounded (L : Set k)) (f : k ≃+ k) (hf : ∀ x, f x ∈ L ↔ x ∈ L) :
    k ≃ₗ[ℚ_[p]] k :=
  { f with
    map_smul' := map_smul_of_continuous hc f
      (continuous_of_preserves hpk (Nat.cast_ne_zero.2 hp.out.ne_zero) L hL hb f hf) }

@[simp] theorem linearEquivOfPreserves_apply [CharZero k] (hc : Continuous (algebraMap ℚ_[p] k))
    (hpk : ‖(p : k)‖ < 1) (L : AddSubgroup k) (hL : IsOpen (L : Set k))
    (hb : Bornology.IsBounded (L : Set k)) (f : k ≃+ k) (hf : ∀ x, f x ∈ L ↔ x ∈ L) (x : k) :
    linearEquivOfPreserves hc hpk L hL hb f hf x = f x := rfl

end Iut.Multiradial.LogShell
