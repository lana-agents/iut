/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.QbarExtension
import TemperedFundamentalGroups.Setup.Schmidt
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Automatic continuity on `\bar{ℚ}` ([AbsTopIII] Cor 1.10 (h), continuity)

[AbsTopIII] Cor 1.10 (h) (`Topics in Absolute Anabelian Geometry III.txt` l.2512–2530) obtains the
topology of the field `\bar{k}_{NF}` of Thm 1.9 (e) from the decomposition groups. This file proves
the field-theoretic core: for `L ⊆ \bar{ℚ}_p` finite over `ℚ_p`, a field automorphism `τ₀` of
`\bar{ℚ} ⊆ \bar{ℚ}_p` (`qbar p`) which preserves the subfield `F = \bar{ℚ}^{G_L}` fixed by
`G_L = Gal(\bar{ℚ}_p / L)` is **continuous** (`continuous_of_preserves_fixed`).

Proof. `F = \bar{ℚ} ∩ L` (Galois theory of `\bar{ℚ}_p / L`), so the norm of `\bar{ℚ}_p` gives a
discrete valuation ring `O_F` of `F` (`‖x‖^[L:ℚ_p] ∈ p^ℤ`, from the spectral norm formula;
`isDiscreteValuationRing_unitBall`), and `O_F` is henselian (`henselianLocalRing_unitBall`: a
simple root modulo the maximal ideal lifts to a root in `\bar{ℚ}`, which is `G_L`-invariant by the
uniqueness of Hensel lifts in the unit ball of `\bar{ℚ}`). `τ₀` transports `O_F` to a second
henselian discrete valuation ring of `F`, so by **F. K. Schmidt's theorem**
(`TemperedFundamentalGroups.eq_of_isHenselianDVR'`) `τ₀` preserves `O_F`. Every `x` in the unit
ball of `\bar{ℚ}` is a root of the monic polynomial `∏_{y ∈ G_L x} (X - y) ∈ O_F[X]`, so `τ₀ x` is
integral over the unit ball of `\bar{ℚ}`, i.e. `τ₀` preserves the unit ball; hence
`‖τ₀ x‖ ≤ p ‖x‖`.

* `FieldLiftAlgOf π`: `FieldLiftNFOf π` (`FieldLiftNF.lean`) without the continuity of `τ₀`;
* **`fieldLiftNFOf_of_fieldLiftAlgOf`**: for `π : P →* G_L` surjective and `L / ℚ_p` finite,
  `FieldLiftAlgOf π → FieldLiftNFOf π` (an automorphism compatible with `Aut(P)` preserves
  `\bar{ℚ}^{G_L}`). This is step (d) of the MR9 plan, "Wave 3".
-/

noncomputable section

namespace Iut.Multiradial.PrimeStrip

open Polynomial IsLocalRing

/-! ### The unit ball of an ultrametric normed field -/

section UnitBall

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- **The unit ball** `{x : ‖x‖ ≤ 1}` of an ultrametric normed field, as a valuation subring. -/
def unitBall : ValuationSubring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ hx (norm_nonneg _) hy
  one_mem' := by simp
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  zero_mem' := by simp
  neg_mem' {x} hx := by simpa using hx
  mem_or_inv_mem' x := by
    by_cases h : ‖x‖ ≤ 1
    · exact Or.inl h
    · right
      change ‖x⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.1 h).le

variable {K}

lemma mem_unitBall {x : K} : x ∈ unitBall K ↔ ‖x‖ ≤ 1 := Iff.rfl

lemma isUnit_unitBall_iff (x : unitBall K) : IsUnit x ↔ ‖(x : K)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ((u : unitBall K) : K) * ((u⁻¹ : (unitBall K)ˣ) : unitBall K) = 1 := by
      rw [← Subring.coe_mul, u.mul_inv]
      rfl
    have ha : ‖((u : unitBall K) : K)‖ ≤ 1 := (u : unitBall K).2
    have hb : ‖(((u⁻¹ : (unitBall K)ˣ) : unitBall K) : K)‖ ≤ 1 :=
      ((u⁻¹ : (unitBall K)ˣ) : unitBall K).2
    have h2 := congrArg norm h1
    rw [norm_mul, norm_one] at h2
    by_contra hne
    have hlt : ‖((u : unitBall K) : K)‖ < 1 := lt_of_le_of_ne ha hne
    have : ‖((u : unitBall K) : K)‖ * ‖(((u⁻¹ : (unitBall K)ˣ) : unitBall K) : K)‖ < 1 :=
      lt_of_lt_of_le (mul_lt_of_lt_of_le_one_of_nonneg hlt hb (norm_nonneg _)) le_rfl
    exact this.ne h2
  · intro h
    have hx0 : (x : K) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact zero_ne_one h
    have hinv : (x : K)⁻¹ ∈ unitBall K := by
      change ‖(x : K)⁻¹‖ ≤ 1
      rw [norm_inv, h, inv_one]
    exact isUnit_of_mul_eq_one x ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hx0))

lemma mem_maximalIdeal_unitBall_iff (x : unitBall K) :
    x ∈ maximalIdeal (unitBall K) ↔ ‖(x : K)‖ < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_unitBall_iff]
  exact ⟨fun h => lt_of_le_of_ne x.2 h, fun h => h.ne⟩

end UnitBall

/-! ### Transport along ring isomorphisms -/

section Transport

/-- A ring isomorphic to a henselian local ring is henselian. -/
theorem henselianLocalRing_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [HenselianLocalRing A] (e : A ≃+* B) : HenselianLocalRing B := by
  haveI : IsLocalRing B := e.isLocalRing
  refine ⟨fun f hf a₀ h₁ h₂ => ?_⟩
  have hmap : ∀ (q : B[X]) (b : B), (q.map (e.symm : B →+* A)).eval (e.symm b) = e.symm (q.eval b) :=
    fun q b => by rw [eval_map, eval₂_at_apply]
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian (f.map (e.symm : B →+* A))
    (hf.map _) (e.symm a₀) (by
      rw [hmap, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
      exact (mem_maximalIdeal _).1 h₁) (by
      rw [derivative_map, hmap, isUnit_map_iff]
      exact h₂)
  refine ⟨e a, ?_, ?_⟩
  · have h := congrArg e ha.eq_zero
    rw [← e.apply_symm_apply a, hmap, RingEquiv.apply_symm_apply, map_zero] at h
    rw [IsRoot, ← e.apply_symm_apply (e a), RingEquiv.symm_apply_apply] at *
    simpa using h
  · rw [mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff e.symm, map_sub,
      RingEquiv.symm_apply_apply]
    exact (mem_maximalIdeal _).1 ha'

/-- `O.comap τ ≃ O` for a field automorphism `τ`. -/
def comapRingEquiv {K : Type*} [Field K] (O : ValuationSubring K) (τ : K ≃+* K) :
    O.comap (τ : K →+* K) ≃+* O where
  toFun x := ⟨τ x, x.2⟩
  invFun y := ⟨τ.symm y, by
    rw [ValuationSubring.mem_comap]
    change τ (τ.symm y) ∈ O
    rw [RingEquiv.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply (x : K))
  right_inv y := Subtype.ext (τ.apply_symm_apply (y : K))
  map_mul' x y := Subtype.ext (map_mul τ (x : K) y)
  map_add' x y := Subtype.ext (map_add τ (x : K) y)

/-- A henselian discrete valuation ring is preserved by every field automorphism (F. K. Schmidt). -/
theorem comap_eq_of_isHenselianDVR {K : Type*} [Field K] {O : ValuationSubring K}
    (hO : TemperedFundamentalGroups.IsHenselianDVR O) (τ : K ≃+* K) :
    O.comap (τ : K →+* K) = O := by
  haveI := hO.1
  haveI := hO.2
  refine TemperedFundamentalGroups.eq_of_isHenselianDVR' ⟨?_, ?_⟩ hO
  · exact RingEquivClass.isDiscreteValuationRing (comapRingEquiv O τ).symm
  · exact henselianLocalRing_of_ringEquiv (comapRingEquiv O τ).symm

end Transport

/-! ### The `G_L`-fixed part of `\bar{ℚ}` -/

variable {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- The action of `g ∈ G_L` on `\bar{ℚ}`. -/
def galQbar (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) : qbar p ≃+* qbar p where
  toFun x := ⟨g x, mem_qbar_map g.toRingEquiv x.2⟩
  invFun x := ⟨g.symm x, mem_qbar_map g.symm.toRingEquiv x.2⟩
  left_inv x := Subtype.ext (g.symm_apply_apply (x : PadicAlgCl p))
  right_inv x := Subtype.ext (g.apply_symm_apply (x : PadicAlgCl p))
  map_mul' x y := Subtype.ext (map_mul g (x : PadicAlgCl p) y)
  map_add' x y := Subtype.ext (map_add g (x : PadicAlgCl p) y)

@[simp]
lemma coe_galQbar (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : qbar p) :
    ((galQbar g x : qbar p) : PadicAlgCl p) = g x := rfl

/-- `G_L` acts isometrically. -/
lemma norm_algEquiv (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (y : PadicAlgCl p) : ‖g y‖ = ‖y‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv (g.restrictScalars ℚ_[p]) y).symm

variable (L) in
/-- **`F = \bar{ℚ}^{G_L}`**, the subfield of `\bar{ℚ}` fixed by `G_L = Gal(\bar{ℚ}_p / L)`
(`= \bar{ℚ} ∩ L`, `mem_of_mem_fixedQbar`). -/
def fixedQbar : Subfield (qbar p) where
  carrier := {x | ∀ g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p, g (x : PadicAlgCl p) = x}
  mul_mem' {x y} hx hy g := by
    change g ((x : PadicAlgCl p) * y) = (x : PadicAlgCl p) * y
    rw [map_mul, hx g, hy g]
  one_mem' g := by
    change g 1 = 1
    exact map_one g
  add_mem' {x y} hx hy g := by
    change g ((x : PadicAlgCl p) + y) = (x : PadicAlgCl p) + y
    rw [map_add, hx g, hy g]
  zero_mem' g := by
    change g 0 = 0
    exact map_zero g
  neg_mem' {x} hx g := by
    change g (-(x : PadicAlgCl p)) = -(x : PadicAlgCl p)
    rw [map_neg, hx g]
  inv_mem' x hx g := by
    change g ((x : PadicAlgCl p)⁻¹) = (x : PadicAlgCl p)⁻¹
    rw [map_inv₀, hx g]

lemma mem_fixedQbar {x : qbar p} :
    x ∈ fixedQbar L ↔ ∀ g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p, g (x : PadicAlgCl p) = x := Iff.rfl

/-- The elements of `\bar{ℚ}^{G_L}` lie in `L` (Galois theory of `\bar{ℚ}_p / L`). -/
lemma mem_of_mem_fixedQbar {x : qbar p} (hx : x ∈ fixedQbar L) : (x : PadicAlgCl p) ∈ L := by
  have h := (IsGalois.mem_bot_iff_fixed (k := L) (K := PadicAlgCl p) (x : PadicAlgCl p)).2 hx
  rw [IntermediateField.mem_bot] at h
  obtain ⟨y, hy⟩ := h
  rw [← hy]
  exact y.2

lemma norm_natCast_p : ‖((p : ℕ) : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h, padicNormE.norm_p]

lemma one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

/-- **The norm on `L` is discrete**: `‖x‖^[L:ℚ_p] ∈ p^ℤ` for `x ≠ 0` in `L` (spectral norm
formula `‖x‖ = ‖N(x)‖^{1/n}`, `n ∣ [L : ℚ_p]`). -/
lemma exists_norm_pow_eq_zpow [FiniteDimensional ℚ_[p] L] {x : PadicAlgCl p} (hxL : x ∈ L)
    (hx0 : x ≠ 0) : ∃ z : ℤ, ‖x‖ ^ Module.finrank ℚ_[p] L = (p : ℝ) ^ z := by
  set y : L := ⟨x, hxL⟩
  have hint : IsIntegral ℚ_[p] y := Algebra.IsIntegral.isIntegral y
  have hmin : minpoly ℚ_[p] x = minpoly ℚ_[p] y :=
    minpoly.algebraMap_eq (algebraMap L (PadicAlgCl p)).injective y
  obtain ⟨m, hm⟩ := minpoly.degree_dvd hint
  set c := (minpoly ℚ_[p] x).coeff 0
  have hc0 : c ≠ 0 := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral x) hx0
  have hn : (minpoly ℚ_[p] x).natDegree ≠ 0 :=
    (minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)).ne'
  have hnorm : ‖x‖ = ‖c‖ ^ (1 / (minpoly ℚ_[p] x).natDegree : ℝ) := by
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm_eq_norm_coeff_zero_rpow]
  refine ⟨-c.valuation * m, ?_⟩
  rw [hnorm, hm, ← hmin, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  have : (1 / ((minpoly ℚ_[p] x).natDegree : ℝ)) * (((minpoly ℚ_[p] x).natDegree * m : ℕ) : ℝ) =
      (m : ℝ) := by
    push_cast
    field_simp
  rw [this, Real.rpow_natCast, Padic.norm_eq_zpow_neg_valuation hc0, ← zpow_natCast,
    ← zpow_mul]

/-! ### `O_F` is a henselian discrete valuation ring -/

section DVR

variable [FiniteDimensional ℚ_[p] L]

local notation "F" => fixedQbar (p := p) L

lemma norm_coe_fixed (x : F) : ‖x‖ = ‖((x : qbar p) : PadicAlgCl p)‖ := rfl

lemma finrank_pos' : 0 < Module.finrank ℚ_[p] L := Module.finrank_pos

lemma exists_norm_pow_eq_zpow' (x : F) (hx0 : x ≠ 0) :
    ∃ z : ℤ, ‖x‖ ^ Module.finrank ℚ_[p] L = (p : ℝ) ^ (-z) := by
  obtain ⟨z, hz⟩ := exists_norm_pow_eq_zpow (mem_of_mem_fixedQbar x.2) (by
    intro h
    apply hx0
    exact Subtype.ext (Subtype.ext h))
  exact ⟨-z, by rw [neg_neg, norm_coe_fixed]; exact hz⟩

/-- `p ∈ F` has norm `p⁻¹`. -/
lemma norm_natCast_p_fixed : ‖((p : ℕ) : F)‖ = (p : ℝ)⁻¹ := by
  rw [norm_coe_fixed]
  push_cast
  exact norm_natCast_p

lemma exists_pos_level : ∃ k : ℕ, 0 < k ∧ ∃ x : F,
    ‖x‖ ^ Module.finrank ℚ_[p] L = (p : ℝ) ^ (-(k : ℤ)) := by
  refine ⟨Module.finrank ℚ_[p] L, finrank_pos', (p : F), ?_⟩
  rw [norm_natCast_p_fixed, inv_pow, zpow_neg, zpow_natCast]

lemma level_nonneg {x : F} {z : ℤ} (hx : ‖x‖ ≤ 1)
    (hz : ‖x‖ ^ Module.finrank ℚ_[p] L = (p : ℝ) ^ (-z)) : 0 ≤ z := by
  have h1 : (p : ℝ) ^ (-z) ≤ 1 := hz ▸ pow_le_one₀ (norm_nonneg _) hx
  have h2 := (zpow_le_one_iff_right₀ one_lt_p).1 h1
  omega

lemma zpow_p_injective {a b : ℤ} (h : (p : ℝ) ^ a = (p : ℝ) ^ b) : a = b :=
  zpow_right_injective₀ (by linarith [one_lt_p (p := p)]) (one_lt_p (p := p)).ne' h

open Classical in
/-- **`O_F` is a discrete valuation ring** (its value group lies in `p^{ℤ / [L : ℚ_p]}`). -/
theorem isDiscreteValuationRing_unitBall : IsDiscreteValuationRing (unitBall F) := by
  set d := Module.finrank ℚ_[p] L
  have hd : d ≠ 0 := finrank_pos'.ne'
  let k₀ := Nat.find (exists_pos_level (p := p) (L := L))
  have hk₀ := Nat.find_spec (exists_pos_level (p := p) (L := L))
  have hk₀min : ∀ k, 0 < k → ∀ x : F, ‖x‖ ^ d = (p : ℝ) ^ (-(k : ℤ)) → k₀ ≤ k :=
    fun k hk x hx => Nat.find_min' _ ⟨hk, x, hx⟩
  obtain ⟨hk₀pos, ϖ, hϖ⟩ := hk₀
  have hpd : ∀ (a b : ℕ), ((p : ℝ) ^ (-(a : ℤ))) * (p : ℝ) ^ (-(b : ℤ)) =
      (p : ℝ) ^ (-((a + b : ℕ) : ℤ)) := by
    intro a b
    rw [← zpow_add₀ (by positivity)]
    push_cast
    ring_nf
  have hϖ1 : ‖ϖ‖ ≤ 1 := by
    by_contra h
    have := level_nonneg (p := p) (L := L) (x := ϖ⁻¹) (z := -(k₀ : ℤ)) (by
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.1 h).le) (by
      rw [norm_inv, inv_pow, hϖ, neg_neg, zpow_neg, inv_inv])
    omega
  have hϖ0 : ϖ ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow hd] at hϖ
    exact (zpow_pos (by linarith [one_lt_p (p := p)]) _).ne' hϖ.symm
  -- every nonzero element of `O_F` is `ϖ^n u` with `‖u‖ = 1`
  have key : ∀ k : ℕ, ∀ x : F, ‖x‖ ^ d = (p : ℝ) ^ (-(k : ℤ)) →
      ∃ n : ℕ, ∃ u : F, ‖u‖ = 1 ∧ x = ϖ ^ n * u := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hx
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · refine ⟨0, x, ?_, by rw [pow_zero, one_mul]⟩
        rw [Nat.cast_zero, neg_zero, zpow_zero] at hx
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hd).1 hx
      · have hle := hk₀min k hk x hx
        obtain ⟨n, u, hu, hxu⟩ := ih (k - k₀) (by omega) (x / ϖ) (by
          rw [norm_div, div_pow, hx, hϖ, ← zpow_sub₀ (by positivity)]
          congr 1
          push_cast [hle]
          ring)
        refine ⟨n + 1, u, hu, ?_⟩
        rw [pow_succ, mul_comm (ϖ ^ n) ϖ, mul_assoc, ← hxu, mul_div_cancel₀ _ hϖ0]
  have levelOf : ∀ x : F, x ≠ 0 → ‖x‖ ≤ 1 → ∃ k : ℕ, ‖x‖ ^ d = (p : ℝ) ^ (-(k : ℤ)) := by
    intro x hx0 hx1
    obtain ⟨z, hz⟩ := exists_norm_pow_eq_zpow' x hx0
    refine ⟨z.toNat, ?_⟩
    rw [Int.toNat_of_nonneg (level_nonneg hx1 hz)]
    exact hz
  refine IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨⟨ϖ, hϖ1⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [isUnit_unitBall_iff]
    intro h
    change ‖ϖ‖ = 1 at h
    rw [h, one_pow] at hϖ
    have := zpow_p_injective (p := p) (hϖ.symm.trans (zpow_zero _).symm)
    omega
  · intro a b hab
    by_contra hne
    rw [not_or, isUnit_unitBall_iff, isUnit_unitBall_iff] at hne
    have ha1 : ‖(a : F)‖ < 1 := lt_of_le_of_ne a.2 hne.1
    have hb1 : ‖(b : F)‖ < 1 := lt_of_le_of_ne b.2 hne.2
    have ha0 : (a : F) ≠ 0 := by
      intro h
      have : (ϖ : F) = 0 := by
        have := congrArg Subtype.val hab
        rw [Subring.coe_mul, h, zero_mul] at this
        exact this
      exact hϖ0 this
    have hb0 : (b : F) ≠ 0 := by
      intro h
      have : (ϖ : F) = 0 := by
        have := congrArg Subtype.val hab
        rw [Subring.coe_mul, h, mul_zero] at this
        exact this
      exact hϖ0 this
    obtain ⟨ka, hka⟩ := levelOf a ha0 a.2
    obtain ⟨kb, hkb⟩ := levelOf b hb0 b.2
    have hkapos : 0 < ka := by
      rcases Nat.eq_zero_or_pos ka with h | h
      · rw [h, Nat.cast_zero, neg_zero, zpow_zero] at hka
        exact absurd ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hd).1 hka) ha1.ne
      · exact h
    have hkbpos : 0 < kb := by
      rcases Nat.eq_zero_or_pos kb with h | h
      · rw [h, Nat.cast_zero, neg_zero, zpow_zero] at hkb
        exact absurd ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hd).1 hkb) hb1.ne
      · exact h
    have hka' := hk₀min ka hkapos _ hka
    have hkb' := hk₀min kb hkbpos _ hkb
    have hprod : ‖ϖ‖ ^ d = (p : ℝ) ^ (-((ka + kb : ℕ) : ℤ)) := by
      have := congrArg (fun y : unitBall F => ‖(y : F)‖ ^ d) hab
      simp only [Subring.coe_mul, norm_mul, mul_pow] at this
      rw [← hpd, ← hka, ← hkb]
      exact this
    have := zpow_p_injective (p := p) (hϖ.symm.trans hprod)
    omega
  · intro x hx0
    have hx0' : (x : F) ≠ 0 := fun h => hx0 (Subtype.ext h)
    obtain ⟨k, hk⟩ := levelOf x hx0' x.2
    obtain ⟨n, u, hu, hxu⟩ := key k x hk
    have hu1 : u ∈ unitBall F := hu.le
    have huu : IsUnit (⟨u, hu1⟩ : unitBall F) := (isUnit_unitBall_iff _).2 hu
    refine ⟨huu.unit, Subtype.ext ?_⟩
    simp [hxu]

end DVR

end Iut.Multiradial.PrimeStrip
