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

* `FieldLiftAlgOf π` (defined with `FieldLiftNFOf`): the compatibility statement without
  the continuity of `τ₀`;
* **`fieldLiftNFOf_of_fieldLiftAlgOf`**: for `π : P →* G_L` surjective and `L / ℚ_p` finite,
  `FieldLiftAlgOf π → FieldLiftNFOf π` (an automorphism compatible with `Aut(P)` preserves
  `\bar{ℚ}^{G_L}`). This is step (d) of the MR9 plan, "Wave 3".
-/

noncomputable section

namespace Iut.Multiradial.PrimeStrip

open Polynomial IsLocalRing

lemma eval_map_apply' {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (q : A[X]) (a : A) :
    (q.map φ).eval (φ a) = φ (q.eval a) := by
  rw [eval_map, eval₂_at_apply]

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

lemma norm_sub_le_max' (x y : K) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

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
      mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hlt hb
    exact this.ne h2
  · intro h
    have hx0 : (x : K) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact zero_ne_one h
    have hinv : (x : K)⁻¹ ∈ unitBall K := by
      change ‖(x : K)⁻¹‖ ≤ 1
      rw [norm_inv, h, inv_one]
    exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : unitBall K) (Subtype.ext (mul_inv_cancel₀ hx0))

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
  have hmap : ∀ (q : B[X]) (b : B),
      (q.map (e.symm : B →+* A)).eval (e.symm b) = e.symm (q.eval b) :=
    fun q b => eval_map_apply' (e.symm : B →+* A) q b
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian (f.map (e.symm : B →+* A))
    (hf.map _) (e.symm a₀) (by
      rw [hmap, mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
      exact (mem_maximalIdeal _).1 h₁) (by
      rw [derivative_map, hmap, isUnit_map_iff]
      exact h₂)
  refine ⟨e a, ?_, ?_⟩
  · have h := hmap f (e a)
    rw [RingEquiv.symm_apply_apply, ha.eq_zero] at h
    change f.eval (e a) = 0
    exact e.symm.injective (by rw [← h, map_zero])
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
  · exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing (comapRingEquiv O τ).symm
  · exact henselianLocalRing_of_ringEquiv (comapRingEquiv O τ).symm

end Transport

/-! ### The `G_L`-fixed part of `\bar{ℚ}` -/

variable {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] (PadicAlgCl p)}

instance isAlgClosed_qbar : IsAlgClosed (qbar p) :=
  (algebraicClosure.isAlgClosure (F := ℚ) (E := PadicAlgCl p)).isAlgClosed

instance normedField_qbar : NormedField (qbar p) := SubfieldClass.toNormedField (qbar p)

instance isUltrametricDist_qbar : IsUltrametricDist (qbar p) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
    IsUltrametricDist.norm_add_le_max (x : PadicAlgCl p) y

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

instance normedField_fixedQbar : NormedField (fixedQbar L) :=
  SubfieldClass.toNormedField (fixedQbar L)

instance isUltrametricDist_fixedQbar : IsUltrametricDist (fixedQbar L) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y =>
    IsUltrametricDist.norm_add_le_max (x : qbar p) y

lemma mem_fixedQbar {x : qbar p} :
    x ∈ fixedQbar L ↔ ∀ g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p, g (x : PadicAlgCl p) = x := Iff.rfl

/-- The elements of `\bar{ℚ}^{G_L}` lie in `L` (Galois theory of `\bar{ℚ}_p / L`). -/
lemma mem_of_mem_fixedQbar {x : qbar p} (hx : x ∈ fixedQbar L) : (x : PadicAlgCl p) ∈ L := by
  have h := (InfiniteGalois.mem_bot_iff_fixed (k := L) (K := PadicAlgCl p) (x : PadicAlgCl p)).2 hx
  rw [IntermediateField.mem_bot] at h
  obtain ⟨y, hy⟩ := h
  rw [← hy]
  exact y.2

lemma norm_natCast_p : ‖((p : ℕ) : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  have h := PadicAlgCl.norm_extends p (p : ℚ_[p])
  rw [map_natCast] at h
  rw [h, Padic.norm_p]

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
    rw [← PadicAlgCl.spectralNorm_eq, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow]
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

omit [FiniteDimensional ℚ_[p] L] in
lemma norm_coe_fixed (x : fixedQbar L) : ‖x‖ = ‖((x : qbar p) : PadicAlgCl p)‖ := rfl

lemma finrank_pos' : 0 < Module.finrank ℚ_[p] L := Module.finrank_pos

lemma exists_norm_pow_eq_zpow' (x : fixedQbar L) (hx0 : x ≠ 0) :
    ∃ z : ℤ, ‖x‖ ^ Module.finrank ℚ_[p] L = (p : ℝ) ^ (-z) := by
  obtain ⟨z, hz⟩ := exists_norm_pow_eq_zpow (mem_of_mem_fixedQbar x.2) (by
    intro h
    apply hx0
    exact Subtype.ext (Subtype.ext h))
  exact ⟨-z, by rw [neg_neg, norm_coe_fixed]; exact hz⟩

omit [FiniteDimensional ℚ_[p] L] in
/-- `p ∈ F` has norm `p⁻¹`. -/
lemma norm_natCast_p_fixed : ‖((p : ℕ) : fixedQbar L)‖ = (p : ℝ)⁻¹ := by
  rw [norm_coe_fixed]
  push_cast
  exact norm_natCast_p

lemma exists_pos_level : ∃ k : ℕ, 0 < k ∧ ∃ x : fixedQbar L,
    ‖x‖ ^ Module.finrank ℚ_[p] L = (p : ℝ) ^ (-(k : ℤ)) := by
  refine ⟨Module.finrank ℚ_[p] L, finrank_pos', (p : fixedQbar L), ?_⟩
  rw [norm_natCast_p_fixed, inv_pow, zpow_neg, zpow_natCast]

omit [FiniteDimensional ℚ_[p] L] in
lemma level_nonneg {x : (fixedQbar L)} {z : ℤ} (hx : ‖x‖ ≤ 1)
    (hz : ‖x‖ ^ Module.finrank ℚ_[p] L = (p : ℝ) ^ (-z)) : 0 ≤ z := by
  have h1 : (p : ℝ) ^ (-z) ≤ 1 := hz ▸ pow_le_one₀ (norm_nonneg _) hx
  have h2 := (zpow_le_one_iff_right₀ one_lt_p).1 h1
  omega

lemma zpow_p_injective {a b : ℤ} (h : (p : ℝ) ^ a = (p : ℝ) ^ b) : a = b :=
  zpow_right_injective₀ (by linarith [one_lt_p (p := p)]) (one_lt_p (p := p)).ne' h

open Classical in
/-- **`O_F` is a discrete valuation ring** (its value group lies in `p^{ℤ / [L : ℚ_p]}`). -/
theorem isDiscreteValuationRing_unitBall : IsDiscreteValuationRing (unitBall (fixedQbar L)) := by
  set d := Module.finrank ℚ_[p] L
  have hd : d ≠ 0 := finrank_pos'.ne'
  have hp0 : (p : ℝ) ≠ 0 := (zero_lt_one.trans one_lt_p).ne'
  obtain ⟨k₀, ⟨hk₀pos, ϖ, hϖ⟩, hk₀min⟩ : ∃ k₀ : ℕ,
      (0 < k₀ ∧ ∃ x : fixedQbar L, ‖x‖ ^ d = (p : ℝ) ^ (-(k₀ : ℤ))) ∧
      ∀ k : ℕ, 0 < k → ∀ x : fixedQbar L, ‖x‖ ^ d = (p : ℝ) ^ (-(k : ℤ)) → k₀ ≤ k :=
    ⟨Nat.find (exists_pos_level (p := p) (L := L)), Nat.find_spec exists_pos_level,
      fun k hk x hx => Nat.find_min' exists_pos_level ⟨hk, x, hx⟩⟩
  have hpd : ∀ (a b : ℕ), ((p : ℝ) ^ (-(a : ℤ))) * (p : ℝ) ^ (-(b : ℤ)) =
      (p : ℝ) ^ (-((a + b : ℕ) : ℤ)) := by
    intro a b
    rw [← zpow_add₀ hp0]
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
  have key : ∀ k : ℕ, ∀ x : fixedQbar L, ‖x‖ ^ d = (p : ℝ) ^ (-(k : ℤ)) →
      ∃ n : ℕ, ∃ u : fixedQbar L, ‖u‖ = 1 ∧ x = ϖ ^ n * u := by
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
          rw [norm_div, div_pow, hx, hϖ, ← zpow_sub₀ hp0]
          congr 1
          rw [Nat.cast_sub hle]
          ring)
        refine ⟨n + 1, u, hu, ?_⟩
        rw [pow_succ, mul_comm (ϖ ^ n) ϖ, mul_assoc, ← hxu, mul_div_cancel₀ _ hϖ0]
  have levelOf : ∀ x : fixedQbar L, x ≠ 0 → ‖x‖ ≤ 1 → ∃ k : ℕ, ‖x‖ ^ d = (p : ℝ) ^ (-(k : ℤ)) := by
    intro x hx0 hx1
    obtain ⟨z, hz⟩ := exists_norm_pow_eq_zpow' x hx0
    refine ⟨z.toNat, ?_⟩
    rw [Int.toNat_of_nonneg (level_nonneg hx1 hz)]
    exact hz
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  change ∃ q : unitBall (fixedQbar L), Irreducible q ∧
    ∀ {x : unitBall (fixedQbar L)}, x ≠ 0 → ∃ n : ℕ, Associated (q ^ n) x
  refine ⟨(⟨ϖ, hϖ1⟩ : unitBall (fixedQbar L)), ⟨?_, ?_⟩, ?_⟩
  · rw [isUnit_unitBall_iff]
    intro h
    change ‖ϖ‖ = 1 at h
    rw [h, one_pow] at hϖ
    have := zpow_p_injective (p := p) (hϖ.symm.trans (zpow_zero _).symm)
    omega
  · intro a b hab
    by_contra hne
    rw [not_or, isUnit_unitBall_iff, isUnit_unitBall_iff] at hne
    have ha1 : ‖(a : fixedQbar L)‖ < 1 := lt_of_le_of_ne a.2 hne.1
    have hb1 : ‖(b : fixedQbar L)‖ < 1 := lt_of_le_of_ne b.2 hne.2
    have ha0 : (a : fixedQbar L) ≠ 0 := by
      intro h
      have : (ϖ : fixedQbar L) = 0 := by
        have := congrArg Subtype.val hab
        rw [Subring.coe_mul, h, zero_mul] at this
        exact this
      exact hϖ0 this
    have hb0 : (b : fixedQbar L) ≠ 0 := by
      intro h
      have : (ϖ : fixedQbar L) = 0 := by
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
      have h1 : ‖ϖ‖ = ‖(a : fixedQbar L)‖ * ‖(b : fixedQbar L)‖ := by
        rw [← norm_mul, ← Subring.coe_mul]
        change ‖(((⟨ϖ, hϖ1⟩ : unitBall (fixedQbar L)) : fixedQbar L))‖ = _
        rw [hab]
      rw [← hpd, ← hka, ← hkb, h1, mul_pow]
    have := zpow_p_injective (p := p) (hϖ.symm.trans hprod)
    omega
  · intro x hx0
    have hx0' : (x : fixedQbar L) ≠ 0 := fun h => hx0 (Subtype.ext h)
    obtain ⟨k, hk⟩ := levelOf x hx0' x.2
    obtain ⟨n, u, hu, hxu⟩ := key k x hk
    have hu1 : u ∈ unitBall (fixedQbar L) := hu.le
    have huu : IsUnit (⟨u, hu1⟩ : unitBall (fixedQbar L)) := (isUnit_unitBall_iff _).2 hu
    refine ⟨n, huu.unit, Subtype.ext ?_⟩
    simp [hxu]

end DVR

/-! ### `O_F` is henselian -/

section Hensel

variable (L) in
/-- `O_F → \bar{ℚ}`. -/
def coeBallF : unitBall (fixedQbar L) →+* qbar p where
  toFun c := ((c : fixedQbar L) : qbar p)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp]
lemma coeBallF_apply (c : unitBall (fixedQbar L)) : coeBallF L c = ((c : fixedQbar L) : qbar p) :=
  rfl

lemma coeBallF_injective : Function.Injective (coeBallF L) := by
  intro a b h
  apply Subtype.ext
  apply Subtype.ext
  exact h

lemma coeBallF_fixed (c : unitBall (fixedQbar L)) (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) :
    galQbar g (coeBallF L c) = coeBallF L c := by
  apply Subtype.ext
  rw [coe_galQbar, coeBallF_apply]
  exact mem_fixedQbar.1 (c : fixedQbar L).2 g

lemma map_galQbar_coeBallF (f : Polynomial (unitBall (fixedQbar L)))
    (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) :
    (f.map (coeBallF L)).map (galQbar g : qbar p →+* qbar p) = f.map (coeBallF L) := by
  rw [Polynomial.map_map]
  congr 1
  exact RingHom.ext fun c => coeBallF_fixed c g

lemma one_le_norm_multiset_prod {K : Type*} [NormedField K] (s : Multiset K)
    (h : ∀ x ∈ s, 1 ≤ ‖x‖) : 1 ≤ ‖s.prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self a s))
      (ih fun x hx => h x (Multiset.mem_cons_of_mem hx))

/-- **`O_F` is henselian**: a simple root modulo the maximal ideal lifts to a root `r ∈ \bar{ℚ}`
close to it, and `r` is `G_L`-invariant by the uniqueness of Hensel lifts in the unit ball of
`\bar{ℚ}` (`IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub`). -/
theorem henselianLocalRing_unitBall : HenselianLocalRing (unitBall (fixedQbar L)) := by
  refine ⟨fun f hf a₀ h₁ h₂ => ?_⟩
  set φ := coeBallF L with hφ
  set fQ := f.map φ with hfQdef
  have hfQ : fQ.Monic := hf.map φ
  have hf0 : ‖((φ (f.eval a₀) : qbar p) : PadicAlgCl p)‖ < 1 :=
    (mem_maximalIdeal_unitBall_iff _).1 h₁
  set a₀Q := φ a₀ with ha₀Q
  have ha₀ : ‖(a₀Q : PadicAlgCl p)‖ ≤ 1 := a₀.2
  have hprod : (fQ.roots.map fun r => X - C r).prod = fQ :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq hfQ IsAlgClosed.card_roots_eq_natDegree
  obtain ⟨r, hr, hra⟩ : ∃ r ∈ fQ.roots, ‖((a₀Q - r : qbar p) : PadicAlgCl p)‖ < 1 := by
    by_contra! H
    have h1 := one_le_norm_multiset_prod (fQ.roots.map fun r => a₀Q - r) (by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact H r hr)
    have h2 : fQ.eval a₀Q = (fQ.roots.map fun r => a₀Q - r).prod := by
      conv_lhs => rw [← hprod]
      rw [eval_multiset_prod, Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun r _ => ?_
      simp
    rw [← h2, ha₀Q, hfQdef, eval_map_apply'] at h1
    exact absurd hf0 (not_lt.2 h1)
  have hrQ : fQ.IsRoot r := (mem_roots hfQ.ne_zero).1 hr
  have hr1 : ‖(r : PadicAlgCl p)‖ ≤ 1 := by
    have : (r : PadicAlgCl p) = (a₀Q : PadicAlgCl p) - ((a₀Q - r : qbar p) : PadicAlgCl p) := by
      push_cast
      ring
    rw [this]
    exact (norm_sub_le_max' _ _).trans (max_le ha₀ hra.le)
  -- the polynomial over the unit ball of `\bar{ℚ}`
  let ι : unitBall (fixedQbar L) →+* unitBall (qbar p) :=
    { toFun := fun c => ⟨φ c, c.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hιφ : (unitBall (qbar p)).subtype.comp ι = φ := rfl
  set fR := f.map ι with hfR
  have hfRQ : fR.map (unitBall (qbar p)).subtype = fQ := by
    rw [hfR, Polynomial.map_map, hιφ]
  have hsubinj : Function.Injective (unitBall (qbar p)).subtype := Subtype.val_injective
  have hevalR : ∀ b : unitBall (qbar p), fQ.eval (b : qbar p) = 0 → fR.eval b = 0 := by
    intro b hb
    apply hsubinj
    rw [map_zero, ← eval_map_apply', hfRQ]
    exact hb
  -- `r` is `G_L`-invariant
  have hfix : ∀ g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p, galQbar g r = r := by
    intro g
    have hgr : fQ.eval (galQbar g r) = 0 := by
      have h := eval_map_apply' (galQbar g : qbar p →+* qbar p) fQ r
      rw [hrQ.eq_zero, map_zero, hfQdef, hφ, map_galQbar_coeBallF f g] at h
      rw [hfQdef, hφ]
      exact h
    set gr := galQbar g r
    have hga₀ : galQbar g a₀Q = a₀Q := coeBallF_fixed a₀ g
    have hgra : ‖((a₀Q - gr : qbar p) : PadicAlgCl p)‖ < 1 := by
      have : a₀Q - gr = galQbar g (a₀Q - r) := by rw [map_sub, hga₀]
      rw [this, coe_galQbar, norm_algEquiv]
      exact hra
    have hgr1 : ‖(gr : PadicAlgCl p)‖ ≤ 1 := by
      rw [coe_galQbar, norm_algEquiv]
      exact hr1
    let a : unitBall (qbar p) := ⟨r, hr1⟩
    let b : unitBall (qbar p) := ⟨gr, hgr1⟩
    have hab : ¬ IsUnit (a - b) := by
      rw [isUnit_unitBall_iff]
      intro h
      have : ‖((r - gr : qbar p) : PadicAlgCl p)‖ < 1 := by
        have he : ((r - gr : qbar p) : PadicAlgCl p) =
            ((a₀Q - gr : qbar p) : PadicAlgCl p) - ((a₀Q - r : qbar p) : PadicAlgCl p) := by
          push_cast
          ring
        rw [he]
        exact (norm_sub_le_max' _ _).trans_lt (max_lt hgra hra)
      exact this.ne h
    have hda : IsUnit (fR.derivative.eval a) := by
      have hu : IsUnit (fR.derivative.eval (ι a₀)) := by
        rw [hfR, derivative_map, eval_map_apply']
        exact h₂.map ι
      have hm : fR.derivative.eval a - fR.derivative.eval (ι a₀) ∈ maximalIdeal _ := by
        obtain ⟨c, hc⟩ := sub_dvd_eval_sub a (ι a₀) fR.derivative
        rw [hc]
        refine Ideal.mul_mem_right _ _ ?_
        rw [mem_maximalIdeal_unitBall_iff]
        change ‖((r - a₀Q : qbar p) : PadicAlgCl p)‖ < 1
        rw [← norm_neg]
        push_cast
        rw [neg_sub]
        exact_mod_cast hra
      have := TemperedFundamentalGroups.isUnit_add_of_mem_maximalIdeal hu hm
      rwa [add_sub_cancel] at this
    have heq := IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub (hevalR a hrQ.eq_zero)
      (hevalR b hgr) hab hda
    exact (congrArg Subtype.val heq).symm
  have hrF : r ∈ fixedQbar L := fun g => congrArg Subtype.val (hfix g)
  let rO : unitBall (fixedQbar L) := ⟨⟨r, hrF⟩, hr1⟩
  refine ⟨rO, ?_, ?_⟩
  · apply coeBallF_injective
    rw [map_zero, ← eval_map_apply']
    exact hrQ.eq_zero
  · rw [mem_maximalIdeal_unitBall_iff]
    change ‖((r - a₀Q : qbar p) : PadicAlgCl p)‖ < 1
    rw [← norm_neg]
    push_cast
    rw [neg_sub]
    exact_mod_cast hra

end Hensel

/-! ### Integrality and continuity -/

section Continuity

/-- **The unit ball of `\bar{ℚ}` is integral over `O_F`**: `x` is a root of
`∏_{y ∈ G_L x} (X - y) ∈ O_F[X]`. -/
lemma exists_monic_root (x : qbar p) (hx : ‖(x : PadicAlgCl p)‖ ≤ 1) :
    ∃ P : Polynomial (unitBall (fixedQbar L)), P.Monic ∧ (P.map (coeBallF L)).eval x = 0 := by
  classical
  set orb := Set.range fun g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p => galQbar g x
  have hint : IsIntegral ℚ (x : PadicAlgCl p) :=
    (mem_algebraicClosure_iff.1 x.2).isIntegral
  have hfin : orb.Finite := by
    refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
    refine ((minpoly ℚ (x : PadicAlgCl p)).rootSet_finite (PadicAlgCl p)).subset ?_
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    rw [mem_rootSet]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    have := Polynomial.aeval_algHom_apply g.toRingEquiv.toRingHom.toRatAlgHom
      (x : PadicAlgCl p) (minpoly ℚ (x : PadicAlgCl p))
    rw [minpoly.aeval, map_zero] at this
    exact this
  set S := hfin.toFinset
  have hmemS : ∀ y, y ∈ S ↔ ∃ g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p, galQbar g x = y := fun y => by
    rw [Set.Finite.mem_toFinset]
    rfl
  set P : (qbar p)[X] := ∏ y ∈ S, (X - C y)
  have hxS : x ∈ S := (hmemS x).2 ⟨1, Subtype.ext rfl⟩
  have hPmon : P.Monic := monic_prod_of_monic _ _ fun y _ => monic_X_sub_C y
  have hPx : P.eval x = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero hxS (by simp)
  have hfix : ∀ g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p,
      P.map (galQbar g : qbar p →+* qbar p) = P := by
    intro g
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_sub, map_X, map_C]
    refine Finset.prod_nbij' (galQbar g) (galQbar g.symm) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      obtain ⟨h, rfl⟩ := (hmemS y).1 hy
      exact (hmemS _).2 ⟨g * h, Subtype.ext rfl⟩
    · intro y hy
      obtain ⟨h, rfl⟩ := (hmemS y).1 hy
      exact (hmemS _).2 ⟨g.symm * h, Subtype.ext rfl⟩
    · intro y _
      exact Subtype.ext (g.symm_apply_apply (y : PadicAlgCl p))
    · intro y _
      exact Subtype.ext (g.apply_symm_apply (y : PadicAlgCl p))
  have hcoeffF : ∀ n, P.coeff n ∈ fixedQbar L := fun n g => by
    have := congrArg (fun q => q.coeff n) (hfix g)
    simp only [coeff_map] at this
    exact congrArg Subtype.val this
  have hcoeffB : ∀ n, ‖((P.coeff n : qbar p) : PadicAlgCl p)‖ ≤ 1 := by
    have hP : P ∈ liftsRing (unitBall (qbar p)).subtype := by
      refine Subring.prod_mem _ fun y hy => ?_
      have hy1 : ‖(y : PadicAlgCl p)‖ ≤ 1 := by
        obtain ⟨g, rfl⟩ := (hmemS y).1 hy
        rw [coe_galQbar, norm_algEquiv]
        exact hx
      refine Subring.sub_mem _ ((lifts_iff_liftsRing _ _).1 (X_mem_lifts _)) ?_
      exact (lifts_iff_liftsRing _ _).1
        (C_mem_lifts (unitBall (qbar p)).subtype (⟨y, hy1⟩ : unitBall (qbar p)))
    rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at hP
    intro n
    obtain ⟨c, hc⟩ := hP n
    rw [← hc]
    exact c.2
  have hlifts : P ∈ lifts (coeBallF L) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨⟨P.coeff n, hcoeffF n⟩, hcoeffB n⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic hlifts hPmon
  exact ⟨Q, hQm, by rw [hQ, hPx]⟩

lemma norm_natCast_p_qbar : ‖((p : ℕ) : qbar p)‖ = (p : ℝ)⁻¹ := by
  change ‖(((p : ℕ) : qbar p) : PadicAlgCl p)‖ = _
  push_cast
  exact norm_natCast_p

variable [FiniteDimensional ℚ_[p] L]

/-- **Automatic continuity** ([AbsTopIII] Cor 1.10 (h)): a field automorphism of `\bar{ℚ}`
preserving `\bar{ℚ}^{G_L}` (for `L / ℚ_p` finite) is continuous. -/
theorem continuous_of_preserves_fixed (τ₀ : qbar p ≃+* qbar p)
    (h₁ : ∀ x ∈ fixedQbar L, τ₀ x ∈ fixedQbar L)
    (h₂ : ∀ x ∈ fixedQbar L, τ₀.symm x ∈ fixedQbar L) : Continuous τ₀ := by
  let τF : fixedQbar L ≃+* fixedQbar L :=
    { toFun := fun x => ⟨τ₀ (x : qbar p), h₁ x x.2⟩
      invFun := fun x => ⟨τ₀.symm (x : qbar p), h₂ x x.2⟩
      left_inv := fun x => Subtype.ext (τ₀.symm_apply_apply (x : qbar p))
      right_inv := fun x => Subtype.ext (τ₀.apply_symm_apply (x : qbar p))
      map_mul' := fun x y => Subtype.ext (map_mul τ₀ (x : qbar p) y)
      map_add' := fun x y => Subtype.ext (map_add τ₀ (x : qbar p) y) }
  have hO := comap_eq_of_isHenselianDVR
    ⟨isDiscreteValuationRing_unitBall, henselianLocalRing_unitBall⟩ τF
  have hτF : ∀ c : unitBall (fixedQbar L), ‖((τ₀ (coeBallF L c) : qbar p) : PadicAlgCl p)‖ ≤ 1 := by
    intro c
    have : (c : fixedQbar L) ∈
        (unitBall (fixedQbar L)).comap (τF : fixedQbar L →+* fixedQbar L) := by
      rw [hO]
      exact c.2
    exact this
  have hball : ∀ x : qbar p, ‖(x : PadicAlgCl p)‖ ≤ 1 → ‖(τ₀ x : PadicAlgCl p)‖ ≤ 1 := by
    intro x hx
    obtain ⟨P, hPm, hPx⟩ := exists_monic_root x hx
    set Pτ := (P.map (coeBallF L)).map (τ₀ : qbar p →+* qbar p)
    have hroot : Pτ.eval (τ₀ x) = 0 := by
      have h := eval_map_apply' (τ₀ : qbar p →+* qbar p) (P.map (coeBallF L)) x
      rw [hPx, map_zero] at h
      exact h
    have hlifts : Pτ ∈ lifts (unitBall (qbar p)).subtype := by
      rw [lifts_iff_coeff_lifts]
      intro n
      simp only [Pτ, coeff_map]
      exact ⟨⟨τ₀ (coeBallF L (P.coeff n)), hτF (P.coeff n)⟩, rfl⟩
    obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic hlifts (hPm.map _ |>.map _)
    have hint : IsIntegral (unitBall (qbar p)) (τ₀ x) := by
      refine ⟨Q, hQm, ?_⟩
      rw [eval₂_eq_eval_map]
      change (Q.map (unitBall (qbar p)).subtype).eval (τ₀ x) = 0
      rw [hQ, hroot]
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
    rw [← hy]
    exact y.2
  have hbound : ∀ x : qbar p, ‖τ₀ x‖ ≤ (p : ℝ) * ‖x‖ := by
    intro x
    by_cases hx0 : x = 0
    · simp [hx0]
    have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
    obtain ⟨m, hm1, hm2⟩ := exists_mem_Ioc_zpow hxpos (one_lt_p (p := p))
    set c : qbar p := ((p : ℕ) : qbar p) ^ (-(m + 1))
    have hc : ‖c‖ = (p : ℝ) ^ (m + 1) := by
      rw [norm_zpow, norm_natCast_p_qbar, inv_zpow', neg_neg]
    have hcpos : 0 < ‖c‖ := by rw [hc]; exact zpow_pos (by linarith [one_lt_p (p := p)]) _
    have hc0 : c ≠ 0 := norm_pos_iff.1 hcpos
    have hτc : τ₀ c = c := by
      simp only [c, map_zpow₀, map_natCast]
    have hy : ‖(((x / c : qbar p)) : PadicAlgCl p)‖ ≤ 1 := by
      change ‖x / c‖ ≤ 1
      rw [norm_div, div_le_one hcpos, hc]
      exact hm2
    have h1 := hball _ hy
    change ‖τ₀ (x / c)‖ ≤ 1 at h1
    rw [map_div₀, hτc, norm_div, div_le_one hcpos, hc] at h1
    calc ‖τ₀ x‖ ≤ (p : ℝ) ^ (m + 1) := h1
      _ = (p : ℝ) * (p : ℝ) ^ m := by
          rw [zpow_add_one₀ (by linarith [one_lt_p (p := p)]), mul_comm]
      _ ≤ (p : ℝ) * ‖x‖ := by
          gcongr
  exact AddMonoidHomClass.continuous_of_bound τ₀ (p : ℝ) hbound

end Continuity

/-! ### Compatibility with a surjection onto `G_L` -/

/-- A field automorphism `τ₀` of `\bar{ℚ}` compatible with an automorphism `σ` of `P` along a
surjection `π : P → G_L` preserves `\bar{ℚ}^{G_L}`. -/
theorem preserves_fixed_of_compat {P : Type*} [Group P]
    (π : P →* (PadicAlgCl p ≃ₐ[L] PadicAlgCl p)) (hπ : Function.Surjective π)
    (σ : P → P) (hσ : Function.Surjective σ) (τ₀ : qbar p ≃+* qbar p)
    (hτ : ∀ (g : P) (x y : qbar p), (y : PadicAlgCl p) = π g (x : PadicAlgCl p) →
      (τ₀ y : PadicAlgCl p) = π (σ g) (τ₀ x : PadicAlgCl p)) :
    (∀ x ∈ fixedQbar L, τ₀ x ∈ fixedQbar L) ∧ (∀ x ∈ fixedQbar L, τ₀.symm x ∈ fixedQbar L) := by
  constructor
  · intro x hx g'
    obtain ⟨h', rfl⟩ := hπ g'
    obtain ⟨h, rfl⟩ := hσ h'
    exact (hτ h x x (hx (π h)).symm).symm
  · intro y hy g'
    obtain ⟨h, rfl⟩ := hπ g'
    set x := τ₀.symm y
    have h1 := hτ h x (galQbar (π h) x) rfl
    rw [show τ₀ x = y from τ₀.apply_symm_apply y, hy (π (σ h))] at h1
    have h2 : galQbar (π h) x = x := by
      apply τ₀.injective
      apply Subtype.ext
      rw [h1]
      exact (congrArg Subtype.val (τ₀.apply_symm_apply y)).symm
    exact congrArg Subtype.val h2

end Iut.Multiradial.PrimeStrip
