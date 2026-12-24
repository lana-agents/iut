/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Kummer rigidity of Galois-natural automorphisms of `F̄^×` (MR30 Phase I, WP-H2c)

This file contains the number-theoretic core of the proof of IUT I, Corollary 5.3 (i)
(`references/iut1.txt`, l.8801–8846) for the global model Frobenioids `F^⊛`, `F^⊚` of IUT I,
Example 5.1. IUT I proves Corollary 5.3 (i) from "the category-theoreticity of the
'isomorphism `M^⊛(†D^⊚) ≅ †M^⊛`' of Example 5.1, (v)", i.e. from Kummer theory. This file proves
the following statement directly, by a Kummer argument. It is used in
`Multiradial/Theater/NFBridge.lean`.

**Theorem** (`NFKummer.eq_self`). Let `F` be a number field, `E` an algebraically closed Galois
extension of `F` (e.g. `F̄`), and `K₀ ⊆ E` a finite extension of `F`. Let `ψ : E → E` satisfy:

* `ψ` is multiplicative on `E^×`, maps `E^×` to `E^×` and is injective on `E^×`;
* `ψ` maps `K^×` into `K` for every finite extension `K₀ ⊆ K ⊆ E`;
* `ψ (σ y) = σ (ψ y)` for every `σ ∈ Gal(E/K₀)` and `y ∈ E^×`;
* `ψ` maps nonzero algebraic integers of `K₀` to algebraic integers.

Then `ψ y = y` for all `y ≠ 0`.

## Proof

1. (`exists_zpow_on_roots`) `μ_m(E)` is cyclic, so `ψ` acts on it as `ζ ↦ ζ^λ` for some
   `λ = λ_m ∈ ℤ`.
2. (`kummer_step`, the Kummer step) For `x ∈ K^×` choose `y ∈ E` with `y^m = x`. For
   `σ ∈ Gal(E/K)`, `σ y = y ζ` with `ζ ∈ μ_m`, so `w := ψ(y) y^{-λ}` is fixed by `Gal(E/K)`,
   hence lies in `K` (infinite Galois theory, `InfiniteGalois.fixedField_fixingSubgroup`). So
   `ψ(x) = x^λ w^m`, i.e. `ψ(x) ≡ x^λ mod K^{×m}`.
3. (`roots_fixed`, the valuation step) Let `q` be a prime of `O_{K₀}` and `π ∈ O_{K₀}` with
   `v_q(π) = 1`. `ψ(π)` is a nonzero algebraic integer of `K₀`, say `v_q(ψ π) = k ≥ 0`. Step 2
   gives `k ≡ λ_m mod m` for all `m`. Since `ψ` is injective on `μ_m`, `λ_m` is prime to `m`;
   so `k = 1`, i.e. `λ_m ≡ 1 mod m`: `ψ` fixes all roots of unity.
4. (`eq_one_of_forall_pow`) Hence `ψ(x)/x ∈ ⋂_m K^{×m}`. In a number field this intersection is
   `1`: an element of it has valuation `0` at every prime, so it is a unit, and in the unit group
   (finitely generated, Dirichlet's unit theorem, Mathlib's `basisModTorsion`) an element that is
   an `m`-th power for every `m` is `1`.

All inputs are Mathlib theorems (infinite Galois theory, Dedekind domains, Dirichlet's unit
theorem); there are no named hypotheses.
-/

noncomputable section

namespace Iut

namespace Frobenioid

namespace NFKummer

open NumberField IsDedekindDomain

/-! ### Multiplicative maps on `E^×` -/

section Mul

variable {E : Type*} [Field E] {ψ : E → E} (hne : ∀ y : E, y ≠ 0 → ψ y ≠ 0)
  (hmul : ∀ y z : E, y ≠ 0 → z ≠ 0 → ψ (y * z) = ψ y * ψ z)

include hne hmul in
lemma map_one' : ψ 1 = 1 := by
  have h := hmul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  exact mul_left_cancel₀ (hne 1 one_ne_zero) (by rw [mul_one]; exact h.symm)

include hne hmul in
lemma map_pow' {y : E} (hy : y ≠ 0) (n : ℕ) : ψ (y ^ n) = ψ y ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact map_one' hne hmul
  | succ n ih => rw [pow_succ, hmul _ _ (pow_ne_zero n hy) hy, ih, pow_succ]

include hne hmul in
lemma map_inv' {y : E} (hy : y ≠ 0) : ψ y⁻¹ = (ψ y)⁻¹ := by
  have h := hmul y y⁻¹ hy (inv_ne_zero hy)
  rw [mul_inv_cancel₀ hy, map_one' hne hmul] at h
  exact eq_inv_of_mul_eq_one_right h.symm

include hne hmul in
lemma map_zpow' {y : E} (hy : y ≠ 0) (n : ℤ) : ψ (y ^ n) = ψ y ^ n := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, map_pow' hne hmul hy]
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc, map_inv' hne hmul (pow_ne_zero _ hy), map_pow' hne hmul hy]

include hne hmul in
/-- **Step 1**: `ψ` acts on `μ_m(E)` as a power `ζ ↦ ζ^λ` (`μ_m(E)` is cyclic). -/
lemma exists_zpow_on_roots (m : ℕ) (hm : 0 < m) :
    ∃ l : ℤ, ∀ ζ : E, ζ ^ m = 1 → ψ ζ = ζ ^ l := by
  haveI : NeZero m := ⟨hm.ne'⟩
  have hmem : ∀ ζ : rootsOfUnity m E,
      Units.mk0 (ψ ((ζ : Eˣ) : E)) (hne _ (Units.ne_zero _)) ∈ rootsOfUnity m E := by
    intro ζ
    rw [mem_rootsOfUnity]
    ext
    have h := (mem_rootsOfUnity m (ζ : Eˣ)).1 ζ.2
    have h' := congrArg Units.val h
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at h'
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
    rw [← map_pow' hne hmul (Units.ne_zero _), h', map_one' hne hmul]
  let f : rootsOfUnity m E →* rootsOfUnity m E :=
    { toFun := fun ζ => ⟨_, hmem ζ⟩
      map_one' := Subtype.ext (Units.ext (by simp [map_one' hne hmul]))
      map_mul' := fun a b => Subtype.ext (Units.ext (by
        simp [hmul _ _ (Units.ne_zero (a : Eˣ)) (Units.ne_zero (b : Eˣ))])) }
  obtain ⟨l, hl⟩ := f.map_cyclic
  refine ⟨l, fun ζ hζ => ?_⟩
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hζ
    exact zero_ne_one hζ
  let u : rootsOfUnity m E := ⟨Units.mk0 ζ hζ0, by
    rw [mem_rootsOfUnity]; ext; simp [hζ]⟩
  have h := congrArg (fun z : rootsOfUnity m E => ((z : Eˣ) : E)) (hl u)
  simpa [f, u] using h

end Mul

/-! ### The Kummer step -/

section Galois

variable {F E : Type*} [Field F] [Field E] [Algebra F E] [IsGalois F E] [IsAlgClosed E]
  {ψ : E → E} (hne : ∀ y : E, y ≠ 0 → ψ y ≠ 0)
  (hmul : ∀ y z : E, y ≠ 0 → z ≠ 0 → ψ (y * z) = ψ y * ψ z)

include hne hmul in
/-- **Step 2, the Kummer step**: if `ψ` is `Gal(E/K₀)`-equivariant and acts on `μ_m` as
`ζ ↦ ζ^λ`, then for `x ∈ K^×` (`K₀ ⊆ K`), `ψ(x) = x^λ w^m` for some `w ∈ K^×`. Take `y^m = x`;
`w = ψ(y) y^{-λ}` is fixed by `Gal(E/K)`. -/
theorem kummer_step (K₀ K : IntermediateField F E) (hK : K₀ ≤ K)
    (hequiv : ∀ σ ∈ K₀.fixingSubgroup, ∀ y : E, y ≠ 0 → ψ (σ y) = σ (ψ y))
    {x : E} (hxK : x ∈ K) (hx : x ≠ 0) {m : ℕ} (hm : 0 < m) {l : ℤ}
    (hl : ∀ ζ : E, ζ ^ m = 1 → ψ ζ = ζ ^ l) :
    ∃ w ∈ K, w ≠ 0 ∧ ψ x = x ^ l * w ^ m := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x hm
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hx (by rw [← hy, zero_pow hm.ne'])
  refine ⟨ψ y * y ^ (-l), ?_, mul_ne_zero (hne y hy0) (zpow_ne_zero _ hy0), ?_⟩
  · rw [← InfiniteGalois.fixedField_fixingSubgroup K, IntermediateField.mem_fixedField_iff]
    intro σ hσ
    have hσ0 : σ ∈ K₀.fixingSubgroup := IntermediateField.fixingSubgroup_le hK hσ
    have hσx : σ x = x := (IntermediateField.mem_fixingSubgroup_iff K σ).1 hσ x hxK
    set ζ := σ y / y with hζdef
    have hσy0 : σ y ≠ 0 := (map_ne_zero σ).2 hy0
    have hζ0 : ζ ≠ 0 := div_ne_zero hσy0 hy0
    have hσy : σ y = y * ζ := by rw [hζdef]; field_simp
    have hζm : ζ ^ m = 1 := by
      rw [hζdef, div_pow, ← map_pow, hy, hσx, div_self hx]
    rw [map_mul, map_zpow₀, ← hequiv σ hσ0 y hy0, hσy, hmul y ζ hy0 hζ0, hl ζ hζm, mul_zpow,
      zpow_neg, zpow_neg]
    field_simp
  · have h1 : (y ^ (-l)) ^ m = x ^ (-l) := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hy]
    rw [mul_pow, ← map_pow' hne hmul hy0, hy, h1, zpow_neg]
    field_simp

end Galois

/-! ### Elements that are `m`-th powers for every `m` -/

section Pow

variable {L : Type*} [Field L] [NumberField L]

/-- `c = (|c| + 1) t` forces `c = 0`. -/
lemma int_eq_zero_of_eq_mul {c t : ℤ} (h : c = ((c.natAbs + 1 : ℕ) : ℤ) * t) : c = 0 := by
  have h' : c.natAbs = (c.natAbs + 1) * t.natAbs := by
    have := congrArg Int.natAbs h
    rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
  rcases Nat.eq_zero_or_pos t.natAbs with ht | ht
  · rw [ht, mul_zero] at h'
    exact Int.natAbs_eq_zero.1 h'
  · have := Nat.le_mul_of_pos_right (c.natAbs + 1) ht
    omega

/-- The valuation of an `m`-th power for every `m` is trivial. -/
lemma valuation_eq_one_of_forall_pow (q : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0)
    (h : ∀ m : ℕ, 0 < m → ∃ w : L, z = w ^ m) : q.valuation L z = 1 := by
  have hv : q.valuation L z ≠ 0 := (Valuation.ne_zero_iff _).2 hz
  set c := WithZero.log (q.valuation L z)
  obtain ⟨w, hw⟩ := h (c.natAbs + 1) (Nat.succ_pos _)
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hz (by rw [hw, zero_pow (Nat.succ_ne_zero _)])
  have hvw : q.valuation L w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
  have e : WithZero.exp c = WithZero.exp ((c.natAbs + 1 : ℕ) • WithZero.log (q.valuation L w)) := by
    rw [WithZero.exp_log hv, WithZero.exp_nsmul, WithZero.exp_log hvw, ← map_pow, ← hw]
  have hc : c = 0 := int_eq_zero_of_eq_mul (by
    rw [WithZero.exp_inj, nsmul_eq_mul] at e
    exact e)
  rw [← WithZero.exp_log hv]
  change WithZero.exp c = 1
  rw [hc, WithZero.exp_zero]

/-- An element with trivial valuation at every prime is a unit of `O_L`. -/
lemma exists_unit_of_valuation_eq_one {z : L} (hz : z ≠ 0)
    (h : ∀ q : HeightOneSpectrum (𝓞 L), q.valuation L z = 1) :
    ∃ u : (𝓞 L)ˣ, algebraMap (𝓞 L) L u = z := by
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 L) L z
    (fun q => (h q).le)
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 L) L z⁻¹
    (fun q => by rw [map_inv₀, h q, inv_one])
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_mul, ha, hb, mul_inv_cancel₀ hz, map_one]
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩

/-- In the unit group, an element that is an `m`-th power for every `m` is `1`. -/
lemma unit_eq_one_of_forall_pow {u : (𝓞 L)ˣ} (h : ∀ m : ℕ, 0 < m → ∃ w : (𝓞 L)ˣ, u = w ^ m) :
    u = 1 := by
  -- in `u = ζ ∏ fᵢ^{eᵢ}` (Dirichlet), every exponent `eᵢ` is divisible by every `m`
  have htors : u ∈ NumberField.Units.torsion L := by
    obtain ⟨⟨ζ, e⟩, hu, huniq⟩ := NumberField.Units.exist_unique_eq_mul_prod L u
    have he : ∀ i, e i = 0 := fun i => by
      set n : ℕ := (e i).natAbs + 1
      obtain ⟨w, hw⟩ := h n (Nat.succ_pos _)
      obtain ⟨⟨ζ', e'⟩, hw', -⟩ := NumberField.Units.exist_unique_eq_mul_prod L w
      have hmem : (ζ' : (𝓞 L)ˣ) ^ n ∈ NumberField.Units.torsion L := pow_mem ζ'.2 n
      have key := huniq (⟨⟨_, hmem⟩, fun j => (n : ℤ) * e' j⟩) (by
        change u = (ζ' : (𝓞 L)ˣ) ^ n * ∏ j, NumberField.Units.fundSystem L j ^ ((n : ℤ) * e' j)
        rw [hw, hw', mul_pow, ← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [← zpow_natCast, ← zpow_mul, mul_comm])
      have hi := congrFun (congrArg Prod.snd key) i
      exact int_eq_zero_of_eq_mul (t := e' i) hi.symm
    have hprod : ∏ i, NumberField.Units.fundSystem L i ^ e i = 1 :=
      Finset.prod_eq_one fun i _ => by rw [he i, zpow_zero]
    rw [hu, hprod, mul_one]
    exact ζ.2
  -- `u = w^n` with `n` the order of the torsion group; then `w` is torsion and `w^n = 1`
  haveI : Fintype (NumberField.Units.torsion L) := Fintype.ofFinite _
  obtain ⟨w, hw⟩ := h (Nat.card (NumberField.Units.torsion L)) Nat.card_pos
  have hwt : w ∈ NumberField.Units.torsion L := by
    have h1 : IsOfFinOrder (w ^ Nat.card (NumberField.Units.torsion L)) := hw ▸ htors
    exact h1.of_pow Nat.card_pos.ne'
  have := pow_card_eq_one' (G := NumberField.Units.torsion L) (x := ⟨w, hwt⟩)
  rw [hw]
  exact congrArg Subtype.val this

/-- **Step 4**: in a number field, an element that is an `m`-th power for every `m ≥ 1` is `1`. -/
theorem eq_one_of_forall_pow {z : L} (hz : z ≠ 0) (h : ∀ m : ℕ, 0 < m → ∃ w : L, z = w ^ m) :
    z = 1 := by
  obtain ⟨u, hu⟩ := exists_unit_of_valuation_eq_one hz
    (fun q => valuation_eq_one_of_forall_pow q hz h)
  suffices hu1 : u = 1 by rw [← hu, hu1, Units.val_one, map_one]
  refine unit_eq_one_of_forall_pow fun m hm => ?_
  obtain ⟨w, hw⟩ := h m hm
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hz (by rw [hw, zero_pow hm.ne'])
  have hvw : ∀ q : HeightOneSpectrum (𝓞 L), q.valuation L w = 1 := fun q => by
    have hz1 := valuation_eq_one_of_forall_pow q hz h
    rw [hw, map_pow] at hz1
    have hv0 : q.valuation L w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
    rw [← WithZero.exp_log hv0, ← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_inj,
      nsmul_eq_mul] at hz1
    rw [← WithZero.exp_log hv0, (mul_eq_zero.1 hz1).resolve_left (by exact_mod_cast hm.ne'),
      WithZero.exp_zero]
  obtain ⟨v, hv⟩ := exists_unit_of_valuation_eq_one hw0 hvw
  refine ⟨v, Units.ext (FaithfulSMul.algebraMap_injective (𝓞 L) L ?_)⟩
  rw [Units.val_pow_eq_pow_val, map_pow, hv, hu, hw]

end Pow

/-! ### The valuation step and the main theorem -/

section Main

variable {F E : Type*} [Field F] [NumberField F] [Field E] [Algebra F E] [IsGalois F E]
  [IsAlgClosed E] {ψ : E → E} (hne : ∀ y : E, y ≠ 0 → ψ y ≠ 0)
  (hmul : ∀ y z : E, y ≠ 0 → z ≠ 0 → ψ (y * z) = ψ y * ψ z)
  (hinj : ∀ y z : E, y ≠ 0 → z ≠ 0 → ψ y = ψ z → y = z)

/-- A number field has a nonzero prime. -/
lemma nonempty_heightOneSpectrum (L : Type*) [Field L] [NumberField L] :
    Nonempty (HeightOneSpectrum (𝓞 L)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 L)
  exact ⟨⟨M, hM.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hM (RingOfIntegers.not_isField L)⟩⟩

include hne hmul hinj in
/-- **Step 3, the valuation step**: if moreover `ψ` maps `K₀^×` to `K₀` and nonzero algebraic
integers of `K₀` to algebraic integers, then `ψ` fixes every root of unity. -/
theorem roots_fixed (K₀ : IntermediateField F E) [FiniteDimensional F K₀]
    (hmem : ∀ y ∈ K₀, y ≠ 0 → ψ y ∈ K₀)
    (hequiv : ∀ σ ∈ K₀.fixingSubgroup, ∀ y : E, y ≠ 0 → ψ (σ y) = σ (ψ y))
    (hint : ∀ y ∈ K₀, y ≠ 0 → IsIntegral ℤ y → IsIntegral ℤ (ψ y))
    {m : ℕ} (hm : 0 < m) {ζ : E} (hζ : ζ ^ m = 1) : ψ ζ = ζ := by
  haveI : NumberField K₀ := NumberField.of_module_finite F K₀
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨q⟩ := nonempty_heightOneSpectrum K₀
  obtain ⟨π, hπ⟩ := q.intValuation_exists_uniformizer
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  set p : K₀ := algebraMap (𝓞 K₀) K₀ π
  have hp0 : p ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K₀) K₀)).2 hπ0
  have hvp : q.valuation K₀ p = WithZero.exp (-1 : ℤ) := by
    rw [HeightOneSpectrum.valuation_of_algebraMap, hπ]
  set x₀ : E := (p : E)
  have hx₀ : x₀ ≠ 0 := by simpa [x₀] using hp0
  -- `ψ(x₀)` is a nonzero integer `b` of `K₀`
  have hb : ψ x₀ ∈ K₀ := hmem x₀ p.2 hx₀
  set b : K₀ := ⟨ψ x₀, hb⟩
  have hb0 : b ≠ 0 := fun h => hne x₀ hx₀ (congrArg Subtype.val h)
  have hbint : IsIntegral ℤ b := by
    have h1 : IsIntegral ℤ x₀ := (π.isIntegral_coe.algebraMap : IsIntegral ℤ (p : E))
    have h2 := hint x₀ p.2 hx₀ h1
    exact (isIntegral_algHom_iff (K₀.val.restrictScalars ℤ)
      Subtype.val_injective).1 h2
  have hvb : q.valuation K₀ b ≤ 1 := by
    obtain ⟨a, ha⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K₀)).1 hbint
    rw [← ha, HeightOneSpectrum.valuation_of_algebraMap]
    exact q.intValuation_le_one a
  have hvb0 : q.valuation K₀ b ≠ 0 := (Valuation.ne_zero_iff _).2 hb0
  set k : ℤ := -WithZero.log (q.valuation K₀ b)
  have hk : 0 ≤ k := by
    have : WithZero.log (q.valuation K₀ b) ≤ 0 := by
      rw [← WithZero.exp_le_exp, WithZero.exp_log hvb0, WithZero.exp_zero]
      exact hvb
    omega
  -- for every `m`, `λ_m ≡ k mod m`
  have key : ∀ n : ℕ, 0 < n → ∃ l : ℤ, (∀ ξ : E, ξ ^ n = 1 → ψ ξ = ξ ^ l) ∧ (n : ℤ) ∣ l - k := by
    intro n hn
    obtain ⟨l, hl⟩ := exists_zpow_on_roots hne hmul n hn
    obtain ⟨w, hwK, hw0, hw⟩ := kummer_step hne hmul K₀ K₀ le_rfl hequiv p.2 hx₀ hn hl
    refine ⟨l, hl, ?_⟩
    set w' : K₀ := ⟨w, hwK⟩
    have hw'0 : w' ≠ 0 := fun h => hw0 (congrArg Subtype.val h)
    have e : b = p ^ l * w' ^ n := Subtype.ext (by
      change ψ x₀ = K₀.val (p ^ l * w' ^ n)
      rw [map_mul, map_zpow₀, map_pow, hw]
      rfl)
    have ev := congrArg (q.valuation K₀) e
    rw [map_mul, map_zpow₀, map_pow, hvp] at ev
    have hvw0 : q.valuation K₀ w' ≠ 0 := (Valuation.ne_zero_iff _).2 hw'0
    rw [← WithZero.exp_log hvb0, ← WithZero.exp_log hvw0, ← WithZero.exp_zsmul,
      ← WithZero.exp_nsmul, ← WithZero.exp_add, WithZero.exp_inj] at ev
    refine ⟨WithZero.log (q.valuation K₀ w'), ?_⟩
    rw [smul_eq_mul, nsmul_eq_mul] at ev
    change l - -WithZero.log (q.valuation K₀ b) = _
    rw [ev]
    ring
  -- `k = 1`
  have hk1 : k = 1 := by
    by_contra hk1
    set n : ℕ := if k = 0 then 2 else k.toNat
    have hn : 1 < n := by
      simp only [n]
      split_ifs with h0
      · norm_num
      · omega
    have hkn : (n : ℤ) ∣ k := by
      simp only [n]
      split_ifs with h0
      · rw [h0]; exact dvd_zero _
      · rw [Int.toNat_of_nonneg hk]
    haveI : NeZero (n : E) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot E n
    obtain ⟨l, hl, hdvd⟩ := key n (by omega)
    have hln : (n : ℤ) ∣ l := by
      have := dvd_add hdvd hkn
      rwa [sub_add_cancel] at this
    have hξ1 : ξ ^ l = 1 := (hξ.zpow_eq_one_iff_dvd l).2 hln
    have hξ0 : ξ ≠ 0 := hξ.ne_zero (by omega)
    have := hl ξ hξ.pow_eq_one
    rw [hξ1, ← map_one' hne hmul] at this
    exact hξ.ne_one hn (hinj ξ 1 hξ0 one_ne_zero this)
  -- so `λ_m ≡ 1 mod m`
  obtain ⟨l, hl, hdvd⟩ := key m hm
  rw [hk1] at hdvd
  obtain ⟨t, ht⟩ := hdvd
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hζ
    exact zero_ne_one hζ
  rw [hl ζ hζ, show l = 1 + m * t by omega, zpow_add₀ hζ0, zpow_mul, zpow_natCast, hζ, one_zpow,
    mul_one, zpow_one]

include hne hmul hinj in
/-- **Kummer rigidity**: a multiplicative, injective, `Gal(E/K₀)`-equivariant map `ψ` on `E^×`
that preserves the finite extensions of `K₀` and maps nonzero integers of `K₀` to integers is
the identity on `E^×`. See the module docstring for the proof. -/
theorem eq_self (K₀ : IntermediateField F E) [FiniteDimensional F K₀]
    (hmem : ∀ K : IntermediateField F E, FiniteDimensional F K → K₀ ≤ K →
      ∀ y ∈ K, y ≠ 0 → ψ y ∈ K)
    (hequiv : ∀ σ ∈ K₀.fixingSubgroup, ∀ y : E, y ≠ 0 → ψ (σ y) = σ (ψ y))
    (hint : ∀ y ∈ K₀, y ≠ 0 → IsIntegral ℤ y → IsIntegral ℤ (ψ y)) {y : E} (hy : y ≠ 0) :
    ψ y = y := by
  set K : IntermediateField F E := K₀ ⊔ IntermediateField.adjoin F {y}
  haveI : FiniteDimensional F (IntermediateField.adjoin F {y}) :=
    IntermediateField.adjoin.finiteDimensional (IsGalois.integral F y)
  haveI : FiniteDimensional F K := IntermediateField.finiteDimensional_sup _ _
  haveI : NumberField K := NumberField.of_module_finite F K
  have hK : K₀ ≤ K := le_sup_left
  have hyK : y ∈ K := le_sup_right (a := K₀)
    (IntermediateField.subset_adjoin F {y} (Set.mem_singleton y))
  have hψK : ψ y ∈ K := hmem K inferInstance hK y hyK hy
  have hroots : ∀ m : ℕ, 0 < m → ∀ ζ : E, ζ ^ m = 1 → ψ ζ = ζ ^ (1 : ℤ) := fun m hm ζ hζ => by
    rw [zpow_one]
    exact roots_fixed hne hmul hinj K₀ (fun z hz hz0 => hmem K₀ inferInstance le_rfl z hz hz0)
      hequiv hint hm hζ
  set z : K := ⟨ψ y / y, K.div_mem hψK hyK⟩
  have hz0 : z ≠ 0 := fun h => div_ne_zero (hne y hy) hy (congrArg Subtype.val h)
  have hz1 : z = 1 := eq_one_of_forall_pow hz0 fun m hm => by
    obtain ⟨w, hwK, hw0, hw⟩ := kummer_step hne hmul K₀ K hK hequiv hyK hy hm (hroots m hm)
    refine ⟨⟨w, hwK⟩, Subtype.ext ?_⟩
    change ψ y / y = _
    rw [hw, zpow_one]
    simp only [IntermediateField.coe_pow]
    field_simp
  have := congrArg Subtype.val hz1
  change ψ y / y = 1 at this
  exact (div_eq_one_iff_eq hy).1 this

end Main

end NFKummer

end Frobenioid

end Iut
