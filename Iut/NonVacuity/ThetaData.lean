/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Tripod.Main

/-!
# Initial Θ-data exist (WP-NV)

`Iut.NonVacuity.nonempty_initialThetaData : Nonempty InitialThetaData.{0}`: the structure
`Iut.InitialThetaData` of IUT I, Definition 3.1, as formalised, has an instance
(`Iut.NonVacuity.exists_initialThetaData`: one with `ℓ ≥ 7` and `j(E) = 21952/9`). Statements
quantifying over `D : InitialThetaData.{0}` (such as `thm311` of `Iut/Multiradial/Thm311.lean`)
are therefore not vacuous *because of `InitialThetaData`*; their own hypotheses (the Phase I
hypothesis bundle) are a separate question (`Plans/NonVacuity.md`, §3).

Scope: this is non-vacuity of `InitialThetaData` as formalised. Definition 3.1 (a)–(c) are literal;
(d)–(f) are in the record model, with a genuine `K`-core and record-model type and theta-root
conditions (the theta-root debt, MR13/MR14). It is not a statement about a stack/tempered
formalisation of Definition 3.1.

## The instance

IUT IV, proof of Corollary 2.2, (P7) constructs initial Θ-data from an elliptic curve and a prime
`ℓ` satisfying (P1)–(P6); the library formalises this as `EllipticCurveData.thetaData`
(`Iut/Concrete/Existence.lean`), for the Legendre curves of the tripod with the closed term
`Iut.Tripod.tripodProviders` (stable reduction, rational `6`-torsion, `√−1`, `F/F_mod` Galois of
degree prime to `ℓ`, torsion bases; `Iut/Tripod/`; the Tate parameters come from
`P.tate`). This file chooses:

* the point `λ = 3`, i.e. `E₃ : y² = x(x − 1)(x − 3)` with `j(E₃) = 21952/9`, which has
  multiplicative reduction at the places over `3` (`mem_badAll_of_residueChar_eq_three`);
* a prime `ℓ ≥ 7` exceeding `∑_w ord_w(q_w)` over the multiplicative places (so (P2):
  `ℓ ∤ ord_w(q_w)`) and large enough that `(ℓ − 2)/24 · (log q_∀ − log q₂) > 2 log ℓ + T_K`, so
  that `E₃` has no `ℓ`-cyclic subgroup by [GenEll], Lemma 3.5 (`Iut.Tripod.cyclicBoundOdd`; it
  needs `log q_∀ − log q₂ > 0`, `heightOdd_pos`, and a compactly bounded set containing `λ`,
  `exists_compactlyBounded`).

The `SL₂(𝔽_ℓ)`-image (P6) is then [GenEll], Lemma 3.1 (iii) (`Iut.Tripod.sl2Image`), and the
anabelian data of Definition 3.1 (d)–(f) come from `AdmissiblePrimeData.orbicurveData`,
`localThetaData` (`Iut/Anabelian/Existence.lean`) with `j(E₃) ∉ excJ` (`j_C₃_notMem_excJ`).

No hypothesis is used: `#print axioms Iut.NonVacuity.nonempty_initialThetaData` gives `propext`,
`Classical.choice`, `Quot.sound`.
-/

namespace Iut.NonVacuity

open NumberField Iut.Tripod Iut.EllipticCurveData

/-- A rational prime `p` is not a unit of `𝓞 F`: its norm is `p ^ [F : ℚ]`. -/
theorem not_isUnit_natCast {F : Type*} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime) :
    ¬ IsUnit (p : 𝓞 F) := by
  rw [NumberField.isUnit_iff_norm, RingOfIntegers.coe_norm]
  have : (((p : 𝓞 F) : F)) = algebraMap ℚ F p := by simp
  rw [this, Algebra.norm_algebraMap]
  have h1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have h3 : 0 < Module.finrank ℚ F := Module.finrank_pos
  rw [abs_of_pos (by positivity)]
  apply ne_of_gt
  calc (1 : ℚ) < p := h1
    _ = p ^ 1 := (pow_one _).symm
    _ ≤ p ^ Module.finrank ℚ F := pow_le_pow_right₀ h1.le h3

/-- **Every number field has a finite place of residue characteristic `p`**, for every prime `p`:
a maximal ideal of `𝓞 F` containing `p`. -/
theorem exists_finitePlace_residueChar_eq (F : Type*) [Field F] [NumberField F] {p : ℕ}
    (hp : p.Prime) : ∃ w : FinitePlace F, residueChar w = p := by
  obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal (Ideal.span {(p : 𝓞 F)})
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact not_isUnit_natCast hp)
  have hpM' : (p : 𝓞 F) ∈ M := hpM (Ideal.mem_span_singleton_self _)
  have hne : M ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mem_bot] at hpM'
    exact hp.ne_zero (by exact_mod_cast hpM')
  refine ⟨FinitePlace.mk ⟨M, hM.isPrime, hne⟩, ?_⟩
  rw [← natCast_mem_maximalIdeal_iff _ hp, FinitePlace.maximalIdeal_mk]
  exact hpM'


/-- **The point `λ = 3`** of the tripod `ℙ¹ ∖ {0, 1, ∞}`. -/
noncomputable def pt3 : Pt := ⟨3, by norm_num, by norm_num⟩

/-- **The Legendre curve `E₃ : y² = x(x − 1)(x − 3)`** over its field of definition `F₃`
(`Iut.Tripod.curveOf`: "`F_λ = ℚ(λ, √−1, √λ, √(1 − λ), E_λ[3], E_λ[5])`" at `λ = 3`), from the
closed term `Iut.Tripod.tripodProviders`. -/
noncomputable abbrev C₃ : EllipticCurveData := tripodProviders.curve pt3

/-- The Legendre parameter of `E₃`, as an element of `F₃`, is `3`. -/
theorem genC'_pt3 : genC' tripodProviders pt3 = (3 : C₃.F) := by
  apply Subtype.ext
  rfl


/-- **`E₃` has multiplicative reduction at every place of `F₃` over `3`**: `E₃` has stable reduction
everywhere, and at an odd place of good reduction `λ` is a unit
(`Iut.Tripod.Cyclic.apply_genC_eq_one`), while `|3|_w < 1` at a place over `3`. -/
theorem mem_badAll_of_residueChar_eq_three {w : FinitePlace C₃.F}
    (hw : residueChar w = 3) : w ∈ C₃.badAll := by
  by_contra h
  have h1 := (Cyclic.apply_genC_eq_one tripodProviders pt3 h (by rw [hw]; norm_num)).1
  rw [genC'_pt3] at h1
  have hmem : ((3 : ℕ) : 𝓞 C₃.F) ∈ w.maximalIdeal.asIdeal :=
    (natCast_mem_maximalIdeal_iff w Nat.prime_three).mpr hw
  have hlt := (FinitePlace.norm_lt_one_iff_mem C₃.F w.maximalIdeal _).mpr hmem
  rw [FinitePlace.norm_embedding_eq] at hlt
  rw [map_natCast, Nat.cast_ofNat, h1] at hlt
  exact lt_irrefl _ hlt

/-- A finite place of residue characteristic `p` has `|p|_w < 1`. -/
theorem apply_natCast_lt_one {F : Type*} [Field F] [NumberField F] {p : ℕ} (hp : p.Prime)
    {w : FinitePlace F} (hw : residueChar w = p) : w (p : F) < 1 := by
  have hmem : (p : 𝓞 F) ∈ w.maximalIdeal.asIdeal := (natCast_mem_maximalIdeal_iff w hp).mpr hw
  have hlt := (FinitePlace.norm_lt_one_iff_mem F w.maximalIdeal _).mpr hmem
  rwa [FinitePlace.norm_embedding_eq, map_natCast] at hlt

/-- **Every point lies in some compactly bounded subset** (with support `{2}`): the places of
`ℚ(λ)` over `2` and the archimedean places are finite in number, and `λ, λ − 1 ≠ 0`. -/
theorem exists_compactlyBounded (x : Pt) : ∃ K : CompactlyBounded, x ∈ K.set := by
  classical
  set k := fieldOf x.1
  let g : FinitePlace k → ℝ := fun v => max |Real.log (v (gen x.1))| |Real.log (v (gen x.1 - 1))|
  let g' : InfinitePlace k → ℝ := fun v =>
    max |Real.log (v (gen x.1))| |Real.log (v (gen x.1 - 1))|
  have hS : {v : FinitePlace k | residueChar v ∈ ({2} : Finset ℕ)}.Finite := by
    refine (FinitePlace.hasFiniteMulSupport (K := k) (x := ((2 : ℕ) : k))
      (by norm_num)).subset fun v hv => ?_
    have hv2 : residueChar v = 2 := by simpa using hv
    exact (apply_natCast_lt_one Nat.prime_two hv2).ne
  obtain ⟨c₁, hc₁⟩ := (hS.image g).bddAbove
  obtain ⟨c₂, hc₂⟩ := (Set.finite_range g').bddAbove
  refine ⟨⟨{2}, by simp [Nat.prime_two], by simp, max c₁ c₂⟩, fun v hv => ?_, fun w => ?_⟩
  · have := hc₁ ⟨v, hv, rfl⟩
    exact ⟨((le_max_left _ _).trans this).trans (le_max_left _ _),
      ((le_max_right _ _).trans this).trans (le_max_left _ _)⟩
  · have := hc₂ ⟨w, rfl⟩
    exact ⟨((le_max_left _ _).trans this).trans (le_max_right _ _),
      ((le_max_right _ _).trans this).trans (le_max_right _ _)⟩

/-- For `δ > 0`, eventually `2 log n + T < (n − 2)/24 · δ` (from `log x ≤ x − 1` at `x = nδ/96`). -/
theorem eventually_lt (δ T : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → 2 * Real.log n + T < ((n : ℝ) - 2) / 24 * δ := by
  set k : ℝ := 96 / δ with hk
  have hk0 : 0 < k := by positivity
  refine ⟨⌈48 * (2 * Real.log k - 2 + T + δ / 12) / δ⌉₊ + 1, fun n hn => ?_⟩
  have hB : 48 * (2 * Real.log k - 2 + T + δ / 12) / δ < n := by
    have := Nat.le_ceil (48 * (2 * Real.log k - 2 + T + δ / 12) / δ)
    have : ((⌈48 * (2 * Real.log k - 2 + T + δ / 12) / δ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    linarith
  have hn0 : (0 : ℝ) < n := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.le_add_left 1 _).trans hn
    linarith
  have hlog : Real.log n ≤ n / k - 1 + Real.log k := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ) / k by positivity)
    rw [Real.log_div hn0.ne' hk0.ne'] at h1
    linarith
  have hnk : (n : ℝ) / k = n * δ / 96 := by rw [hk]; field_simp
  rw [div_lt_iff₀ hδ] at hB
  rw [hnk] at hlog
  nlinarith

/-- `j(E₃) = 256 · 7³ / (3² · 2²) = 21952/9`. -/
theorem j_C₃ : C₃.E.j = ((21952 / 9 : ℚ) : C₃.F) := by
  rw [curve_j_eq_legendreJ, genC'_pt3, legendreJ]
  push_cast
  norm_num

/-- `j(E₃)` is not one of the four exceptional `j`-invariants of [CanLift], Proposition 2.7
(`AffOrbicurve.excJ = {0, 1728, 2¹⁴·31³/5³, 2²·73³/3⁴}`). -/
theorem j_C₃_notMem_excJ : ∀ c ∈ AffOrbicurve.excJ, C₃.E.j ≠ (c : C₃.F) := by
  intro c hc h
  rw [j_C₃] at h
  have h' := Rat.cast_injective h
  subst h'
  simp [AffOrbicurve.excJ] at hc
  norm_num at hc

/-- `F₃` has a place over `3` (where `E₃` is multiplicative,
`mem_badAll_of_residueChar_eq_three`). -/
theorem exists_place_three : ∃ w : FinitePlace C₃.F, residueChar w = 3 :=
  exists_finitePlace_residueChar_eq _ Nat.prime_three

/-- **The odd part of `log q_∀(E₃)` is positive**: `log q_∀ − log q₂ > 0`, from the multiplicative
place over `3`. -/
theorem heightOdd_pos :
    0 < tripodProviders.h pt3 - (tripodProviders.localData pt3).heightEq 2 := by
  classical
  set L := tripodProviders.localData pt3
  have hsplit := L.height_eq_heightOn_add (fun v => L.p v = 2)
  rw [← L.heightEq_eq_heightOn] at hsplit
  have hh : tripodProviders.h pt3 - L.heightEq 2 = L.heightOn (fun v => ¬ L.p v = 2) := by
    change L.height - _ = _
    rw [hsplit]; ring
  rw [hh]
  obtain ⟨w, hw⟩ := exists_place_three
  have hwb : w ∈ L.bad := (tripodProviders.arith pt3).badAll_finite.mem_toFinset.mpr
    (mem_badAll_of_residueChar_eq_three hw)
  have hp : L.p w = 3 := hw
  have hterm : 0 < (L.hv w : ℝ) * L.f w * Real.log (L.p w) := by
    have h1 : (1 : ℝ) ≤ L.hv w := by exact_mod_cast L.one_le_hv w hwb
    have h2 : (1 : ℝ) ≤ L.f w := by exact_mod_cast L.one_le_f w hwb
    have h3 : 0 < Real.log (L.p w) := by rw [hp]; exact Real.log_pos (by norm_num)
    positivity
  unfold LocalHeightData.heightOn
  apply div_pos _ (by exact_mod_cast L.one_le_deg)
  refine lt_of_lt_of_le hterm (Finset.single_le_sum (fun v _ => L.term_nonneg v) ?_)
  exact (@Finset.mem_filter _ (fun v => ¬ L.p v = 2) (fun _ => Classical.propDecidable _) _ _).mpr
    ⟨hwb, by rw [hp]; norm_num⟩

/-- **Initial Θ-data exist** (IUT I, Definition 3.1): `EllipticCurveData.thetaData` for the
Legendre curve `E₃ : y² = x(x − 1)(x − 3)` over `F₃` and a prime `ℓ ≥ 7` larger than every
`ord_w(q_w)` (P2) and large enough that the cyclic-subgroup bound `Iut.Tripod.cyclicBoundOdd`
rules out an `ℓ`-cyclic subgroup (P4). (P5) is the multiplicative place over `3`; (P6), the
`SL₂(𝔽_ℓ)`-image, follows from (P2), (P4), (P5) by `Iut.Tripod.sl2Image`; `j(E₃) ∉ excJ` is
`j_C₃_notMem_excJ`. The instance has `ℓ ≥ 7` and `j(E) = 21952/9`. -/
theorem exists_initialThetaData :
    ∃ D : InitialThetaData.{0}, 7 ≤ D.ℓ ∧ D.E.j = ((21952 / 9 : ℚ) : D.F) := by
  classical
  set P := tripodProviders
  set L := P.localData pt3
  obtain ⟨K, hK⟩ := exists_compactlyBounded pt3
  obtain ⟨M, hM⟩ := eventually_lt _ (cyclicConst K) heightOdd_pos
  obtain ⟨ℓ, hℓle, hℓ⟩ := Nat.exists_infinite_primes (max (max 7 (∑ w ∈ L.bad, L.hv w + 1)) M)
  have h7 : 7 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓle
  have hN : ∑ w ∈ L.bad, L.hv w + 1 ≤ ℓ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓle
  have hMℓ : M ≤ ℓ := le_trans (le_max_right _ _) hℓle
  have hP2 : ∀ w ∈ L.bad, ¬ ℓ ∣ L.hv w := by
    intro w hw hdvd
    have h1 : 1 ≤ L.hv w := L.one_le_hv w hw
    have h2 : L.hv w ≤ ∑ w ∈ L.bad, L.hv w := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hw
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  obtain ⟨w₃, hw₃⟩ := exists_place_three
  have hw₃b : w₃ ∈ C₃.badAll := mem_badAll_of_residueChar_eq_three hw₃
  have hP5 : ∃ w ∈ L.bad, L.p w ≠ 2 ∧ L.p w ≠ ℓ :=
    ⟨w₃, (P.arith pt3).badAll_finite.mem_toFinset.mpr hw₃b, by
      change residueChar w₃ ≠ 2 ∧ residueChar w₃ ≠ ℓ
      rw [hw₃]; omega⟩
  have hP4 : ¬ (P.curve pt3).HasCyclicSubgroup ℓ := by
    intro hcyc
    have hb := cyclicBoundOdd P K (deg pt3.1) pt3 ⟨hK, mem_ptLE.mpr le_rfl⟩ ℓ hℓ h7 hP2 hcyc
    have := hM ℓ hMℓ
    change ((ℓ : ℝ) - 2) / 24 * (P.h pt3 - L.heightEq 2) ≤ 2 * Real.log ℓ + cyclicConst K at hb
    linarith
  have hsl := sl2Image P pt3 ℓ hℓ (by omega) hP2 hP4 hP5
  have hP2' : ∀ w (hw : w ∈ (P.curve pt3).badAll), ¬ ℓ ∣ (P.tate pt3).qOrder w hw := by
    intro w hw
    have := hP2 w ((P.arith pt3).badAll_finite.mem_toFinset.mpr hw)
    change ¬ ℓ ∣ (if h : w ∈ (P.curve pt3).badAll then (P.tate pt3).qOrder w h else 0) at this
    rwa [dif_pos hw] at this
  have hP5' : ∃ w ∈ (P.curve pt3).badAll, residueChar w ≠ 2 ∧ residueChar w ≠ ℓ :=
    ⟨w₃, hw₃b, by rw [hw₃]; omega⟩
  exact ⟨(P.curve pt3).thetaData (P.arith pt3) (P.tate pt3) hℓ h7 (P.modRep pt3 ℓ hℓ) hsl hP2'
    hP5' j_C₃_notMem_excJ, h7, j_C₃⟩

/-- **`InitialThetaData.{0}` is nonempty** (IUT I, Definition 3.1, as formalised). -/
theorem nonempty_initialThetaData : Nonempty InitialThetaData.{0} :=
  let ⟨D, _⟩ := exists_initialThetaData
  ⟨D⟩

end Iut.NonVacuity
