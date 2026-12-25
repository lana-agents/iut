/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Frobenioid.Tempered.GaloisFieldPrimes

/-!
# Kummer roots in the function field of all finite étale coverings (WP-H2d)

The input `roots` of the Kummer argument (`FieldKummer.lean`) for `GaloisFP.fieldPrimes D ρ`:
every log-meromorphic unit `u ∈ M = Ω^{⟨⟨S⟩⟩}` fixed by an open subgroup `H ≤ G` has an `N`-th root
`y ∈ M`, log-meromorphic and fixed by an open normal subgroup `H' ≤ H` (**`roots_fieldPrimes`**).

Proof (classical Kummer theory of curves): let `γ ∈ Ω` with `γ^N = u` (`Ω` algebraically closed).
For an inertia element `s ∈ S` at a place `W` centred on `Spec R` and `h ∈ H`, the element
`δ = h⁻¹(γ)` is a `W`-unit (an `N`-th root of the `W`-unit `h⁻¹(u)`), and `s(δ)/δ` is an `N`-th
root of unity because `s` fixes `h⁻¹(u) ∈ M`; in residue characteristic `0` the inertia then fixes
`δ` (`KummerTheory.Curve.eq_of_mem_inertia`). So the generators `h s h⁻¹` of `⟨⟨S⟩⟩` fix `γ`, and
`γ ∈ M` (the stabiliser of `γ` is closed). The stabiliser of `γ` in `G` is open because `ρ` is
continuous and `H ⧸ ⟨⟨S⟩⟩` carries the quotient topology. This is the argument of
`KummerTheory.Curve.eq_of_mem_ambientKernel` (continuous-kummer-theory) for units of `M` instead of
units of the coordinate ring of `U`.

Hypotheses: `Ω` algebraically closed, `k` of characteristic `0`, `ρ` continuous, and `ons` for `G`.
-/

noncomputable section

namespace Iut.Frobenioid.GaloisFP

open Pi1.Orbifold AffOrbicurve KummerTheory.Curve

universe u

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} (D : GaloisData k t)
  [IsGalois (K₀ k t) Ω]

/-- **`M` is closed under `N`-th roots of log-meromorphic units.** -/
theorem root_mem_Mf [CharZero k] {u : (Mf D)ˣ} (hu : u ∈ U D) {γ : Ω} {N : ℕ} (hN : 0 < N)
    (hγ : γ ^ N = ((u : Mf D) : Ω)) : γ ∈ Mf D := by
  rw [mem_Mf_iff]
  intro n hn
  let St := MulAction.stabilizer (Ω ≃ₐ[K₀ k t] Ω) γ
  have hcl : IsClosed (St : Set (Ω ≃ₐ[K₀ k t] Ω)) :=
    Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral γ)
  have hle : GaloisPi1.ambientKernel D.H D.S ≤ St := by
    refine Subgroup.topologicalClosure_minimal _ ?_ hcl
    rw [Subgroup.closure_le]
    rintro _ ⟨h, hh, s, hs, rfl⟩
    obtain ⟨_, W, hk, htW, hinert⟩ := id hs
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
    simp only [AlgEquiv.mul_apply]
    -- `δ = h⁻¹ γ` is an `N`-th root of the `W`-unit `h⁻¹ u ∈ M`
    have hu0 : ((u : Mf D) : Ω) ≠ 0 := fun h0 => u.ne_zero (Subtype.ext h0)
    have huinv : (((u⁻¹ : (Mf D)ˣ) : Mf D) : Ω) = ((u : Mf D) : Ω)⁻¹ := by
      rw [Units.val_inv_eq_inv_val, IntermediateField.coe_inv]
    have hu' : h⁻¹ ((u : Mf D) : Ω) ∈ Mf D := apply_mem_Mf (D.H.inv_mem hh) (u : Mf D).2
    have hδN : (h⁻¹ γ) ^ N = h⁻¹ ((u : Mf D) : Ω) := by rw [← map_pow, hγ]
    have hWc : IsCentered k t (W.comap ((h⁻¹ : Ω ≃ₐ[K₀ k t] Ω) : Ω →+* Ω)) :=
      isCentered_comap _ ⟨hk, htW⟩
    obtain ⟨hu1, hu2⟩ := hu _ hWc
    rw [ValuationSubring.mem_comap] at hu1 hu2
    have hu1' : h⁻¹ ((u : Mf D) : Ω) ∈ W := hu1
    have hu2' : (h⁻¹ ((u : Mf D) : Ω))⁻¹ ∈ W := by
      rw [← map_inv₀, ← huinv]; exact hu2
    have hv0 : h⁻¹ ((u : Mf D) : Ω) ≠ 0 := (map_ne_zero _).2 hu0
    have hδW : h⁻¹ γ ∈ W := mem_of_pow_mem hN (hδN ▸ hu1')
    have hδW' : (h⁻¹ γ)⁻¹ ∈ W := mem_of_pow_mem hN (by rw [inv_pow, hδN]; exact hu2')
    have hδ0 : h⁻¹ γ ≠ 0 := fun h0 => hv0 (by rw [← hδN, h0, zero_pow hN.ne'])
    have hval := valuation_eq_one_of_mem hδW hδW' hδ0
    -- `s` fixes `h⁻¹ u ∈ M`
    have hsK : s ∈ GaloisPi1.ambientKernel D.H D.S :=
      Subgroup.le_topologicalClosure _
        (Subgroup.subset_closure ⟨1, D.H.one_mem, s, hs, by simp⟩)
    have hsu : s (h⁻¹ ((u : Mf D) : Ω)) = h⁻¹ ((u : Mf D) : Ω) := (mem_Mf_iff.1 hu') s hsK
    have hpow : (s (h⁻¹ γ) / h⁻¹ γ) ^ N = 1 := by
      rw [div_pow, ← map_pow, hδN, hsu, div_self hv0]
    have hfix : s (h⁻¹ γ) = h⁻¹ γ :=
      eq_of_mem_inertia (k := k) hk hinert hδW hval hN hpow (by field_simp)
    rw [hfix]
    simp
  exact hle hn

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (ρ : G →* KummerTheory.Curve.Pi D)

omit [IsTopologicalGroup G] in
/-- The stabiliser in `G` of an element of `M` is open, for `ρ` continuous. -/
theorem isOpen_stab (hρ : Continuous ρ) (y : Mf D) :
    IsOpen {g : G | sigma D ρ g y = y} := by
  let T : Set D.H := {h | (h : Ω ≃ₐ[K₀ k t] Ω) (y : Ω) = y}
  have hT : IsOpen T :=
    (stabilizer_isOpen_of_isIntegral (K := K₀ k t) (y : Ω)).preimage continuous_subtype_val
  let Q : Set (KummerTheory.Curve.Pi D) := {q | piAct D q y = y}
  have hQ : Q = (QuotientGroup.mk : D.H → KummerTheory.Curve.Pi D) '' T := by
    ext q
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
    constructor
    · intro hq
      refine ⟨h, ?_, rfl⟩
      have := congrArg (fun x : Mf D => (x : Ω)) hq
      exact this
    · rintro ⟨h', hh', he⟩
      rw [← he]
      exact Subtype.ext hh'
  have hQo : IsOpen Q := hQ ▸ QuotientGroup.isOpenMap_coe T hT
  exact hQo.preimage hρ

omit [IsTopologicalGroup G] in
/-- **The input `roots` for `fieldPrimes D ρ`** (see the module docstring). -/
theorem roots_fieldPrimes [CharZero k] [IsAlgClosed Ω] (hρ : Continuous ρ)
    (hons : FieldPrimes.Ons G) : letI := act D ρ; (fieldPrimes D ρ).Roots := by
  letI := act D ρ
  intro H hH u hu N hN
  obtain ⟨γ, hγ⟩ := IsAlgClosed.exists_pow_nat_eq ((u : Mf D) : Ω) hN
  have hγM := root_mem_Mf D hu.1 hN hγ
  let y0 : Mf D := ⟨γ, hγM⟩
  have hy0N : y0 ^ N = u := Subtype.ext (by
    rw [IntermediateField.coe_pow]
    exact hγ)
  have hy00 : y0 ≠ 0 := fun h => u.ne_zero (by rw [← hy0N, h, zero_pow hN.ne'])
  let y : (Mf D)ˣ := Units.mk0 y0 hy00
  let Sb : Subgroup G :=
    { carrier := {g | sigma D ρ g y0 = y0}
      mul_mem' := fun {a b} ha hb => by
        change sigma D ρ (a * b) y0 = y0
        rw [sigma_mul]
        rw [show sigma D ρ b y0 = y0 from hb]
        exact ha
      one_mem' := sigma_one D ρ y0
      inv_mem' := fun {a} ha => by
        change sigma D ρ a⁻¹ y0 = y0
        have ha' : sigma D ρ a y0 = y0 := ha
        conv_lhs => rw [← ha']
        rw [← sigma_mul, inv_mul_cancel, sigma_one] }
  obtain ⟨H', hH'o, hH'n, hH'le⟩ := hons (H ⊓ Sb) (hH.inter (isOpen_stab D ρ hρ y0))
  refine ⟨H', hH'o, hH'n, fun x hx => (hH'le hx).1, y, ⟨?_, fun g hg => (hH'le hg).2⟩,
    Units.ext hy0N⟩
  intro W hW
  obtain ⟨h1, h2⟩ := hu.1 W hW
  have huinv : (((u⁻¹ : (Mf D)ˣ) : Mf D) : Ω) = ((u : Mf D) : Ω)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, IntermediateField.coe_inv]
  refine ⟨mem_of_pow_mem hN (hγ ▸ h1), ?_⟩
  have e : (((y⁻¹ : (Mf D)ˣ) : Mf D) : Ω) = γ⁻¹ := by
    rw [Units.val_inv_eq_inv_val, IntermediateField.coe_inv]; rfl
  rw [e]
  refine mem_of_pow_mem hN ?_
  rw [inv_pow, hγ, ← huinv]
  exact h2

end Iut.Frobenioid.GaloisFP
