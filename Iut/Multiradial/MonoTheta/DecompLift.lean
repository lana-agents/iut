/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import ContinuousKummerTheory.Kummer.DecompositionSurjective
import ContinuousKummerTheory.Curve.RationalSection

/-!
# Decomposition elements over a finite extension of a rational point (WP-PSI4, generic)

Let `A ⊆ Ω` be a place (valuation subring) of an algebraically closed field `Ω`, `k ⊆ A` a field
of constants with `κ(A)` algebraic over `k`, and `F₁ ⊆ Ω` a subfield whose residues at `A` all lie
in `k` (a `k`-rational point of the curve with function field `F₁`; `hrat`). For a finite
extension `F₂ / F₁` inside `Ω`:

* **`finite_span_residues`** (the residue-degree bound `f ≤ [F₂ : F₁]`, elementary): the residues
  at `A` of the elements of `F₂` integral at `A` span a finite-dimensional `k`-subspace of
  `κ(A)`; precisely, every `k`-linearly independent finite family of such residues has at most
  `[F₂ : F₁]` members. Proof: lift the residues to `F₂`, take an `F₁`-linear relation, divide by
  the coefficient of largest absolute value at `A` and reduce (the coefficients reduce into `k`
  by `hrat`).
* **`exists_decomp_lift`**: there is a finite set `T ⊆ k̄` (the constants of `Ω`) such that every
  `g ∈ G_k = Gal(k̄/k)` fixing `T` pointwise is the restriction to `k̄` of a `k`-automorphism
  `σ` of `Ω` which fixes `F₂` pointwise and maps `A` onto itself. (`continuous-kummer-theory`'s
  `exists_decompositionMap_eq_of_fixes` for the field `F₂`, whose hypothesis — the automorphism
  of `κ(A)` fixes the residues of `F₂` — holds on the pointwise stabiliser of a finite `k`-basis of
  their span, by the first item, transported to `k̄` by `κ(A) ≅ k̄`, `kbarEquiv`.)

So the elements of `G_k` that lift to decomposition elements over `F₂` contain the open subgroup
`Fix(T)`. Everything is **proved**; no hypothesis beyond the displayed ones. These are the
inputs for the existence of moved evaluation elements in `ThetaEvalAdapted.lean`.
-/

universe u

open IsLocalRing KummerTheory KummerTheory.Curve

open scoped Pointwise

noncomputable section

namespace Iut.Multiradial.MonoTheta.DecompLift

section Residue

variable {k F₁ Ω : Type*} [Field k] [Field F₁] [Field Ω] [Algebra k F₁] [Algebra F₁ Ω]
  [Algebra k Ω] [IsScalarTower k F₁ Ω] (A : ValuationSubring Ω) [Algebra k (ResidueField A)]
  (hrat : ∀ (a : F₁) (ha : algebraMap F₁ Ω a ∈ A),
    ∃ c : k, residue A ⟨_, ha⟩ = algebraMap k (ResidueField A) c)
  (F₂ : IntermediateField F₁ Ω)

/-- The residues at `A` of the elements of `F₂` that are integral at `A`. -/
def resSet : Set (ResidueField A) :=
  {r | ∃ (a : Ω) (ha : a ∈ A), a ∈ F₂ ∧ residue A ⟨a, ha⟩ = r}

omit [Algebra k F₁] [Algebra k Ω] [IsScalarTower k F₁ Ω] in
include hrat in
/-- **The residue-degree bound** (elementary form): a `k`-linearly independent finite family of
residues of elements of `F₂` has at most `[F₂ : F₁]` members. -/
theorem card_le_finrank [FiniteDimensional F₁ F₂] (s : Finset (ResidueField A))
    (hs : (s : Set (ResidueField A)) ⊆ resSet A F₂)
    (hli : LinearIndependent k ((↑) : s → ResidueField A)) :
    s.card ≤ Module.finrank F₁ F₂ := by
  by_contra hlt
  rw [not_le] at hlt
  choose a ha haF har using fun r : s => hs r.2
  set f : s → F₂ := fun r => ⟨a r, haF r⟩
  have hnli : ¬ LinearIndependent F₁ f := fun h => by
    have := h.fintype_card_le_finrank
    rw [Fintype.card_coe] at this
    omega
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnli
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun r => A.valuation (algebraMap F₁ Ω (g r))) ⟨i, Finset.mem_univ _⟩
  have hg₀ : g i₀ ≠ 0 := by
    intro h0
    have h1 := hi₀ i (Finset.mem_univ _)
    rw [h0, map_zero, map_zero] at h1
    exact hi ((map_eq_zero_iff _ (algebraMap F₁ Ω).injective).mp
      ((Valuation.zero_iff _).mp (le_antisymm h1 zero_le)))
  set d : s → F₁ := fun r => g r / g i₀
  have hdA : ∀ r, algebraMap F₁ Ω (d r) ∈ A := fun r => by
    rw [← A.valuation_le_one_iff, map_div₀, map_div₀]
    have h0 : A.valuation (algebraMap F₁ Ω (g i₀)) ≠ 0 := by
      rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap F₁ Ω).injective]
      exact hg₀
    exact div_le_one_of_le₀ (hi₀ r (Finset.mem_univ _)) zero_le
  choose c hc using fun r => hrat (d r) (hdA r)
  have hd₀ : d i₀ = 1 := div_self hg₀
  have hc₀ : c i₀ = 1 := by
    apply (algebraMap k (ResidueField A)).injective
    rw [← hc, map_one]
    have : (⟨algebraMap F₁ Ω (d i₀), hdA i₀⟩ : A) = 1 := Subtype.ext (by
      change algebraMap F₁ Ω (d i₀) = 1
      rw [hd₀, map_one])
    rw [this, map_one]
  -- the relation `∑ d r • a r = 0` in `A`
  have hrel : ∑ r, (⟨algebraMap F₁ Ω (d r), hdA r⟩ : A) * ⟨a r, ha r⟩ = 0 := by
    apply Subtype.ext
    refine (map_sum A.subtype
      (fun r => (⟨algebraMap F₁ Ω (d r), hdA r⟩ : A) * ⟨a r, ha r⟩) Finset.univ).trans ?_
    change ∑ r, algebraMap F₁ Ω (d r) * a r = 0
    have h1 := congrArg (fun z : F₂ => (z : Ω)) hg
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, f,
      IntermediateField.coe_zero] at h1
    have h2 : ∑ r, algebraMap F₁ Ω (d r) * a r =
        algebraMap F₁ Ω (g i₀)⁻¹ * ∑ r, g r • a r := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_eq_div]
    rw [h2, h1, mul_zero]
  have hres := congrArg (residue A) hrel
  rw [map_sum, map_zero] at hres
  simp only [map_mul, hc, har] at hres
  have hlin : ∑ r : s, c r • (r : ResidueField A) = 0 := by
    rw [← hres]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Algebra.smul_def]
  have := Fintype.linearIndependent_iff.mp hli c hlin i₀
  rw [hc₀] at this
  exact one_ne_zero this

omit [Algebra k F₁] [Algebra k Ω] [IsScalarTower k F₁ Ω] in
include hrat in
/-- **The residues of `F₂` span a finite-dimensional `k`-subspace of `κ(A)`**: there is a finite
set `b ⊆ κ(A)` whose `k`-span contains every residue of an element of `F₂` integral at `A`. -/
theorem finite_span_residues [FiniteDimensional F₁ F₂] :
    ∃ b : Set (ResidueField A), b.Finite ∧ resSet A F₂ ⊆ Submodule.span k b := by
  obtain ⟨b, hb, hspan, hli⟩ := exists_linearIndependent k (resSet A F₂)
  have hfin : b.Finite := by
    by_contra hinf
    obtain ⟨s, hsb, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Module.finrank F₁ F₂ + 1)
    have hli' : LinearIndependent k ((↑) : s → ResidueField A) :=
      hli.comp (fun x : s => (⟨x.1, hsb x.2⟩ : b)) fun x y h => Subtype.ext (by
        have := congrArg Subtype.val h
        exact this)
    have := card_le_finrank A hrat F₂ s (hsb.trans hb) hli'
    omega
  refine ⟨b, hfin, fun r hr => ?_⟩
  rw [hspan]
  exact Submodule.subset_span hr

end Residue

section Lift

variable {k F₁ Ω : Type u} [Field k] [Field F₁] [Field Ω] [Algebra k F₁] [Algebra F₁ Ω]
  [Algebra k Ω] [IsScalarTower k F₁ Ω] [IsAlgClosed Ω] (A : ValuationSubring Ω)
  (hk : ∀ c : k, algebraMap k Ω c ∈ A) [Algebra k (ResidueField A)]
  (hkres : ∀ c : k, residue A ⟨algebraMap k Ω c, hk c⟩ = algebraMap k (ResidueField A) c)
  [Algebra.IsIntegral k (ResidueField A)]
  (hrat : ∀ (a : F₁) (ha : algebraMap F₁ Ω a ∈ A),
    ∃ c : k, residue A ⟨_, ha⟩ = algebraMap k (ResidueField A) c)
  (F₂ : IntermediateField F₁ Ω)

include hkres in
/-- **Decomposition elements over a finite extension, from finitely many residues** (proved;
WP-PSI5 generalisation of `exists_decomp_lift`): if the residues at `A` of the elements of `F₂`
lie in the `k`-span of a finite set `b ⊆ κ(A)`, there is a finite set `T ⊆ k̄` such that every
`g ∈ G_k` fixing `T` pointwise is the restriction to `k̄` of a `k`-automorphism `σ` of `Ω` fixing
`F₂` pointwise and mapping `A` onto itself. -/
theorem exists_decomp_lift_of_span [IsGalois F₂ Ω]
    (hspan : ∃ b : Set (ResidueField A), b.Finite ∧ resSet A F₂ ⊆ Submodule.span k b) :
    ∃ T : Finset (kbar k Ω), ∀ g : Gk k Ω, (∀ y ∈ T, g y = y) →
      ∃ σ : Ω ≃ₐ[k] Ω, (∀ z ∈ F₂, σ z = z) ∧ (∀ z, σ z ∈ A ↔ z ∈ A) ∧
        ∀ y : kbar k Ω, σ (y : Ω) = ((g y : kbar k Ω) : Ω) := by
  haveI : IsScalarTower k F₂ Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨b, hbfin, hb⟩ := hspan
  set e := kbarEquiv A hk hkres
  refine ⟨(hbfin.image e.symm).toFinset, fun g hg => ?_⟩
  set ρ : ResidueField A ≃ₐ[k] ResidueField A := (e.symm.trans g).trans e
  have hρb : ∀ r ∈ b, ρ r = r := fun r hr => by
    have h := hg (e.symm r) ((Set.Finite.mem_toFinset _).mpr (Set.mem_image_of_mem _ hr))
    change e (g (e.symm r)) = r
    rw [h, e.apply_symm_apply]
  have hρspan : Submodule.span k b ≤ LinearMap.eqLocus ρ.toLinearMap LinearMap.id :=
    Submodule.span_le.mpr fun r hr => hρb r hr
  obtain ⟨σ₀, hσ₀⟩ := Decomposition.exists_decompositionMap_eq_of_fixes (F := F₂) A hk hkres ρ
    fun a ha => hρspan (hb ⟨_, ha, a.2, rfl⟩)
  have hσA : ∀ z, σ₀.1 z ∈ A ↔ z ∈ A := fun z => by
    have h := ValuationSubring.smul_mem_pointwise_smul_iff (g := σ₀.1) (S := A) (x := z)
    rw [MulAction.mem_stabilizer_iff.mp σ₀.2] at h
    exact h
  refine ⟨(σ₀.1 : Ω ≃ₐ[F₂] Ω).restrictScalars k, fun z hz => σ₀.1.commutes ⟨z, hz⟩, hσA,
    fun y => ?_⟩
  -- compare residues: `κ(A) ≅ k̄`
  have hyA : (y : Ω) ∈ A := kbar_mem A hk y
  have hσy : IsAlgebraic k (σ₀.1 (y : Ω)) :=
    ((mem_algebraicClosure_iff.mp y.2).isIntegral.map
      ((σ₀.1 : Ω ≃ₐ[F₂] Ω).restrictScalars k).toAlgHom).isAlgebraic
  set y' : kbar k Ω := ⟨σ₀.1 (y : Ω), mem_algebraicClosure_iff.mpr hσy⟩
  have h1 : e y' = e (g y) := by
    have h2 := Decomposition.decompositionMap_residue F₂ A hk hkres σ₀ ⟨(y : Ω), hyA⟩
    rw [hσ₀] at h2
    have h3 : ρ (residue A ⟨(y : Ω), hyA⟩) = e (g y) := by
      change e (g (e.symm (residue A ⟨(y : Ω), hyA⟩))) = _
      congr 2
      rw [AlgEquiv.symm_apply_eq]
      rfl
    rw [← h3, h2]
    rfl
  exact congrArg Subtype.val (e.injective h1)

include hrat hkres in
/-- **Decomposition elements over a finite extension of a rational point** (proved): there is a
finite set `T ⊆ k̄` such that every `g ∈ G_k` fixing `T` pointwise is the restriction to `k̄` of a
`k`-automorphism `σ` of `Ω` fixing `F₂` pointwise and mapping `A` onto itself. -/
theorem exists_decomp_lift [FiniteDimensional F₁ F₂] [IsGalois F₂ Ω] :
    ∃ T : Finset (kbar k Ω), ∀ g : Gk k Ω, (∀ y ∈ T, g y = y) →
      ∃ σ : Ω ≃ₐ[k] Ω, (∀ z ∈ F₂, σ z = z) ∧ (∀ z, σ z ∈ A ↔ z ∈ A) ∧
        ∀ y : kbar k Ω, σ (y : Ω) = ((g y : kbar k Ω) : Ω) :=
  exists_decomp_lift_of_span A hk hkres F₂ (finite_span_residues A hrat F₂ (k := k))

omit [Algebra k F₁] [Algebra k Ω] [IsScalarTower k F₁ Ω] [IsAlgClosed Ω]
  [Algebra.IsIntegral k (ResidueField A)] in
/-- **Residues over a point with finite residue field** (WP-PSI5; proved): if the residues of
`F₁` lie in a subfield `k₁ ⊆ κ(A)` finite over `k` (a point over a finite extension of `k`), the
residues of `F₂` lie in the `k`-span of a finite set (`finite_span_residues` over `k₁`, then a
`k`-basis of `k₁`, `Submodule.span_smul_of_span_eq_top`). -/
theorem finite_span_residues_of_fin (k₁ : IntermediateField k (ResidueField A))
    [FiniteDimensional k k₁]
    (hres : ∀ (a : F₁) (ha : algebraMap F₁ Ω a ∈ A), residue A ⟨_, ha⟩ ∈ k₁)
    [FiniteDimensional F₁ F₂] :
    ∃ b : Set (ResidueField A), b.Finite ∧ resSet A F₂ ⊆ Submodule.span k b := by
  obtain ⟨b, hbfin, hb⟩ := finite_span_residues A (k := k₁)
    (fun a ha => ⟨⟨_, hres a ha⟩, rfl⟩) F₂
  refine ⟨(Set.range (Module.finBasis k k₁)) • b, (Set.finite_range _).smul hbfin,
    fun r hr => ?_⟩
  rw [Submodule.span_smul_of_span_eq_top (Module.finBasis k k₁).span_eq]
  exact hb hr

end Lift

end Iut.Multiradial.MonoTheta.DecompLift
