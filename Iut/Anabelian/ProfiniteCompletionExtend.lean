/-
Copyright (c) 2027 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# Automorphisms extend to the profinite completion (generic, proved)

For a topological group `T`, a profinite group `E` (compact, Hausdorff, totally disconnected
topological group) and a homomorphism `f : T →* E`, `IsProfiniteCompletionMap f` says that `f`
*is the profinite completion map* of `T`:

* `f` is continuous and has dense range, and
* every open subgroup of finite index of `T` contains `f⁻¹(U)` for some open subgroup `U` of `E`.

Equivalently (standard, **not formalised here**): the induced continuous homomorphism from the
profinite completion `lim_N T / N` (`N` ranging over the open normal subgroups of finite index of
`T`) to `E` is an isomorphism of topological groups — the second condition is its injectivity
(together with the openness of the `f⁻¹(U)`, which is continuity), the first its surjectivity
(`E` compact). This is the sense of "the profinite completion of `π₁^{tp}(X)` is naturally
isomorphic to the usual étale fundamental group `π₁(X)`" in [AbsTopI] §4 (see
`Iut.Anabelian.TempProfCompletion`).

**Main result (proved, no hypotheses beyond the above):**
`IsProfiniteCompletionMap.exists_extend`: every continuous automorphism `σ` of `T` extends along
`f` to a continuous automorphism `σ'` of `E` (`f (σ g) = σ' (f g)`). Proof: `σ` permutes the open
subgroups of finite index of `T`, and the `f⁻¹(U)` are cofinal among them, so `f ∘ σ` factors
through `f(T)` (`IsProfiniteCompletionMap.map_eq_of_map_eq`) as a homomorphism `f(T) → E` that is
continuous at `1`, hence uniformly continuous; it extends to `E` (complete, being compact) by
density (`uniformly_extend_*`); the extension is multiplicative by density, and the extension of
`σ⁻¹` is its inverse.
-/

namespace Iut.Anabelian

open Topology Filter

variable {T E : Type*} [Group T] [TopologicalSpace T] [Group E] [TopologicalSpace E]

/-- **`f : T →* E` is the profinite completion map of `T`**: `f` is continuous with dense range
and every open subgroup of finite index of `T` contains the preimage of an open subgroup of `E`.
(For `E` profinite, equivalent to `lim_N T / N → E` being an isomorphism, `N` over the open normal
subgroups of finite index; this equivalence is not formalised.) -/
def IsProfiniteCompletionMap (f : T →* E) : Prop :=
  Continuous f ∧ DenseRange f ∧
    ∀ N : Subgroup T, IsOpen (N : Set T) → N.FiniteIndex →
      ∃ U : OpenSubgroup E, (U : Subgroup E).comap f ≤ N

namespace IsProfiniteCompletionMap

variable [IsTopologicalGroup E] [CompactSpace E]
  [TotallyDisconnectedSpace E] {f : T →* E}

omit [TopologicalSpace T] [TotallyDisconnectedSpace E] in
/-- The preimage of an open subgroup of the compact group `E` has finite index. -/
lemma finiteIndex_comap (U : OpenSubgroup E) : ((U : Subgroup E).comap f).FiniteIndex := by
  haveI : Finite (E ⧸ (U : Subgroup E)) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  haveI : (U : Subgroup E).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  constructor
  rw [Subgroup.index_comap]
  exact fun h => Subgroup.FiniteIndex.index_ne_zero (Subgroup.index_eq_zero_of_relIndex_eq_zero h)

omit [TotallyDisconnectedSpace E] in
/-- **`σ` respects the completion topology**: for a continuous automorphism `σ` of `T` and an open
subgroup `U` of `E`, some open subgroup `U'` of `E` satisfies `f t ∈ U' → f (σ t) ∈ U`. -/
lemma exists_map_mem (hf : IsProfiniteCompletionMap f) (σ : T ≃ₜ* T) (U : OpenSubgroup E) :
    ∃ U' : OpenSubgroup E, ∀ t, f t ∈ U' → f (σ t) ∈ U := by
  set N : Subgroup T := ((U : Subgroup E).comap f).comap (σ : T →* T) with hN
  have hNo : IsOpen (N : Set T) := U.isOpen.preimage (hf.1.comp σ.continuous)
  have hNi : N.FiniteIndex := by
    haveI := finiteIndex_comap (f := f) U
    constructor
    rw [hN, Subgroup.index_comap_of_surjective _ σ.surjective]
    exact Subgroup.FiniteIndex.index_ne_zero
  obtain ⟨U', hU'⟩ := hf.2.2 N hNo hNi
  exact ⟨U', fun t ht => hU' ht⟩

/-- **`f ∘ σ` factors through `f`**: `f x = f y → f (σ x) = f (σ y)`. -/
lemma map_eq_of_map_eq (hf : IsProfiniteCompletionMap f) (σ : T ≃ₜ* T) {x y : T}
    (h : f x = f y) : f (σ x) = f (σ y) := by
  have h1 : f (x⁻¹ * y) = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
  suffices f (σ (x⁻¹ * y)) = 1 by
    rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at this
    exact this
  by_contra hne
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := f (σ (x⁻¹ * y)))) (Ne.symm hne)
  obtain ⟨U', hU'⟩ := exists_map_mem hf σ W.toOpenSubgroup
  exact hW (hU' _ (h1 ▸ U'.one_mem)) rfl

/-- The homomorphism `f(T) → E`, `f t ↦ f (σ t)`. -/
noncomputable def rangeMap (hf : IsProfiniteCompletionMap f) (σ : T ≃ₜ* T) : f.range →* E where
  toFun s := f (σ s.2.choose)
  map_one' := by
    have h : f (1 : f.range).2.choose = f 1 := by rw [(1 : f.range).2.choose_spec, map_one]; rfl
    rw [hf.map_eq_of_map_eq σ h, map_one, map_one]
  map_mul' s s' := by
    have h : f (s * s').2.choose = f (s.2.choose * s'.2.choose) := by
      rw [(s * s').2.choose_spec, map_mul, s.2.choose_spec, s'.2.choose_spec]; rfl
    rw [hf.map_eq_of_map_eq σ h, map_mul, map_mul]

lemma rangeMap_apply (hf : IsProfiniteCompletionMap f) (σ : T ≃ₜ* T) (t : T) :
    hf.rangeMap σ ⟨f t, t, rfl⟩ = f (σ t) :=
  hf.map_eq_of_map_eq σ (⟨f t, t, rfl⟩ : f.range).2.choose_spec

lemma continuousAt_rangeMap (hf : IsProfiniteCompletionMap f) (σ : T ≃ₜ* T) :
    ContinuousAt (hf.rangeMap σ) 1 := by
  rw [ContinuousAt, map_one]
  intro V hV
  obtain ⟨W, hW⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_interior (s := V)) (mem_interior_iff_mem_nhds.2 hV)
  obtain ⟨U', hU'⟩ := exists_map_mem hf σ W.toOpenSubgroup
  have hmem : {s : f.range | (s : E) ∈ (U' : Set E)} ∈ 𝓝 (1 : f.range) :=
    (U'.isOpen.preimage continuous_subtype_val).mem_nhds U'.one_mem
  refine Filter.mem_map.2 (Filter.mem_of_superset hmem fun s hs => ?_)
  refine interior_subset (s := V) (hW ?_)
  change f (σ s.2.choose) ∈ W
  exact hU' _ (by rw [s.2.choose_spec]; exact hs)

/-- **Extension along the profinite completion** of a continuous automorphism, as a continuous
homomorphism `E →* E` with `f ∘ σ = σ' ∘ f`. -/
lemma exists_extend_hom [T2Space E] (hf : IsProfiniteCompletionMap f) (σ : T ≃ₜ* T) :
    ∃ φ : E →* E, Continuous φ ∧ ∀ t, φ (f t) = f (σ t) := by
  letI : UniformSpace E := uniformSpaceOfCompactR1
  haveI : IsUniformGroup E := IsUniformGroup.of_compactSpace
  have he : IsUniformInducing (Subtype.val : f.range → E) :=
    isUniformEmbedding_subtype_val.isUniformInducing
  have hd : DenseRange (Subtype.val : f.range → E) := by
    have : Set.range (Subtype.val : f.range → E) = Set.range f := by
      ext x; simp [MonoidHom.mem_range]
    rw [DenseRange, this]; exact hf.2.1
  have hg : UniformContinuous (hf.rangeMap σ) :=
    MonoidHom.uniformContinuous_of_continuousAt_one _ (hf.continuousAt_rangeMap σ)
  set ψ := (he.isDenseInducing hd).extend (hf.rangeMap σ) with hψ
  have hψc : Continuous ψ := (uniformContinuous_uniformly_extend he hd hg).continuous
  have hψf : ∀ t, ψ (f t) = f (σ t) := fun t => by
    rw [← hf.rangeMap_apply σ t]
    exact uniformly_extend_of_ind he hd hg ⟨f t, t, rfl⟩
  have hmul : ∀ x y, ψ (x * y) = ψ x * ψ y := by
    have hd2 : DenseRange (Prod.map f f) := hf.2.1.prodMap hf.2.1
    have := hd2.equalizer (g := fun p : E × E => ψ (p.1 * p.2)) (h := fun p => ψ p.1 * ψ p.2)
      (hψc.comp continuous_mul) ((hψc.comp continuous_fst).mul (hψc.comp continuous_snd))
      (funext fun p => by simp [← map_mul, hψf])
    exact fun x y => congrFun this (x, y)
  have hone : ψ 1 = 1 := by rw [← map_one f, hψf, map_one, map_one]
  exact ⟨{ toFun := ψ, map_one' := hone, map_mul' := hmul }, hψc, hψf⟩

/-- **Every continuous automorphism of `T` extends to the profinite completion `E`** (proved):
for `f` the profinite completion map, every `σ : T ≃ₜ* T` has a continuous automorphism
`σ' : E ≃ₜ* E` with `f (σ g) = σ' (f g)`. -/
theorem exists_extend [T2Space E] (hf : IsProfiniteCompletionMap f) (σ : T ≃ₜ* T) :
    ∃ σ' : E ≃ₜ* E, ∀ g, f (σ g) = σ' (f g) := by
  obtain ⟨φ, hφc, hφ⟩ := hf.exists_extend_hom σ
  obtain ⟨φ', hφ'c, hφ'⟩ := hf.exists_extend_hom σ.symm
  have h1 : ∀ x, φ (φ' x) = x := fun x => by
    have := hf.2.1.equalizer (g := fun x => φ (φ' x)) (h := id) (hφc.comp hφ'c) continuous_id
      (funext fun t => by simp [hφ', hφ])
    exact congrFun this x
  have h2 : ∀ x, φ' (φ x) = x := fun x => by
    have := hf.2.1.equalizer (g := fun x => φ' (φ x)) (h := id) (hφ'c.comp hφc) continuous_id
      (funext fun t => by simp [hφ', hφ])
    exact congrFun this x
  let σ' : E ≃ₜ* E :=
    { toFun := φ
      invFun := φ'
      left_inv := h2
      right_inv := h1
      map_mul' := φ.map_mul
      continuous_toFun := hφc
      continuous_invFun := hφ'c }
  exact ⟨σ', fun g => (hφ g).symm⟩

end IsProfiniteCompletionMap

end Iut.Anabelian
