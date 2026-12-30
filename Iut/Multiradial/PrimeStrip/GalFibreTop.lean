/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.NoetherianSpace

/-!
# Lifting points through a closed map of bases with transitive fibres (WP-GFSOI, topology)

This file contains the topological part of the WP-GFSOI reduction of `GalFibreSurjOI`
(`PrimeStrip/GalFibreOI.lean`). It is general topology and does not mention tempered coverings.

Setting: a continuous closed map `g : X → Y`, a covering map `q : E → Y`, a covering map
`π : P → X` and a continuous `h : P → E` over `g` (`q ∘ h = g ∘ π`); `X` is locally connected.
Let `S` be a group of homeomorphisms of `X` over `Y` (`g ∘ σ = g`) such that, for every `y`,
`S` acts **transitively on the connected components of the fibre** `g⁻¹(y)` (`htrans`).

**`exists_eq_of_trans`**: then every point `e` in the connected component of some `h p₀` and
every `x` with `g x = q e` satisfy `σ (π p) = x`, `h p = e` for some `σ ∈ S` and `p ∈ P`, provided
`q` maps that component into the range of `g`.

Proof. In the fibre product `F = X ×_Y E`:
* (`isClopen_range_fib`) the image of `p ↦ (π p, h p)` is open and closed in `F`: near a point,
  over a connected open set `V ⊆ X` evenly covered by `π` with `g(V)` evenly covered by `q`, `F`
  is a disjoint union of sheets `≅ V`, and each sheet of `π` over `V` (connected) is mapped by `h`
  into one sheet of `q`;
* (`isClopen_iUnion_of_preconnected`, `exists_preconnected_nhds_fib`) so the union `C` of the
  images of `p ↦ (σ (π p), h p)`, `σ ∈ S`, is open and closed (`F` has connected neighbourhoods,
  the sheets);
* `C` is `S`-stable, so by `htrans` and connectedness, `C` contains `g⁻¹(q e) × {e}` as soon as it
  meets it;
* (`isClosedMap_fib_snd`) the projection `F → E` is closed (`g` closed, `q` a local
  homeomorphism), so the images of `C` and of its complement are closed in `E`; they are disjoint
  on the component of `h p₀` and cover it, hence the image of `C` contains it.

Everything here is proved (no hypotheses beyond those stated).
-/

open Topology Set TopologicalSpace

namespace Iut

namespace Multiradial

namespace PrimeStrip

namespace GalFibreTop

universe u₁ u₂ u₃ u₄

variable {X : Type u₁} {Y : Type u₂} {E : Type u₃} {P : Type u₄} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace E] [TopologicalSpace P]

/-- The fibre product `X ×_Y E` of `g : X → Y` and `q : E → Y`, as a subspace of `X × E`. -/
abbrev Fib (g : X → Y) (q : E → Y) : Type _ := {z : X × E // g z.1 = q z.2}

/-- A set which is, near every point, either everything or nothing is open and closed. -/
lemma isClopen_of_locally {Z : Type*} [TopologicalSpace Z] {A : Set Z}
    (h : ∀ z, ∃ N ∈ 𝓝 z, N ⊆ A ∨ Disjoint N A) : IsClopen A := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨N, hN, hNA | hNA⟩ := h z
    · exact absurd (hNA (mem_of_mem_nhds hN)) hz
    · exact Filter.mem_of_superset hN fun w hw hwA => Set.disjoint_left.1 hNA hw hwA
  · rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨N, hN, hNA | hNA⟩ := h z
    · exact Filter.mem_of_superset hN hNA
    · exact absurd hz (Set.disjoint_left.1 hNA (mem_of_mem_nhds hN))

/-- In a space where every point has a preconnected neighbourhood, a union of open and closed
sets is open and closed. -/
lemma isClopen_iUnion_of_preconnected {Z : Type*} [TopologicalSpace Z] {ι : Sort*}
    {A : ι → Set Z} (hloc : ∀ z : Z, ∃ N ∈ 𝓝 z, IsPreconnected N) (hA : ∀ i, IsClopen (A i)) :
    IsClopen (⋃ i, A i) := by
  refine isClopen_of_locally fun z => ?_
  obtain ⟨N, hN, hNc⟩ := hloc z
  by_cases hne : ∃ i, (N ∩ A i).Nonempty
  · obtain ⟨i, hi⟩ := hne
    exact ⟨N, hN, Or.inl ((hNc.subset_isClopen (hA i) hi).trans (subset_iUnion A i))⟩
  · push Not at hne
    refine ⟨N, hN, Or.inr ?_⟩
    rw [Set.disjoint_iUnion_right]
    exact fun i => Set.disjoint_iff_inter_eq_empty.2 (hne i)

section Sheets

variable {q : E → Y} {g : X → Y}

/-- An evenly covered neighbourhood identifies a point of `E` over it with its base point and its
label: two points over the neighbourhood with the same image and the same label are equal. -/
lemma eq_of_label {U : Set Y} {I : Type*} [TopologicalSpace I] {Hq : q ⁻¹' U ≃ₜ U × I}
    (hHq : ∀ x, (Hq x).1.1 = q x) {e e' : q ⁻¹' U} (hq : q e = q e')
    (hl : (Hq e).2 = (Hq e').2) : e = e' :=
  Hq.injective (Prod.ext (Subtype.ext (by rw [hHq, hHq, hq])) hl)

/-- The sheet of an evenly covered neighbourhood with label `c`, as a subset of `E`. -/
def sheet {U : Set Y} {I : Type*} [TopologicalSpace I] (Hq : q ⁻¹' U ≃ₜ U × I) (c : I) : Set E :=
  Subtype.val '' (Hq ⁻¹' {u | u.2 = c})

lemma isOpen_sheet {U : Set Y} {I : Type*} [TopologicalSpace I] [DiscreteTopology I]
    (hqU : IsOpen (q ⁻¹' U)) (Hq : q ⁻¹' U ≃ₜ U × I) (c : I) : IsOpen (sheet Hq c) :=
  hqU.isOpenMap_subtype_val _ ((isOpen_discrete {c}).preimage continuous_snd |>.preimage
    Hq.continuous)

lemma mem_sheet {U : Set Y} {I : Type*} [TopologicalSpace I] {Hq : q ⁻¹' U ≃ₜ U × I} {c : I}
    {e : E} :
    e ∈ sheet Hq c ↔ ∃ he : q e ∈ U, (Hq ⟨e, he⟩).2 = c := by
  constructor
  · rintro ⟨⟨e', he'⟩, hc, rfl⟩
    exact ⟨he', hc⟩
  · rintro ⟨he, hc⟩
    exact ⟨⟨e, he⟩, hc, rfl⟩

/-- **Connected neighbourhoods in the fibre product**: if `X` is locally connected, `g` is
continuous and `q` is a covering map, every point of `X ×_Y E` has a preconnected neighbourhood
(a sheet over a connected open neighbourhood of its first coordinate). -/
lemma exists_preconnected_nhds_fib [LocallyConnectedSpace X] (hg : Continuous g)
    (hq : IsCoveringMap q) (z : Fib g q) : ∃ N ∈ 𝓝 z, IsPreconnected N := by
  obtain ⟨⟨x, e⟩, hz⟩ := z
  obtain ⟨_, U, hyU, hU, hqU, Hq, hHq⟩ := hq (q e)
  have hxU : x ∈ g ⁻¹' U := by rw [Set.mem_preimage, hz]; exact hyU
  have hWo : IsOpen (g ⁻¹' U) := hU.preimage hg
  set V := connectedComponentIn (g ⁻¹' U) x
  have hVo : IsOpen V := hWo.connectedComponentIn
  have hxV : x ∈ V := mem_connectedComponentIn hxU
  have hVW : V ⊆ g ⁻¹' U := connectedComponentIn_subset _ _
  set c := (Hq ⟨e, hyU⟩).2
  let s : V → Fib g q := fun v =>
    ⟨(v.1, (Hq.symm (⟨g v.1, hVW v.2⟩, c)).1), by
      have := hHq (Hq.symm (⟨g v.1, hVW v.2⟩, c))
      rw [Homeomorph.apply_symm_apply] at this
      exact this⟩
  have hs : Continuous s := by
    refine Continuous.subtype_mk (continuous_subtype_val.prodMk ?_) _
    refine continuous_subtype_val.comp (Hq.symm.continuous.comp ?_)
    exact (Continuous.subtype_mk (hg.comp continuous_subtype_val) _).prodMk continuous_const
  refine ⟨range s, ?_, ?_⟩
  · -- `range s` is the open set of points over `V` in the sheet with label `c`
    have hrange : range s = (fun w : Fib g q => w.1.1) ⁻¹' V ∩
        (fun w : Fib g q => w.1.2) ⁻¹' sheet Hq c := by
      ext w
      constructor
      · rintro ⟨v, rfl⟩
        refine ⟨v.2, mem_sheet.2 ⟨(Hq.symm (⟨g v.1, hVW v.2⟩, c)).2, ?_⟩⟩
        change (Hq (Hq.symm (⟨g v.1, hVW v.2⟩, c))).2 = c
        rw [Homeomorph.apply_symm_apply]
      · rintro ⟨hwV, hwS⟩
        obtain ⟨hw, hwc⟩ := mem_sheet.1 hwS
        refine ⟨⟨w.1.1, hwV⟩, Subtype.ext (Prod.ext rfl ?_)⟩
        change (Hq.symm (⟨g w.1.1, hVW hwV⟩, c)).1 = w.1.2
        have : Hq.symm (⟨g w.1.1, hVW hwV⟩, c) = ⟨w.1.2, hw⟩ := by
          apply Hq.injective
          rw [Homeomorph.apply_symm_apply]
          exact Prod.ext (Subtype.ext (by rw [hHq]; exact w.2)) hwc.symm
        rw [this]
    rw [hrange]
    refine IsOpen.mem_nhds ((hVo.preimage (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_sheet hqU Hq c).preimage (continuous_snd.comp continuous_subtype_val))) ?_
    exact ⟨hxV, mem_sheet.2 ⟨hyU, rfl⟩⟩
  · haveI : PreconnectedSpace V :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    exact isPreconnected_range hs

/-- **The image of a map of coverings into the fibre product is open and closed.** For covering
maps `π : P → X`, `q : E → Y`, continuous `g`, `h` with `q ∘ h = g ∘ π` and `X` locally
connected, the image of `p ↦ (π p, h p)` in `X ×_Y E` is open and closed. -/
lemma isClopen_range_fib [LocallyConnectedSpace X] (hg : Continuous g) (hq : IsCoveringMap q)
    {π : P → X} (hπ : IsCoveringMap π) {h : P → E} (hh : Continuous h)
    (hqh : ∀ p, q (h p) = g (π p)) :
    IsClopen (range fun p => (⟨(π p, h p), (hqh p).symm⟩ : Fib g q)) := by
  refine isClopen_of_locally fun z => ?_
  obtain ⟨⟨x, e⟩, hz⟩ := z
  obtain ⟨_, U, hyU, hU, hqU, Hq, hHq⟩ := hq (q e)
  obtain ⟨_, Uπ, hxUπ, hUπ, hπU, Hπ, hHπ⟩ := hπ x
  have hxW : x ∈ Uπ ∩ g ⁻¹' U := ⟨hxUπ, by rw [Set.mem_preimage, hz]; exact hyU⟩
  have hWo : IsOpen (Uπ ∩ g ⁻¹' U) := hUπ.inter (hU.preimage hg)
  set V := connectedComponentIn (Uπ ∩ g ⁻¹' U) x
  have hVo : IsOpen V := hWo.connectedComponentIn
  have hxV : x ∈ V := mem_connectedComponentIn hxW
  have hVW : V ⊆ Uπ ∩ g ⁻¹' U := connectedComponentIn_subset _ _
  have hVc : IsPreconnected V := isPreconnected_connectedComponentIn
  set c := (Hq ⟨e, hyU⟩).2
  set N : Set (Fib g q) := (fun w : Fib g q => w.1.1) ⁻¹' V ∩
    (fun w : Fib g q => w.1.2) ⁻¹' sheet Hq c with hNdef
  have hN : N ∈ 𝓝 ⟨(x, e), hz⟩ :=
    IsOpen.mem_nhds ((hVo.preimage (continuous_fst.comp continuous_subtype_val)).inter
      ((isOpen_sheet hqU Hq c).preimage (continuous_snd.comp continuous_subtype_val)))
      ⟨hxV, mem_sheet.2 ⟨hyU, rfl⟩⟩
  refine ⟨N, hN, ?_⟩
  by_cases hint : ∃ w ∈ N, w ∈ range fun p => (⟨(π p, h p), (hqh p).symm⟩ : Fib g q)
  · left
    obtain ⟨w, ⟨hwV, hwS⟩, p₁, rfl⟩ := hint
    obtain ⟨hw₁, hwc₁⟩ := mem_sheet.1 hwS
    have hp₁ : p₁ ∈ π ⁻¹' Uπ := (hVW hwV).1
    set i := (Hπ ⟨p₁, hp₁⟩).2
    -- the section of `π` over `V` through `p₁`
    let sec : V → P := fun v => (Hπ.symm (⟨v.1, (hVW v.2).1⟩, i)).1
    have hsec_π : ∀ v : V, π (sec v) = v.1 := fun v => by
      have := hHπ (Hπ.symm (⟨v.1, (hVW v.2).1⟩, i))
      rw [Homeomorph.apply_symm_apply] at this
      exact this.symm
    have hsec_c : Continuous sec := by
      refine continuous_subtype_val.comp (Hπ.symm.continuous.comp ?_)
      exact (Continuous.subtype_mk (continuous_subtype_val) _).prodMk continuous_const
    have hsecU : ∀ v : V, q (h (sec v)) ∈ U := fun v => by
      rw [hqh, hsec_π]; exact (hVW v.2).2
    let lab : V → q ⁻¹' {q e} := fun v => (Hq ⟨h (sec v), hsecU v⟩).2
    have hlab_c : Continuous lab := by
      refine continuous_snd.comp (Hq.continuous.comp ?_)
      exact Continuous.subtype_mk (hh.comp hsec_c) _
    haveI : PreconnectedSpace V := isPreconnected_iff_preconnectedSpace.1 hVc
    have hsec₁ : sec ⟨π p₁, hwV⟩ = p₁ := by
      change (Hπ.symm (⟨π p₁, (hVW hwV).1⟩, i)).1 = p₁
      have : Hπ.symm (⟨π p₁, (hVW hwV).1⟩, i) = ⟨p₁, hp₁⟩ := by
        apply Hπ.injective
        rw [Homeomorph.apply_symm_apply]
        exact Prod.ext (Subtype.ext (hHπ ⟨p₁, hp₁⟩).symm) rfl
      rw [this]
    have hlab₁ : lab ⟨π p₁, hwV⟩ = c := by
      change (Hq ⟨h (sec ⟨π p₁, hwV⟩), hsecU _⟩).2 = c
      simp only [hsec₁]
      exact hwc₁
    rintro ⟨⟨x', e'⟩, hz'⟩ ⟨hx'V, he'S⟩
    obtain ⟨he', he'c⟩ := mem_sheet.1 he'S
    refine ⟨sec ⟨x', hx'V⟩, Subtype.ext (Prod.ext (hsec_π _) ?_)⟩
    have hl : lab ⟨x', hx'V⟩ = c :=
      ((isPreconnected_univ.image lab hlab_c.continuousOn).subsingleton
        (Set.mem_image_of_mem lab (Set.mem_univ _))
        (Set.mem_image_of_mem lab (Set.mem_univ _))).trans hlab₁
    have := eq_of_label hHq (e := ⟨h (sec ⟨x', hx'V⟩), hsecU _⟩) (e' := ⟨e', he'⟩)
      (by change q (h _) = q e'; rw [hqh, hsec_π]; exact hz') (hl.trans he'c.symm)
    exact congrArg Subtype.val this
  · right
    push Not at hint
    exact Set.disjoint_left.2 fun w hwN hw => hint w hwN hw

/-- **The projection of the fibre product to `E` is closed** if `g` is closed and `q` is a
covering map. -/
lemma isClosedMap_fib_snd (hg : Continuous g) (hgc : IsClosedMap g) (hq : IsCoveringMap q) :
    IsClosedMap fun w : Fib g q => w.1.2 := by
  intro K hK
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro e he
  obtain ⟨_, U, hyU, hU, hqU, Hq, hHq⟩ := hq (q e)
  set c := (Hq ⟨e, hyU⟩).2
  let s : U → E := fun u => (Hq.symm (u, c)).1
  have hs_q : ∀ u, q (s u) = u := fun u => by
    have := hHq (Hq.symm (u, c))
    rw [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have hs_c : Continuous s :=
    continuous_subtype_val.comp (Hq.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hs_eq : ∀ (e' : E) (he' : q e' ∈ U), (Hq ⟨e', he'⟩).2 = c → s ⟨q e', he'⟩ = e' := by
    intro e' he' hc
    change (Hq.symm (⟨q e', he'⟩, c)).1 = e'
    have : Hq.symm (⟨q e', he'⟩, c) = ⟨e', he'⟩ := by
      apply Hq.injective
      rw [Homeomorph.apply_symm_apply]
      exact Prod.ext (Subtype.ext (hHq ⟨e', he'⟩).symm) hc.symm
    rw [this]
  -- the points of `g⁻¹ U` whose lift into the sheet `c` lies in `K`
  let t : g ⁻¹' U → Fib g q := fun x => ⟨(x.1, s ⟨g x.1, x.2⟩), (hs_q ⟨g x.1, x.2⟩).symm⟩
  have ht : Continuous t := by
    refine Continuous.subtype_mk (continuous_subtype_val.prodMk ?_) _
    exact hs_c.comp (Continuous.subtype_mk (hg.comp continuous_subtype_val) _)
  set K' : Set (g ⁻¹' U) := t ⁻¹' K
  have hK' : IsClosed K' := hK.preimage ht
  set L : Set U := (U.restrictPreimage g) '' K'
  have hL : IsClosed L := (hgc.restrictPreimage U) _ hK'
  refine ⟨Subtype.val '' (Hq ⁻¹' (Lᶜ ×ˢ {c})), ?_, ?_, ?_⟩
  · rintro _ ⟨⟨e', he'⟩, ⟨hL', hc'⟩, rfl⟩ ⟨⟨⟨x, e''⟩, hw⟩, hwK, he''⟩
    simp only at he''
    subst he''
    have hx : x ∈ g ⁻¹' U := by rw [Set.mem_preimage, hw]; exact he'
    refine hL' ⟨⟨x, hx⟩, ?_, Subtype.ext ?_⟩
    · change t ⟨x, hx⟩ ∈ K
      have : t ⟨x, hx⟩ = ⟨(x, e''), hw⟩ := by
        refine Subtype.ext (Prod.ext rfl ?_)
        change s ⟨g x, hx⟩ = e''
        have h1 : (⟨g x, hx⟩ : U) = ⟨q e'', he'⟩ := Subtype.ext hw
        rw [h1]
        exact hs_eq e'' he' hc'
      rw [this]
      exact hwK
    · change g x = ((Hq ⟨e'', he'⟩).1 : Y)
      rw [hHq]
      exact hw
  · exact hqU.isOpenMap_subtype_val _ ((hL.isOpen_compl.prod (isOpen_discrete {c})).preimage
      Hq.continuous)
  · refine ⟨⟨e, hyU⟩, ⟨?_, rfl⟩, rfl⟩
    rintro ⟨⟨x, hx⟩, hxK, hxe⟩
    refine he ⟨t ⟨x, hx⟩, hxK, ?_⟩
    change s ⟨g x, hx⟩ = e
    have h1 : (⟨g x, hx⟩ : U) = ⟨q e, hyU⟩ := by
      refine Subtype.ext ?_
      have := congrArg Subtype.val hxe
      exact this.trans (hHq _)
    rw [h1]
    exact hs_eq e hyU rfl

end Sheets

/-- **Lifting through a closed map with transitive fibres** (formal topology). Let `g : X → Y` be
continuous and closed, `q : E → Y` and `π : P → X` covering maps, `h : P → E` continuous with
`q ∘ h = g ∘ π`, `X` locally connected, and `S` a group of homeomorphisms of `X` over `Y` acting
transitively on the connected components of every fibre of `g`. Let `E₀ ⊆ E` be preconnected,
containing some `h p₀`, with `q(E₀)` in the range of `g`. Then for `e ∈ E₀` and `x` with
`g x = q e` there are `σ ∈ S` and `p` with `σ (π p) = x` and `h p = e`. -/
theorem exists_eq_of_trans [LocallyConnectedSpace X] {g : X → Y} (hg : Continuous g)
    (hgc : IsClosedMap g) {q : E → Y} (hq : IsCoveringMap q) {π : P → X} (hπ : IsCoveringMap π)
    {h : P → E} (hh : Continuous h) (hqh : ∀ p, q (h p) = g (π p)) (S : Subgroup (X ≃ₜ X))
    (hS : ∀ σ ∈ S, ∀ x, g (σ x) = g x)
    (htrans : ∀ x x', g x = g x' → ∃ σ ∈ S, σ x ∈ connectedComponentIn (g ⁻¹' {g x'}) x')
    {E₀ : Set E} (hE₀ : IsPreconnected E₀) (p₀ : P) (hp₀ : h p₀ ∈ E₀)
    (hrange : ∀ e ∈ E₀, q e ∈ range g) {e : E} (he : e ∈ E₀) {x : X} (hx : g x = q e) :
    ∃ σ ∈ S, ∃ p, σ (π p) = x ∧ h p = e := by
  -- the images of `p ↦ (σ (π p), h p)`
  let A : S → Set (Fib g q) := fun σ =>
    range fun p => (⟨((σ : X ≃ₜ X) (π p), h p), by rw [hS σ σ.2, hqh]⟩ : Fib g q)
  have hA : ∀ σ, IsClopen (A σ) := fun σ =>
    isClopen_range_fib hg hq (hπ.homeomorph_comp (σ : X ≃ₜ X)) hh
      (fun p => by rw [hqh]; exact (hS σ σ.2 (π p)).symm)
  set C := ⋃ σ, A σ
  have hC : IsClopen C :=
    isClopen_iUnion_of_preconnected (exists_preconnected_nhds_fib hg hq) hA
  have hmemC : ∀ (σ : X ≃ₜ X) (hσ : σ ∈ S) (p : P) (w : Fib g q), w.1 = (σ (π p), h p) →
      w ∈ C := fun σ hσ p w hw => mem_iUnion.2 ⟨⟨σ, hσ⟩, p, Subtype.ext hw.symm⟩
  -- `C` contains the whole fibre over `q e'` as soon as it meets it
  have hsat : ∀ w ∈ C, ∀ x' (hx' : g x' = q w.1.2), (⟨(x', w.1.2), hx'⟩ : Fib g q) ∈ C := by
    intro w hw x' hx'
    obtain ⟨⟨σ₀, hσ₀⟩, p, rfl⟩ := mem_iUnion.1 hw
    obtain ⟨σ, hσ, hσx⟩ := htrans ((σ₀ : X ≃ₜ X) (π p)) x' (by
      rw [hS σ₀ hσ₀, ← hqh]; exact hx'.symm)
    set Kc := connectedComponentIn (g ⁻¹' {g x'}) x'
    let k : Kc → Fib g q := fun v => ⟨(v.1, h p), by
      have := connectedComponentIn_subset _ _ v.2
      rw [Set.mem_preimage, Set.mem_singleton_iff] at this
      rw [this]; exact hx'⟩
    have hk : Continuous k :=
      Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) _
    haveI : PreconnectedSpace Kc :=
      isPreconnected_iff_preconnectedSpace.1 isPreconnected_connectedComponentIn
    have hKC : range k ⊆ C := by
      refine (isPreconnected_range hk).subset_isClopen hC ⟨k ⟨_, hσx⟩, mem_range_self _, ?_⟩
      exact hmemC (σ * σ₀) (S.mul_mem hσ hσ₀) p _ rfl
    exact hKC ⟨⟨x', mem_connectedComponentIn rfl⟩, rfl⟩
  -- the images of `C` and of its complement in `E`
  have hpr := isClosedMap_fib_snd hg hgc hq
  set D := (fun w : Fib g q => w.1.2) '' C
  set D' := (fun w : Fib g q => w.1.2) '' Cᶜ
  have hD : IsClosed D := hpr _ hC.isClosed
  have hD' : IsClosed D' := hpr _ hC.isOpen.isClosed_compl
  have hsub : E₀ ⊆ D ∪ D' := by
    intro e' he'
    obtain ⟨x₁, hx₁⟩ := hrange e' he'
    by_cases hw : (⟨(x₁, e'), hx₁⟩ : Fib g q) ∈ C
    · exact Or.inl ⟨_, hw, rfl⟩
    · exact Or.inr ⟨_, hw, rfl⟩
  have hdisj : E₀ ∩ (D ∩ D') = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun e' he' => ?_
    obtain ⟨_, ⟨w, hw, hwe⟩, ⟨w', hw', hwe'⟩⟩ := he'
    simp only at hwe hwe'
    apply hw'
    have hww : w'.1.2 = w.1.2 := hwe'.trans hwe.symm
    have h1 := hsat w hw w'.1.1 (by rw [w'.2, hww])
    have h2 : (⟨(w'.1.1, w.1.2), by rw [w'.2, hww]⟩ : Fib g q) = w' :=
      Subtype.ext (Prod.ext rfl hww.symm)
    rw [← h2]
    exact h1
  have hp₀D : h p₀ ∈ D :=
    ⟨⟨(π p₀, h p₀), (hqh p₀).symm⟩, hmemC 1 S.one_mem p₀ _ rfl, rfl⟩
  have hED : E₀ ⊆ D := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hE₀ D D' hD hD' hsub hdisj with h' | h'
    · exact h'
    · exfalso
      have hm : h p₀ ∈ E₀ ∩ (D ∩ D') := ⟨hp₀, hp₀D, h' hp₀⟩
      rw [hdisj] at hm
      exact hm
  obtain ⟨w, hw, rfl⟩ := hED he
  have hxC := hsat w hw x hx
  obtain ⟨⟨σ, hσ⟩, p, hp⟩ := mem_iUnion.1 hxC
  have hp' := congrArg Subtype.val hp
  exact ⟨σ, hσ, p, congrArg Prod.fst hp', congrArg Prod.snd hp'⟩

/-- **A noetherian space is locally connected**: the connected components of an open subset
(a noetherian space, a finite union of irreducible closed subsets) are open in it. -/
theorem locallyConnectedSpace_of_noetherianSpace (Z : Type*) [TopologicalSpace Z]
    [NoetherianSpace Z] : LocallyConnectedSpace Z := by
  refine locallyConnectedSpace_iff_connectedComponentIn_open.2 fun F hF x hx => ?_
  rw [connectedComponentIn_eq_image hx]
  refine hF.isOpenMap_subtype_val _ ?_
  obtain ⟨T, hTf, hTc, hTi, hTU⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (α := F) isClosed_univ
  set C := connectedComponent (⟨x, hx⟩ : F)
  have hcompl : Cᶜ = ⋃₀ {t ∈ T | ¬ t ⊆ C} := by
    ext w
    constructor
    · intro hw
      have hw' : w ∈ ⋃₀ T := by rw [← hTU]; trivial
      obtain ⟨t, ht, hwt⟩ := hw'
      refine ⟨t, ⟨ht, fun htC => hw (htC hwt)⟩, hwt⟩
    · rintro ⟨t, ⟨ht, htC⟩, hwt⟩ hwC
      exact htC (((hTi t ht).2.isPreconnected.subset_connectedComponent hwt).trans
        (connectedComponent_eq hwC).symm.subset)
  rw [← isClosed_compl_iff, hcompl]
  rw [Set.sUnion_eq_biUnion]
  exact (hTf.subset fun t ht => ht.1).isClosed_biUnion fun t ht => hTc t ht.1

end GalFibreTop

end PrimeStrip

end Multiradial

end Iut
