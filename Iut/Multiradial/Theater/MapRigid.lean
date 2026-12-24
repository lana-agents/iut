/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Theater.OuterHom

/-!
# Rigidity of the functors `B(G₁)⁰ ⥤ B(G₂)⁰` of homomorphisms

`Theater/OuterHom.lean` proves rigidity for the functors `isoFunctor σ` of isomorphisms
(`conj_of_isoFunctor_iso`). This file proves the same for the functors `OrbitObj.mapFunctor f`
of continuous homomorphisms `f, g : G₁ → G₂` with open images of open subgroups (for instance
open embeddings, such as `π₁(C̲_K) ↪ π₁(C_{F_mod})`):

* **`conj_of_mapFunctor_iso`**: if `mapFunctor f ≅ mapFunctor g`, then `g = γ f(−) γ⁻¹` for some
  `γ ∈ G₂` (for `G₂` Hausdorff, with a basis of open normal subgroups and complete for them, and
  `g` continuous).

The proof is the one of `conj_of_isoFunctor_iso`, with `g(N)` in place of `τ(N)`: `g(N)` is open
in `G₂` and normalised by `g(G₁)`, and for an open normal subgroup `N'` of `G₂` the subgroup
`g⁻¹(N')` of `G₁` is open and normal with `g(g⁻¹(N')) ⊆ N'`.
-/

namespace Iut.Multiradial.Theater

open CategoryTheory Iut.Frobenioid

section MapRigid

variable {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  (f g : G₁ →* G₂)
  (hf : ∀ U : Subgroup G₁, IsOpen (U : Set G₁) → IsOpen (U.map f : Set G₂))
  (hg : ∀ U : Subgroup G₁, IsOpen (U : Set G₁) → IsOpen (U.map g : Set G₂))
  (η : OrbitObj.mapFunctor f hf ≅ OrbitObj.mapFunctor g hg)

/-- The coset `η(f(N)) = c_N g(N)`, by a representative. -/
noncomputable def mapRigidRep (N : OpenNormalSubgroup G₁) : G₂ :=
  OrbitHom.rep (η.hom.app (OrbitObj.ofONS N))

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
lemma mapRigid_app_mk (N : OpenNormalSubgroup G₁) (x : G₂) :
    (η.hom.app (OrbitObj.ofONS N)).toFun (QuotientGroup.mk x) =
      QuotientGroup.mk (x * mapRigidRep f g hf hg η N) :=
  OrbitHom.apply_mk_of_eq _ (OrbitHom.mk_rep _).symm x

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
lemma mapRigid_mem_of_mem (N : OpenNormalSubgroup G₁) {n : G₁} (hn : n ∈ N.toSubgroup) :
    (mapRigidRep f g hf hg η N)⁻¹ * (f n * mapRigidRep f g hf hg η N) ∈
      N.toSubgroup.map g := by
  have h1 : (QuotientGroup.mk (f n) :
      G₂ ⧸ ((OrbitObj.mapFunctor f hf).obj (OrbitObj.ofONS N)).H) =
      QuotientGroup.mk 1 :=
    QuotientGroup.eq.2 (by
      rw [mul_one]
      exact (N.toSubgroup.map f).inv_mem (Subgroup.mem_map_of_mem f hn))
  have h2 := congrArg (η.hom.app (OrbitObj.ofONS N)).toFun h1
  rw [mapRigid_app_mk, mapRigid_app_mk, one_mul] at h2
  exact QuotientGroup.eq.1 h2.symm

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
lemma mapRigid_rmul (N : OpenNormalSubgroup G₁) (x : G₁) :
    (mapRigidRep f g hf hg η N * g x)⁻¹ * (f x * mapRigidRep f g hf hg η N) ∈
      N.toSubgroup.map g := by
  set c := mapRigidRep f g hf hg η N
  have hnat := congrArg (fun φ => OrbitHom.toFun φ (QuotientGroup.mk 1))
    (η.hom.naturality (OrbitObj.rmul N x))
  simp only [OrbitHom.comp_toFun, Function.comp_apply] at hnat
  have hr : (QuotientGroup.mk (OrbitHom.rep (OrbitObj.rmul N x)) : G₁ ⧸ N.toSubgroup) =
      QuotientGroup.mk x := by
    rw [OrbitHom.mk_rep, OrbitObj.rmul_mk, one_mul]
  obtain ⟨n, hn, hxn⟩ : ∃ n ∈ N.toSubgroup, OrbitHom.rep (OrbitObj.rmul N x) = x * n :=
    ⟨x⁻¹ * OrbitHom.rep (OrbitObj.rmul N x), QuotientGroup.eq.1 hr.symm, by group⟩
  change (η.hom.app _).toFun ((OrbitHom.map f _ (OrbitObj.rmul N x)).toFun
      (QuotientGroup.mk 1)) = (OrbitHom.map g _ (OrbitObj.rmul N x)).toFun
      ((η.hom.app _).toFun (QuotientGroup.mk 1)) at hnat
  erw [OrbitHom.map_mk, mapRigid_app_mk, mapRigid_app_mk, OrbitHom.map_mk] at hnat
  rw [one_mul, one_mul, hxn] at hnat
  have h3 := QuotientGroup.eq.1 hnat.symm
  have hn' := mapRigid_mem_of_mem f g hf hg η N hn
  have hgn : g n ∈ N.toSubgroup.map g := Subgroup.mem_map_of_mem _ hn
  have e : (c * g x)⁻¹ * (f x * c) =
      g n * ((c * g (x * n))⁻¹ * (f (x * n) * c)) * (c⁻¹ * (f n * c))⁻¹ := by
    simp only [map_mul]
    group
  rw [e]
  have h3' : (c * g (x * n))⁻¹ * (f (x * n) * c) ∈ N.toSubgroup.map g := h3
  exact mul_mem (mul_mem hgn h3') (inv_mem hn')

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
lemma mapRigid_proj {N M : OpenNormalSubgroup G₁} (h : N ≤ M) :
    (mapRigidRep f g hf hg η M)⁻¹ * mapRigidRep f g hf hg η N ∈ M.toSubgroup.map g := by
  have hnat := congrArg (fun φ => OrbitHom.toFun φ (QuotientGroup.mk 1))
    (η.hom.naturality (OrbitObj.proj (OrbitObj.ofONS M) (fun _ hx => h hx)))
  simp only [OrbitHom.comp_toFun, Function.comp_apply] at hnat
  set r := OrbitHom.rep (OrbitObj.proj (N := N) (OrbitObj.ofONS M) (fun _ hx => h hx))
  have hr : r ∈ M.toSubgroup := by
    have := OrbitHom.mk_rep (OrbitObj.proj (N := N) (OrbitObj.ofONS M) (fun _ hx => h hx))
    rw [OrbitObj.proj_mk] at this
    exact mk_eq_one_iff.mp this
  change (η.hom.app _).toFun ((OrbitHom.map f _ _).toFun
      (QuotientGroup.mk 1)) = (OrbitHom.map g _ _).toFun
      ((η.hom.app (OrbitObj.ofONS N)).toFun (QuotientGroup.mk 1)) at hnat
  erw [OrbitHom.map_mk, mapRigid_app_mk, mapRigid_app_mk, OrbitHom.map_mk] at hnat
  rw [one_mul, one_mul] at hnat
  have h3 := QuotientGroup.eq.1 hnat
  have h4 := mapRigid_mem_of_mem f g hf hg η M hr
  have hgr : g r ∈ M.toSubgroup.map g := Subgroup.mem_map_of_mem _ hr
  have h3' : (f r * mapRigidRep f g hf hg η M)⁻¹ * (mapRigidRep f g hf hg η N * g r) ∈
      M.toSubgroup.map g := h3
  have e : (mapRigidRep f g hf hg η M)⁻¹ * mapRigidRep f g hf hg η N =
      ((mapRigidRep f g hf hg η M)⁻¹ * (f r * mapRigidRep f g hf hg η M)) *
        ((f r * mapRigidRep f g hf hg η M)⁻¹ * (mapRigidRep f g hf hg η N * g r)) * (g r)⁻¹ := by
    group
  rw [e]
  exact mul_mem (mul_mem h4 h3') (inv_mem hgr)

omit [IsTopologicalGroup G₂] in
/-- The preimage of an open normal subgroup under a continuous homomorphism. -/
def onsComapHom (hgc : Continuous g) (N : OpenNormalSubgroup G₂) : OpenNormalSubgroup G₁ where
  toSubgroup := N.toSubgroup.comap g
  isOpen' := N.isOpen.preimage hgc
  isNormal' := Subgroup.Normal.comap N.isNormal' g

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
lemma mem_of_mem_map_onsComapHom (hgc : Continuous g) (N : OpenNormalSubgroup G₂) {a : G₂}
    (ha : a ∈ (onsComapHom g hgc N).toSubgroup.map g) : a ∈ N.toSubgroup := by
  obtain ⟨b, hb, rfl⟩ := ha
  exact hb

include η in
omit [IsTopologicalGroup G₁] in
/-- **Rigidity of the functors `mapFunctor`**: if `mapFunctor f ≅ mapFunctor g`, then
`g = γ f(−) γ⁻¹` for some `γ ∈ G₂` (for `G₂` Hausdorff, with a basis of open normal subgroups and
complete for them, and `g` continuous). -/
theorem conj_of_mapFunctor_iso [T2Space G₂] (hb : HasONSBasis G₂) (hc : IsONSComplete G₂)
    (hgc : Continuous g) : ∃ γ : G₂, ∀ x, g x = γ * f x * γ⁻¹ := by
  let s : OpenNormalSubgroup G₁ → Set G₂ := fun N =>
    {x | x⁻¹ * mapRigidRep f g hf hg η N ∈ N.toSubgroup.map g}
  have hs_mem : ∀ N, mapRigidRep f g hf hg η N ∈ s N := fun N => by
    change (mapRigidRep f g hf hg η N)⁻¹ * mapRigidRep f g hf hg η N ∈ N.toSubgroup.map g
    rw [inv_mul_cancel]
    exact one_mem _
  have hs_coset : ∀ N x, x ∈ s N → ∀ y, y ∈ s N → x⁻¹ * y ∈ N.toSubgroup.map g :=
    fun N x hx y hy => by
      have e : x⁻¹ * y = (x⁻¹ * mapRigidRep f g hf hg η N) *
          (y⁻¹ * mapRigidRep f g hf hg η N)⁻¹ := by group
      rw [e]
      exact mul_mem hx (inv_mem hy)
  have hs_closed : ∀ N, IsClosed (s N) := fun N => by
    have hU : IsClosed ((N.toSubgroup.map g : Subgroup G₂) : Set G₂) :=
      Subgroup.isClosed_of_isOpen _ (hg _ N.isOpen)
    have hcont : Continuous fun x : G₂ => x⁻¹ * mapRigidRep f g hf hg η N :=
      continuous_inv.mul continuous_const
    exact hU.preimage hcont
  have hs_mono : ∀ {N M : OpenNormalSubgroup G₁}, N ≤ M → s N ⊆ s M := fun {N M} h x hx => by
    change x⁻¹ * mapRigidRep f g hf hg η M ∈ M.toSubgroup.map g
    have hx : x⁻¹ * mapRigidRep f g hf hg η N ∈ N.toSubgroup.map g := hx
    have hp := mapRigid_proj f g hf hg η h
    have hx' : x⁻¹ * mapRigidRep f g hf hg η N ∈ M.toSubgroup.map g :=
      Subgroup.map_mono (f := g) (fun _ hy => h hy) hx
    have e : x⁻¹ * mapRigidRep f g hf hg η M =
        (x⁻¹ * mapRigidRep f g hf hg η N) *
          ((mapRigidRep f g hf hg η M)⁻¹ * mapRigidRep f g hf hg η N)⁻¹ := by group
    rw [e]
    exact mul_mem hx' (inv_mem hp)
  obtain ⟨δ, hδ⟩ : (⋂₀ Set.range s).Nonempty := by
    let N₀ : OpenNormalSubgroup G₁ :=
      { toSubgroup := ⊤, isOpen' := isOpen_univ, isNormal' := inferInstance }
    refine hc _ ⟨s N₀, ⟨N₀, rfl⟩⟩ ?_ ?_ ?_
    · rintro _ ⟨N, rfl⟩ _ ⟨M, rfl⟩
      exact ⟨s (N ⊓ M), ⟨N ⊓ M, rfl⟩, hs_mono inf_le_left, hs_mono inf_le_right⟩
    · rintro _ ⟨N, rfl⟩
      exact ⟨⟨_, hs_mem N⟩, hs_closed N⟩
    · intro N'
      refine ⟨s (onsComapHom g hgc N'), ⟨_, rfl⟩, fun x hx y hy => ?_⟩
      exact mem_of_mem_map_onsComapHom g hgc N' (hs_coset _ x hx y hy)
  have hδN : ∀ N, δ ∈ s N := fun N => hδ _ ⟨N, rfl⟩
  refine ⟨δ⁻¹, fun x => ?_⟩
  -- `(δ g(x))⁻¹ f(x) δ` lies in every `g(N)`.
  have hall : ∀ N : OpenNormalSubgroup G₁,
      (δ * g x)⁻¹ * (f x * δ) ∈ N.toSubgroup.map g := fun N => by
    set c := mapRigidRep f g hf hg η N
    have h1 := mapRigid_rmul f g hf hg η N x
    have h2 : δ⁻¹ * c ∈ N.toSubgroup.map g := hδN N
    have hconj : (g x)⁻¹ * (δ⁻¹ * c) * g x ∈ N.toSubgroup.map g := by
      obtain ⟨n, hn, hne⟩ := h2
      refine ⟨x⁻¹ * n * x, ?_, ?_⟩
      · simpa using N.isNormal'.conj_mem n hn x⁻¹
      · simp only [map_mul, map_inv]
        rw [hne]
    have e : (δ * g x)⁻¹ * (f x * δ) =
        ((g x)⁻¹ * (δ⁻¹ * c) * g x) * ((c * g x)⁻¹ * (f x * c)) * (δ⁻¹ * c)⁻¹ := by group
    rw [e]
    exact mul_mem (mul_mem hconj h1) (inv_mem h2)
  have h1 : (δ * g x)⁻¹ * (f x * δ) = 1 := by
    refine eq_one_of_forall_mem_ons hb fun N' => ?_
    exact mem_of_mem_map_onsComapHom g hgc N' (hall (onsComapHom g hgc N'))
  have h2 : f x * δ = δ * g x := by
    have := congrArg (fun z => δ * g x * z) h1
    simpa [mul_assoc] using this
  calc g x = δ⁻¹ * (f x * δ) := by rw [h2]; group
    _ = δ⁻¹ * f x * δ⁻¹⁻¹ := by group

end MapRigid

end Iut.Multiradial.Theater
