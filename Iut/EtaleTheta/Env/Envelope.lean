/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.CyclotomicEnvelope

/-!
# The cyclotomic envelope as a fibre product ([EtTh], Definition 2.10, Proposition 2.11)

[EtTh], Definition 2.10: for a topological group `Π` with an augmentation `Π ↠ G_K`, the
**cyclotomic envelope** is the fibre product `Π[μ_N] = Π ×_{G_K} (μ_N ⋊ G_K)`, the geometric
part is `Δ[μ_N] = Ker(Π[μ_N] ↠ G_K) = Δ × μ_N` for `Δ = Ker(Π ↠ G_K)`, and the trivial section
of `μ_N ⋊ G_K ↠ G_K` gives the **tautological section** `s^alg_Π : Π → Π[μ_N]`.

`CyclotomicEnvelope.lean` works with the semidirect product `μ ⋊ Π` for the action of `Π` on
`μ` through the augmentation. Here we

* show that `μ ⋊ Π` (product topology) is a topological group when `μ` is discrete and the
  action has open kernel (`Envelope.isTopologicalGroup`);
* define the fibre product of Def. 2.10 literally (`fibreEnvelope`) and identify it with
  `μ ⋊ Π` as topological groups (`fibreEquiv`), compatibly with the projections to `Π` and the
  tautological sections (`fibreEquiv_symm_inr`);
* identify `Δ[μ]` with `Δ × μ` (`geomEquiv`) and prove **Prop. 2.11(i)** for it
  (`mem_center_geom_iff`: the kernel of `Δ[μ] ↠ Δ` is the center, if `Δ` is center-free) and its
  consequence for isomorphisms (`geom_right_eq_one_iff_of_equiv`);
* Prop. 2.11(ii) itself (open subgroups, isomorphisms of topological groups) is
  `Envelope.mem_range_inl_iff` / `Envelope.apply_mem_range_inl_iff` (`CyclotomicEnvelope.lean`);
  for `Π_Y[μ]` see `Env.mem_openCentralizers_envY`. (The former finite-index variant, which
  needed an unpublished input for `Π^tp_Y`, is deleted.)
-/

namespace Iut.EtaleTheta

open SemidirectProduct

namespace Envelope

section Topology

variable {μ P : Type*} [CommGroup μ] [Group P] [TopologicalSpace μ] [TopologicalSpace P]
  {φ : P →* MulAut μ}

lemma continuous_left : Continuous fun x : μ ⋊[φ] P => x.left :=
  continuous_fst.comp (homeomorphProd (φ := φ)).continuous

lemma continuous_right : Continuous fun x : μ ⋊[φ] P => x.right :=
  continuous_snd.comp (homeomorphProd (φ := φ)).continuous

lemma continuous_mk {X : Type*} [TopologicalSpace X] {f : X → μ} {g : X → P} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => (⟨f x, g x⟩ : μ ⋊[φ] P) :=
  (homeomorphProd (φ := φ)).symm.continuous.comp (hf.prodMk hg)

lemma continuous_inl : Continuous (inl : μ → μ ⋊[φ] P) :=
  continuous_mk (φ := φ) continuous_id continuous_const

lemma continuous_inr : Continuous (inr : P → μ ⋊[φ] P) :=
  continuous_mk (φ := φ) continuous_const continuous_id

/-- The action map `Π × μ → μ` is continuous if `μ` is discrete and the action has open
kernel. -/
lemma continuous_act [DiscreteTopology μ] [IsTopologicalGroup P] (hφ : IsOpen (φ.ker : Set P)) :
    Continuous fun p : P × μ => φ p.1 p.2 := by
  rw [continuous_discrete_rng]
  intro m
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨g, n⟩ hgn
  refine ⟨((fun h => g⁻¹ * h) ⁻¹' (φ.ker : Set P)) ×ˢ {n}, ?_,
    (hφ.preimage (continuous_const.mul continuous_id)).prod (isOpen_discrete _),
    ⟨by simp, rfl⟩⟩
  rintro ⟨g', n'⟩ ⟨hg', hn'⟩
  simp only [Set.mem_singleton_iff] at hn'
  subst hn'
  have hk' : φ (g⁻¹ * g') = 1 := hg'
  have hg'' : g' = g * (g⁻¹ * g') := (mul_inv_cancel_left g g').symm
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hgn ⊢
  rw [hg'', map_mul, MulAut.mul_apply, hk', MulAut.one_apply, hgn]

/-- **The cyclotomic envelope is a topological group** (product topology), for `μ` discrete and
an action with open kernel. -/
theorem isTopologicalGroup [DiscreteTopology μ] [IsTopologicalGroup P]
    (hφ : IsOpen (φ.ker : Set P)) : IsTopologicalGroup (μ ⋊[φ] P) where
  continuous_mul := by
    have hact := continuous_act hφ
    change Continuous fun p : (μ ⋊[φ] P) × (μ ⋊[φ] P) =>
      (⟨p.1.left * φ p.1.right p.2.left, p.1.right * p.2.right⟩ : μ ⋊[φ] P)
    refine continuous_mk ?_ ?_
    · exact (continuous_of_discreteTopology (f := fun q : μ × μ => q.1 * q.2)).comp
        (((continuous_left (φ := φ)).comp continuous_fst).prodMk
          (hact.comp (((continuous_right (φ := φ)).comp continuous_fst).prodMk
            ((continuous_left (φ := φ)).comp continuous_snd))))
    · exact ((continuous_right (φ := φ)).comp continuous_fst).mul
        ((continuous_right (φ := φ)).comp continuous_snd)
  continuous_inv := by
    have hact := continuous_act hφ
    change Continuous fun x : μ ⋊[φ] P =>
      (⟨φ x.right⁻¹ x.left⁻¹, x.right⁻¹⟩ : μ ⋊[φ] P)
    refine continuous_mk ?_ (continuous_right (φ := φ)).inv
    exact hact.comp ((continuous_right (φ := φ)).inv.prodMk
      ((continuous_of_discreteTopology (f := fun q : μ => q⁻¹)).comp (continuous_left (φ := φ))))

end Topology

/-! ### The fibre product of [EtTh], Definition 2.10 -/

section FibreProduct

variable {P G μ : Type*} [Group P] [Group G] [CommGroup μ] (aug : P →* G)
  (ψ : G →* MulAut μ)

/-- **[EtTh], Definition 2.10**: the cyclotomic envelope `Π[μ] = Π ×_G (μ ⋊ G)`. -/
def fibreEnvelope : Subgroup (P × (μ ⋊[ψ] G)) :=
  (aug.comp (MonoidHom.fst _ _)).eqLocus (rightHom.comp (MonoidHom.snd _ _))

lemma mem_fibreEnvelope (x : P × (μ ⋊[ψ] G)) : x ∈ fibreEnvelope aug ψ ↔ aug x.1 = x.2.right :=
  Iff.rfl

/-- The fibre product is the semidirect product for the action through the augmentation. -/
def fibreMulEquiv : fibreEnvelope aug ψ ≃* μ ⋊[ψ.comp aug] P where
  toFun x := ⟨(x : P × (μ ⋊[ψ] G)).2.left, (x : P × (μ ⋊[ψ] G)).1⟩
  invFun y := ⟨(y.right, ⟨y.left, aug y.right⟩), rfl⟩
  left_inv x := by
    obtain ⟨⟨p, m, σ⟩, hx⟩ := x
    have hx' : aug p = σ := hx
    subst hx'
    rfl
  right_inv y := rfl
  map_mul' x y := by
    obtain ⟨⟨p, m, σ⟩, hx⟩ := x
    obtain ⟨⟨q, n, τ⟩, hy⟩ := y
    have hx' : aug p = σ := hx
    subst hx'
    rfl

@[simp] lemma fibreMulEquiv_left (x : fibreEnvelope aug ψ) :
    (fibreMulEquiv aug ψ x).left = (x : P × (μ ⋊[ψ] G)).2.left := rfl

@[simp] lemma fibreMulEquiv_right (x : fibreEnvelope aug ψ) :
    (fibreMulEquiv aug ψ x).right = (x : P × (μ ⋊[ψ] G)).1 := rfl

/-- The **tautological section** `s^alg_Π : Π → Π[μ]` of Def. 2.10, induced by the trivial
section of `μ ⋊ G ↠ G`. -/
def salgFibre : P →* fibreEnvelope aug ψ :=
  ((MonoidHom.prod (MonoidHom.id P) (inr.comp aug)).codRestrict _ fun _ => rfl)

/-- Under `fibreMulEquiv`, the tautological section is `inr`. -/
@[simp] lemma fibreMulEquiv_salgFibre (p : P) :
    fibreMulEquiv aug ψ (salgFibre aug ψ p) = inr p := rfl

lemma fibreEquiv_symm_inr (p : P) : (fibreMulEquiv aug ψ).symm (inr p) = salgFibre aug ψ p :=
  (fibreMulEquiv aug ψ).symm_apply_eq.2 rfl

variable [TopologicalSpace P] [TopologicalSpace G] [TopologicalSpace μ]

open scoped Envelope in
/-- **[EtTh], Definition 2.10, topologically**: for a continuous augmentation, the fibre product
`Π ×_G (μ ⋊ G)` (subspace of the product topology) is isomorphic as a topological group to
`μ ⋊ Π` with the product topology. -/
def fibreEquiv (haug : Continuous aug) : fibreEnvelope aug ψ ≃ₜ* μ ⋊[ψ.comp aug] P where
  toMulEquiv := fibreMulEquiv aug ψ
  continuous_toFun := continuous_mk (continuous_left.comp (continuous_snd.comp
    continuous_subtype_val)) (continuous_fst.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_right.prodMk (continuous_mk continuous_left (haug.comp continuous_right))

end FibreProduct

/-! ### The geometric part `Δ[μ] = Δ × μ` and [EtTh], Proposition 2.11(i) -/

section Geometric

lemma _root_.MulEquiv.apply_mem_center_iff' {A B : Type*} [Group A] [Group B] (f : A ≃* B)
    (a : A) : f a ∈ Subgroup.center B ↔ a ∈ Subgroup.center A := by
  simp only [Subgroup.mem_center_iff]
  constructor
  · intro h g
    have := congrArg f.symm (h (f g))
    simpa using this
  · intro h g
    have := congrArg f (h (f.symm g))
    simpa using this

variable {P G μ : Type*} [Group P] [Group G] [CommGroup μ] (aug : P →* G)
  (ψ : G →* MulAut μ)

/-- `Δ[μ] = Ker(Π[μ] ↠ G)`. -/
def geom : Subgroup (μ ⋊[ψ.comp aug] P) := (aug.comp rightHom).ker

lemma mem_geom (x : μ ⋊[ψ.comp aug] P) : x ∈ geom aug ψ ↔ aug x.right = 1 := Iff.rfl

/-- **`Δ[μ] = Δ × μ`** ([EtTh], Def. 2.10). -/
def geomEquiv : geom aug ψ ≃* aug.ker × μ where
  toFun x := (⟨(x : μ ⋊[ψ.comp aug] P).right, x.2⟩, (x : μ ⋊[ψ.comp aug] P).left)
  invFun y := ⟨⟨y.2, y.1⟩, y.1.2⟩
  left_inv x := rfl
  right_inv y := rfl
  map_mul' x y := by
    obtain ⟨⟨m, p⟩, hx⟩ := x
    obtain ⟨⟨n, q⟩, hy⟩ := y
    have hp : aug p = 1 := hx
    ext
    · rfl
    · change m * (ψ (aug p)) n = m * n
      rw [hp, map_one, MulAut.one_apply]

/-- **[EtTh], Proposition 2.11(i)**: if `Δ = Ker(Π ↠ G)` is center-free (e.g. temp-slim,
`TempSlim.center_eq_bot`), the kernel of `Δ[μ] ↠ Δ` is the center of `Δ[μ]`. -/
theorem mem_center_geom_iff (hΔ : Subgroup.center aug.ker = ⊥) (x : geom aug ψ) :
    x ∈ Subgroup.center (geom aug ψ) ↔ (x : μ ⋊[ψ.comp aug] P).right = 1 := by
  rw [← (geomEquiv aug ψ).apply_mem_center_iff' x]
  constructor
  · intro hx
    have h1 : (⟨(x : μ ⋊[ψ.comp aug] P).right, x.2⟩ : aug.ker) ∈ Subgroup.center aug.ker := by
      rw [Subgroup.mem_center_iff] at hx ⊢
      intro g
      have := congrArg Prod.fst (hx (g, 1))
      exact this
    rw [hΔ, Subgroup.mem_bot] at h1
    exact congrArg Subtype.val h1
  · intro hx
    rw [Subgroup.mem_center_iff]
    rintro ⟨g, n⟩
    ext
    · change (g : P) * (x : μ ⋊[ψ.comp aug] P).right = (x : μ ⋊[ψ.comp aug] P).right * g
      rw [hx, mul_one, one_mul]
    · exact mul_comm _ _

variable {P' G' μ' : Type*} [Group P'] [Group G'] [CommGroup μ'] (aug' : P' →* G')
  (ψ' : G' →* MulAut μ')

/-- **[EtTh], Proposition 2.11(i)**, consequence: any isomorphism `Δ_α[μ] ≅ Δ_β[μ]` (of groups;
a fortiori of topological groups) is compatible with the natural surjections `Δ_□[μ] ↠ Δ_□`:
it maps the kernel onto the kernel. -/
theorem geom_right_eq_one_iff_of_equiv (hΔ : Subgroup.center aug.ker = ⊥)
    (hΔ' : Subgroup.center aug'.ker = ⊥) (e : geom aug ψ ≃* geom aug' ψ') (x : geom aug ψ) :
    ((e x : geom aug' ψ') : μ' ⋊[ψ'.comp aug'] P').right = 1 ↔
      (x : μ ⋊[ψ.comp aug] P).right = 1 := by
  rw [← mem_center_geom_iff aug' ψ' hΔ', ← mem_center_geom_iff aug ψ hΔ,
    MulEquiv.apply_mem_center_iff']

end Geometric

end Envelope

end Iut.EtaleTheta
