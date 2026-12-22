/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.NonArch

/-!
# `Ism(G)` and its action on the log-shells of `D^⊢`-prime-strips (MR30 Phase I, WP-A1)

IUT II, Example 1.8 (iv); IUT III, Proposition 1.2 (vi), Theorem 3.11 (i), (Ind2):

> "`Ism(G)` for the compact topological group of `G`-isometries of `O^{×μ}(G)`, i.e.,
> `G`-equivariant automorphisms of the ind-topological module `O^{×μ}(G)` that, for each open
> subgroup `H ⊆ G`, preserve the 'lattice' in `O^{×μ}(G)^H` determined by the image of
> `O^×(G)^H`".

Everything here is built from the compact topological group `G` alone, so it is functorial in
isomorphisms of topological groups and can be read on any category `X ≃ B(G)⁰` (`Frame.lean`):

* `OxMuG G = O^{×μ}(G)`: the quotient by its torsion of `O^×_{k̄}(G) = unitsBar G`, the colimit of
  the reconstructed `O^×(U)` along the transfer ([AbsTopIII], Proposition 5.8 (i), (ii);
  `Reconstruction/Local/UnitsColimit.lean`); `oxMuMap ψ` for `ψ : G ≃ₜ* G'` (functorial), the
  `G`-action `oxMuMap (conjCont g)`;
* `latticeG G i`: the image of `O^×(U_i)` in `O^{×μ}(G)` (the lattice of the open subgroup `U_i`),
  transported by `oxMuMap` (`oxMuMap_mem_latticeG_iff`);
* **`IsmG G`**: the `G`-equivariant automorphisms of `O^{×μ}(G)` preserving all the lattices;
  `ismMap σ` (conjugation by `oxMuMap σ`) preserves it (`ismMap_mem`);
* **`monoShell' G`**: the log-shell `(p*)⁻¹ ⊗ O^×(G) ⊆ ℚ ⊗ O^{×μ}(G)` (the `G`-invariant part of
  `k∼(G)`, [AbsTopIII], Definition 5.4 (iii)), with the action of `Aut(G)` (`logShellAct'`; inner
  automorphisms act trivially) and of `IsmG G` (a `MulAction`; `ismQ G` is its image in the
  permutations, stable under `Aut(G)`: `ismQ_autStable`).

On `D^⊢`-prime-strips (`v ∈ V^non`):

* `LogShellV' X`, `logShellFunctor' D : DVdashStrip D ⥤ Type`: the log-shells
  `𝓘(†D^⊢_v) ⊆ k∼(†D^⊢_v)`, as in `NonArch.lean`;
* **`IsmOn X`**: the subgroup of permutations of `LogShellV' X` that are an element of `Ism(G_v)`
  read through an identification `X ≌ B(G_v)⁰` (`Shell.localSubgroup`). It does not depend on the
  identification (`Shell.IsLocal.exists_at`: proved from [Mzk2], Proposition 3.2 for the profinite
  `G_v` and `ismQ_autStable`), and it is **natural** in isomorphisms of `D^⊢`-strips
  (`IsmOn.permCongr_mem`). This is the `Ism`-indeterminacy of (Ind2) at `v`, as a group acting on
  the log-shell of each `D^⊢`-strip.
* `mem_IsmOn_iff`: read through any identification `X ≌ B(G_v)⁰` (e.g. the identity at the
  tautological strip), it is exactly the action of `IsmG G_v` on `monoShell' G_v`.

**Comparisons (done elsewhere).** The comparison of `IsmG G_v` with the field-theoretic
`Reconstruction.Ism` is `mem_IsmG_iff_Ism` in `Kummer.lean`, and with `PrimeStrip.IsmV D v` it is
`mem_Ism_iff_IsmR` in `IsmCompare.lean`; that of `monoShell' G_v` with `ι(𝓘_{K_v})` is
`image_monoShell'` / `range_kummerTaut'` in `Kummer.lean`. **Not done here.** The composite
`IsmG G_v ≅ IsmV D v` as a single theorem (both steps are proved), and the comparison of
`monoShell' G` with `monoLogShell G` (`NonArch.lean`).
The continuity condition on `Ism` is not imposed (as in
`PrimeStrip.Ism`), so `IsmG` is a priori larger than IUT's `Ism(G)`.
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip
open scoped TensorProduct

/-! ### `O^{×μ}(G)` -/

section OxMu

variable {G G' G'' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']
  [Group G''] [TopologicalSpace G''] [IsTopologicalGroup G''] [CompactSpace G'']

variable (G) in
/-- **`O^{×μ}(G)`**: `O^×_{k̄}(G)` (`unitsBar G`, constructed from `G` alone) modulo its torsion
(IUT II, Definition 4.9 (i), Example 1.8 (iv)). -/
abbrev OxMuG : Type := unitsBar G ⧸ CommGroup.torsion (unitsBar G)

/-! Instances at the generic `G` (so that they are found quickly at concrete groups such as
`G_v`, where the search through the direct limit is expensive). -/

instance (priority := high) instCommGroupAbBar : CommGroup (AbBar G) := inferInstance

instance (priority := high) instCommGroupUnitsBar : CommGroup (unitsBar G) := inferInstance

instance (priority := high) instCommGroupOxMuG : CommGroup (OxMuG G) := inferInstance

instance (priority := high) instNormalTorsionUnitsBar :
    (CommGroup.torsion (unitsBar G)).Normal := inferInstance

instance (priority := high) instAddCommGroupAdditiveOxMuG : AddCommGroup (Additive (OxMuG G)) :=
  inferInstance

/-- `O^×_{k̄}(ψ)`. -/
def unitsBarMap (ψ : G ≃ₜ* G') : unitsBar G ≃* unitsBar G' :=
  ((barEquiv ψ).subgroupMap (unitsBar G)).trans (MulEquiv.subgroupCongr (map_unitsBar ψ))

theorem coe_unitsBarMap (ψ : G ≃ₜ* G') (z : unitsBar G) :
    ((unitsBarMap ψ z : unitsBar G') : AbBar G') = barMap ψ z := rfl

/-- **`O^{×μ}(ψ)`**, for an isomorphism of topological groups `ψ`. -/
def oxMuMap (ψ : G ≃ₜ* G') : OxMuG G ≃* OxMuG G' :=
  LogLink.torsionQuotCongr (unitsBarMap ψ)

theorem oxMuMap_mk (ψ : G ≃ₜ* G') (z : unitsBar G) :
    oxMuMap ψ (QuotientGroup.mk z) = QuotientGroup.mk (unitsBarMap ψ z) :=
  QuotientGroup.congr_mk _ _ _ (LogLink.map_torsion_eq _) z

theorem oxMuMap_trans (ψ : G ≃ₜ* G') (χ : G' ≃ₜ* G'') (a : OxMuG G) :
    oxMuMap (ψ.trans χ) a = oxMuMap χ (oxMuMap ψ a) := by
  induction a using QuotientGroup.induction_on with
  | H z =>
    rw [oxMuMap_mk, oxMuMap_mk, oxMuMap_mk]
    congr 1
    apply Subtype.ext
    rw [coe_unitsBarMap, coe_unitsBarMap, coe_unitsBarMap, barMap_trans, MonoidHom.comp_apply]

theorem oxMuMap_refl (a : OxMuG G) : oxMuMap (ContinuousMulEquiv.refl G) a = a := by
  induction a using QuotientGroup.induction_on with
  | H z =>
    rw [oxMuMap_mk]
    congr 1
    apply Subtype.ext
    rw [coe_unitsBarMap, barMap_refl, MonoidHom.id_apply]

theorem oxMuMap_symm_apply (ψ : G ≃ₜ* G') (a : OxMuG G) : oxMuMap ψ.symm (oxMuMap ψ a) = a := by
  rw [← oxMuMap_trans]
  have : ψ.trans ψ.symm = ContinuousMulEquiv.refl G := by ext; simp
  rw [this, oxMuMap_refl]

theorem oxMuMap_apply_symm (ψ : G ≃ₜ* G') (a : OxMuG G') : oxMuMap ψ (oxMuMap ψ.symm a) = a := by
  rw [← oxMuMap_trans]
  have : ψ.symm.trans ψ = ContinuousMulEquiv.refl G' := by ext; simp
  rw [this, oxMuMap_refl]

theorem oxMuMap_symm (ψ : G ≃ₜ* G') (a : OxMuG G') : (oxMuMap ψ).symm a = oxMuMap ψ.symm a := by
  rw [MulEquiv.symm_apply_eq, oxMuMap_apply_symm]

/-- **`O^{×μ}(ψ)` is equivariant**: `ψ ∘ g = ψ(g) ∘ ψ` for the `G`-action `oxMuMap (conjCont g)`. -/
theorem oxMuMap_conj (ψ : G ≃ₜ* G') (g : G) (a : OxMuG G) :
    oxMuMap ψ (oxMuMap (conjCont g) a) = oxMuMap (conjCont (ψ g)) (oxMuMap ψ a) := by
  have h : (conjCont g).trans ψ = ψ.trans (conjCont (ψ g)) := by
    ext x
    change ψ (conjCont g x) = conjCont (ψ g) (ψ x)
    rw [conjCont_apply, conjCont_apply, map_mul, map_mul, map_inv]
  rw [← oxMuMap_trans, ← oxMuMap_trans, h]

/-! ### Lattices -/

variable (G) in
/-- The index of the open subgroup `G` itself. -/
def topIdx : OpenIdx G := OrderDual.toDual ⊤

omit [IsTopologicalGroup G] [CompactSpace G] in
theorem mem_sg_topIdx (g : G) : g ∈ sg (topIdx G) := OpenSubgroup.mem_top g

theorem idxMap_symm_idxMap (ψ : G ≃ₜ* G') (i : OpenIdx G) : idxMap ψ.symm (idxMap ψ i) = i :=
  OpenSubgroup.ext fun x => by
    change x ∈ sg (idxMap ψ.symm (idxMap ψ i)) ↔ x ∈ sg i
    change ψ.symm (ψ x) ∈ sg i ↔ x ∈ sg i
    rw [ContinuousMulEquiv.symm_apply_apply]

theorem idxMap_idxMap_symm (ψ : G ≃ₜ* G') (i : OpenIdx G') : idxMap ψ (idxMap ψ.symm i) = i :=
  OpenSubgroup.ext fun x => by
    change x ∈ sg (idxMap ψ (idxMap ψ.symm i)) ↔ x ∈ sg i
    change ψ (ψ.symm x) ∈ sg i ↔ x ∈ sg i
    rw [ContinuousMulEquiv.apply_symm_apply]

theorem idxMap_topIdx (ψ : G ≃ₜ* G') : idxMap ψ (topIdx G) = topIdx G' :=
  OpenSubgroup.ext fun x => by
    change x ∈ sg (idxMap ψ (topIdx G)) ↔ x ∈ sg (topIdx G')
    rw [sg_idxMap, Subgroup.mem_comap]
    exact ⟨fun _ => mem_sg_topIdx x, fun _ => mem_sg_topIdx _⟩

variable (G) in
/-- **The lattice of an open subgroup `U_i`**: the image of `O^×(U_i)` in `O^{×μ}(G)`. -/
def latticeG (i : OpenIdx G) : Set (OxMuG G) :=
  {a | ∃ z : unitsBar G, (z : AbBar G) ∈ (abUnits (sg i)).map (toBar G i) ∧
    QuotientGroup.mk z = a}

theorem oxMuMap_mem_latticeG (ψ : G ≃ₜ* G') (i : OpenIdx G) {a : OxMuG G}
    (ha : a ∈ latticeG G i) : oxMuMap ψ a ∈ latticeG G' (idxMap ψ i) := by
  obtain ⟨z, hz, rfl⟩ := ha
  refine ⟨unitsBarMap ψ z, ?_, (oxMuMap_mk ψ z).symm⟩
  rw [coe_unitsBarMap, ← map_toBar_abUnits ψ i]
  exact Subgroup.mem_map_of_mem _ hz

/-- **The lattices are group-theoretic.** -/
theorem oxMuMap_mem_latticeG_iff (ψ : G ≃ₜ* G') (i : OpenIdx G) (a : OxMuG G) :
    oxMuMap ψ a ∈ latticeG G' (idxMap ψ i) ↔ a ∈ latticeG G i := by
  refine ⟨fun h => ?_, oxMuMap_mem_latticeG ψ i⟩
  have := oxMuMap_mem_latticeG ψ.symm _ h
  rwa [oxMuMap_symm_apply, idxMap_symm_idxMap] at this

/-- **Inner automorphisms act trivially on the lattice of `G`** (it lies in the `G`-invariants,
`barConj_toBar_of_mem`). -/
theorem oxMuMap_inner_of_mem (σ : G ≃ₜ* G) (γ : G) (hσ : ∀ g, σ g = γ * g * γ⁻¹) {a : OxMuG G}
    (ha : a ∈ latticeG G (topIdx G)) : oxMuMap σ a = a := by
  obtain ⟨z, hz, rfl⟩ := ha
  obtain ⟨y, -, hy⟩ := Subgroup.mem_map.1 hz
  have hσ' : σ = conjCont γ := by
    ext g
    exact hσ g
  rw [oxMuMap_mk]
  congr 1
  apply Subtype.ext
  rw [coe_unitsBarMap, ← hy, hσ']
  exact barConj_toBar_of_mem (mem_sg_topIdx γ) y

/-! ### `Ism(G)` -/

variable (G) in
/-- **`Ism(G)`** (IUT II, Example 1.8 (iv)), constructed from `G`: the `G`-equivariant
automorphisms of `O^{×μ}(G)` preserving the lattices of all open subgroups (continuity not
imposed). -/
def IsmG : Subgroup (OxMuG G ≃* OxMuG G) where
  carrier := {β | (∀ (g : G) a, β (oxMuMap (conjCont g) a) = oxMuMap (conjCont g) (β a)) ∧
    ∀ (i : OpenIdx G) a, a ∈ latticeG G i ↔ β a ∈ latticeG G i}
  mul_mem' {f g} hf hg :=
    ⟨fun σ x => by
      change f (g (oxMuMap (conjCont σ) x)) = oxMuMap (conjCont σ) (f (g x))
      rw [hg.1, hf.1],
    fun i x => (hg.2 i x).trans (hf.2 i (g x))⟩
  one_mem' := ⟨fun _ _ => rfl, fun _ _ => Iff.rfl⟩
  inv_mem' {f} hf :=
    ⟨fun σ x => by
      apply f.injective
      change f (f.symm (oxMuMap (conjCont σ) x)) = f (oxMuMap (conjCont σ) (f.symm x))
      rw [hf.1, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply],
    fun i x => by
      have := hf.2 i (f.symm x)
      rw [MulEquiv.apply_symm_apply] at this
      exact this.symm⟩

theorem mem_IsmG {β : OxMuG G ≃* OxMuG G} : β ∈ IsmG G ↔
    (∀ (g : G) a, β (oxMuMap (conjCont g) a) = oxMuMap (conjCont g) (β a)) ∧
      ∀ (i : OpenIdx G) a, a ∈ latticeG G i ↔ β a ∈ latticeG G i := Iff.rfl

/-- The transport of `β` along an automorphism `σ` of `G`: `σ ∘ β ∘ σ⁻¹`. -/
def ismMap (σ : G ≃ₜ* G) (β : OxMuG G ≃* OxMuG G) : OxMuG G ≃* OxMuG G :=
  (oxMuMap σ).symm.trans (β.trans (oxMuMap σ))

theorem ismMap_apply (σ : G ≃ₜ* G) (β : OxMuG G ≃* OxMuG G) (a : OxMuG G) :
    ismMap σ β a = oxMuMap σ (β (oxMuMap σ.symm a)) := by
  simp only [ismMap, MulEquiv.trans_apply, oxMuMap_symm]

/-- **`Ism(G)` is stable under the automorphisms of `G`.** -/
theorem ismMap_mem (σ : G ≃ₜ* G) {β : OxMuG G ≃* OxMuG G} (hβ : β ∈ IsmG G) :
    ismMap σ β ∈ IsmG G := by
  refine ⟨fun g a => ?_, fun i a => ?_⟩
  · rw [ismMap_apply, ismMap_apply, oxMuMap_conj σ.symm, (mem_IsmG.1 hβ).1, oxMuMap_conj σ,
      ContinuousMulEquiv.apply_symm_apply]
  · rw [ismMap_apply, ← oxMuMap_mem_latticeG_iff σ.symm i a,
      (mem_IsmG.1 hβ).2 (idxMap σ.symm i) (oxMuMap σ.symm a),
      ← oxMuMap_mem_latticeG_iff σ (idxMap σ.symm i) (β (oxMuMap σ.symm a)),
      idxMap_idxMap_symm]

/-! ### The log-shell `(p*)⁻¹ ⊗ O^×(G) ⊆ ℚ ⊗ O^{×μ}(G)` -/

variable (G) in
/-- `ℚ ⊗ O^{×μ}(G)` (the `k∼(G)` of [AbsTopIII], Definition 3.1, 5.4). -/
abbrev KTildeG : Type := ℚ ⊗[ℤ] Additive (OxMuG G)

/-- `ℚ ⊗ O^{×μ}(ψ)`. -/
def tildeMap (ψ : G ≃ₜ* G') : KTildeG G ≃ₗ[ℤ] KTildeG G' :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (oxMuMap ψ).toAdditive.toIntLinearEquiv

theorem tildeMap_tmul (ψ : G ≃ₜ* G') (c : ℚ) (a : OxMuG G) :
    tildeMap ψ (c ⊗ₜ Additive.ofMul a) = c ⊗ₜ Additive.ofMul (oxMuMap ψ a) := rfl

theorem tildeMap_refl (x : KTildeG G) : tildeMap (ContinuousMulEquiv.refl G) x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    change c ⊗ₜ Additive.ofMul (oxMuMap (ContinuousMulEquiv.refl G) a.toMul) = _
    rw [oxMuMap_refl]
    rfl
  | add x y hx hy => rw [map_add, hx, hy]

theorem tildeMap_trans (ψ : G ≃ₜ* G') (χ : G' ≃ₜ* G'') (x : KTildeG G) :
    tildeMap (ψ.trans χ) x = tildeMap χ (tildeMap ψ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    change c ⊗ₜ Additive.ofMul (oxMuMap (ψ.trans χ) a.toMul) =
      c ⊗ₜ Additive.ofMul (oxMuMap χ (oxMuMap ψ a.toMul))
    rw [oxMuMap_trans]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- `ℚ ⊗ β` for an automorphism `β` of `O^{×μ}(G)`. -/
def ismTildeG (β : OxMuG G ≃* OxMuG G) : KTildeG G ≃ₗ[ℤ] KTildeG G :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) β.toAdditive.toIntLinearEquiv

theorem ismTildeG_tmul (β : OxMuG G ≃* OxMuG G) (c : ℚ) (a : OxMuG G) :
    ismTildeG β (c ⊗ₜ Additive.ofMul a) = c ⊗ₜ Additive.ofMul (β a) := rfl

theorem ismTildeG_one (x : KTildeG G) : ismTildeG 1 x = x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a => rfl
  | add x y hx hy => rw [map_add, hx, hy]

theorem ismTildeG_mul (β β' : OxMuG G ≃* OxMuG G) (x : KTildeG G) :
    ismTildeG (β * β') x = ismTildeG β (ismTildeG β' x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a => rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

theorem tildeMap_ismTildeG (σ : G ≃ₜ* G) (β : OxMuG G ≃* OxMuG G) (x : KTildeG G) :
    tildeMap σ (ismTildeG β (tildeMap σ.symm x)) = ismTildeG (ismMap σ β) x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    change c ⊗ₜ Additive.ofMul (oxMuMap σ (β (oxMuMap σ.symm a.toMul))) =
      c ⊗ₜ Additive.ofMul (ismMap σ β a.toMul)
    rw [ismMap_apply]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable (G) in
/-- **The log-shell `𝓘(G) = (p*)⁻¹ ⊗ O^×(G) ⊆ ℚ ⊗ O^{×μ}(G)`** ([AbsTopIII], Definition 5.4 (iii);
`p* = recPStar G`), constructed from `G` alone. -/
def monoShell' : Set (KTildeG G) :=
  {x | ∃ a ∈ latticeG G (topIdx G), x = ((recPStar G : ℚ)⁻¹) ⊗ₜ Additive.ofMul a}

theorem tildeMap_mem_monoShell' (σ : G ≃ₜ* G) {x : KTildeG G} (hx : x ∈ monoShell' G) :
    tildeMap σ x ∈ monoShell' G := by
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨oxMuMap σ a, ?_, tildeMap_tmul _ _ _⟩
  have := oxMuMap_mem_latticeG σ _ ha
  rwa [idxMap_topIdx] at this

variable (G) in
/-- **The action of `Aut(G)` on `𝓘(G) ⊆ k∼(G)`.** -/
def logShellAct' : AutAction G (monoShell' G) where
  act σ x := ⟨tildeMap σ x, tildeMap_mem_monoShell' σ x.2⟩
  act_refl _ := Subtype.ext (tildeMap_refl _)
  act_trans σ τ _ := Subtype.ext (tildeMap_trans σ τ _)

/-- **Inner automorphisms act trivially on `𝓘(G)`.** -/
theorem logShellAct'_innerTrivial : (logShellAct' G).InnerTrivial := by
  intro σ γ hσ x
  apply Subtype.ext
  obtain ⟨a, ha, hx⟩ := x.2
  change tildeMap σ (x : KTildeG G) = x
  rw [hx, tildeMap_tmul, oxMuMap_inner_of_mem σ γ hσ ha]

theorem ismTildeG_mem_monoShell' (β : IsmG G) {x : KTildeG G} (hx : x ∈ monoShell' G) :
    ismTildeG (β : OxMuG G ≃* OxMuG G) x ∈ monoShell' G := by
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨(β : OxMuG G ≃* OxMuG G) a, ((mem_IsmG.1 β.2).2 _ a).1 ha, ismTildeG_tmul _ _ _⟩

/-- **`Ism(G)` acts on `𝓘(G)`** (IUT III, Proposition 1.2 (vi)). -/
instance : MulAction (IsmG G) (monoShell' G) where
  smul β x := ⟨ismTildeG (β : OxMuG G ≃* OxMuG G) x, ismTildeG_mem_monoShell' β x.2⟩
  one_smul _ := Subtype.ext (ismTildeG_one _)
  mul_smul _ _ _ := Subtype.ext (ismTildeG_mul _ _ _)

theorem coe_ism_smul (β : IsmG G) (x : monoShell' G) :
    ((β • x : monoShell' G) : KTildeG G) = ismTildeG (β : OxMuG G ≃* OxMuG G) x := rfl

/-- The action of `β ∈ Ism(G)` on `𝓘(G)` (as a named function). -/
def ismSmul (β : IsmG G) (x : monoShell' G) : monoShell' G := β • x

variable (G) in
/-- The image of `Ism(G)` in the permutations of `𝓘(G)`. -/
def ismQ : Subgroup (Equiv.Perm (monoShell' G)) :=
  (MulAction.toPermHom (IsmG G) (monoShell' G)).range

/-- **The image of `Ism(G)` is stable under `Aut(G)`.** -/
theorem ismQ_autStable : Shell.AutStable (A := logShellAct' G) (ismQ G) := by
  intro σ q hq
  obtain ⟨β, rfl⟩ := MonoidHom.mem_range.1 hq
  refine MonoidHom.mem_range.2 ⟨⟨ismMap σ β, ismMap_mem σ β.2⟩, ?_⟩
  refine Equiv.ext fun x => Subtype.ext ?_
  change ismTildeG (ismMap σ β) (x : KTildeG G) =
    tildeMap σ (ismTildeG (β : OxMuG G ≃* OxMuG G) (tildeMap σ.symm x))
  exact (tildeMap_ismTildeG σ β x).symm

/-- **The local permutations for `Ism(G)`, read through an identification `e`.** -/
theorem mem_localSubgroup_ismQ_iff {X : Type} [Category.{0} X] (hne : Nonempty (X ≌ OrbitObj G))
    (hr : OrbitEquivRecon G G) (e : X ≌ OrbitObj G)
    {φ : Equiv.Perm (Shell (logShellAct' G) X)} :
    φ ∈ Shell.localSubgroup hne hr (ismQ G) ismQ_autStable ↔
      ∃ β : IsmG G, ∀ x, φ (Shell.mk e x) = Shell.mk e (ismSmul β x) := by
  rw [Shell.mem_localSubgroup]
  constructor
  · intro h
    obtain ⟨q, hq, hφ⟩ := Shell.IsLocal.exists_at hr ismQ_autStable h e
    obtain ⟨β, rfl⟩ := MonoidHom.mem_range.1 hq
    exact ⟨β, hφ⟩
  · rintro ⟨β, hβ⟩
    exact ⟨e, MulAction.toPermHom _ _ β, MonoidHom.mem_range.2 ⟨β, rfl⟩, hβ⟩

end OxMu

/-! ### On `D^⊢`-prime-strips -/

section Strip

variable {D : InitialThetaData.{0}}

/-- **The log-shell `𝓘(†D^⊢_v) ⊆ k∼(†D^⊢_v)` of a constituent** (IUT III, Proposition 1.2 (ix),
in the form of [AbsTopIII], Definition 5.4 (iii)). -/
def LogShellV' {v : Vnon D} (X : DVdashComp D v) : Type :=
  Shell (logShellAct' (Gv D v)) X.C

variable (D) in
/-- **The log-shells `𝓘(P_v) ⊆ k∼(P_v)` of a `D^⊢`-prime-strip at `V^non`**, as a functor on the
groupoid of `D^⊢`-prime-strips. -/
def logShellFunctor' : DVdashStrip D ⥤ Type :=
  stripFunctor D fun v => logShellAct' (Gv D v)

theorem logShellFunctor'_obj (P : DVdashStrip D) :
    (logShellFunctor' D).obj P = ∀ v : Vnon D, LogShellV' (P.non.comp v) := rfl

/-- **The `Ism`-indeterminacy at `†D^⊢_v`** (IUT III, Proposition 1.2 (vi), Theorem 3.11 (i),
(Ind2)): the permutations of `𝓘(†D^⊢_v)` that are an element of `Ism(G_v)` read through an
identification `†D^⊢_v ≌ B(G_v)⁰` (any one: `Shell.IsLocal.exists_at`). -/
def IsmOn {v : Vnon D} (X : DVdashComp D v) : Subgroup (Equiv.Perm (LogShellV' X)) :=
  Shell.localSubgroup X.equiv_model orbitEquivRecon_of_profinite (ismQ (Gv D v)) ismQ_autStable

/-- **Naturality of the `Ism`-indeterminacy**: an isomorphism `†D^⊢_v ⥲ ‡D^⊢_v` (IUT I, §0)
conjugates `IsmOn †D^⊢_v` into `IsmOn ‡D^⊢_v`. -/
theorem IsmOn.permCongr_mem {v : Vnon D} {X Y : DVdashComp D v} (c : CatIsom X.C Y.C)
    {φ : Equiv.Perm (LogShellV' X)} (hφ : φ ∈ IsmOn X) :
    (Shell.mapEquivOfClass c).permCongr φ ∈ IsmOn Y :=
  Shell.IsLocal.permCongr hφ c

/-- **The `Ism`-indeterminacy read through any identification** `e : †D^⊢_v ≌ B(G_v)⁰`: it is
the action of `Ism(G_v)` on `𝓘(G_v)` transported by `e` (for the tautological strip and `e` the
identity, this is the action of `IsmG G_v` on `monoShell' G_v`). -/
theorem mem_IsmOn_iff {v : Vnon D} {X : DVdashComp D v} (e : X.C ≌ OrbitObj (Gv D v))
    {φ : Equiv.Perm (LogShellV' X)} :
    φ ∈ IsmOn X ↔ ∃ β : IsmG (Gv D v), ∀ x, φ (Shell.mk e x) = Shell.mk e (ismSmul β x) :=
  mem_localSubgroup_ismQ_iff X.equiv_model orbitEquivRecon_of_profinite e

/-- The `Ism`-indeterminacy at every place, for a `D^⊢`-prime-strip `P` (the factor of the
(Ind2)-group acting on the log-shells of `P` at `V^non`). -/
def IsmStrip (P : DVdashStrip D) : Type :=
  ∀ v : Vnon D, IsmOn (P.non.comp v)

instance (P : DVdashStrip D) : Group (IsmStrip P) :=
  inferInstanceAs (Group (∀ v : Vnon D, IsmOn (P.non.comp v)))

instance (P : DVdashStrip D) : MulAction (IsmStrip P) ((logShellFunctor' D).obj P) where
  smul β s v := (β v : Equiv.Perm (LogShellV' (P.non.comp v))) (s v)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-! ### The tautological strip -/

variable (v : Vnon D)

/-- **At the tautological strip, `𝓘(D^⊢_v) ⊆ k∼(D^⊢_v)` is the group-theoretic `𝓘(G_v)`.** -/
def tautEquiv' :
    monoShell' (Gv D v) ≃ LogShellV' ((DVdashStrip.ofThetaData D).non.comp v) :=
  Shell.modelEquiv (A := logShellAct' (Gv D v)) orbitEquivRecon_of_profinite
    hasONSBasis_of_profinite Theater.isONSComplete_of_compact logShellAct'_innerTrivial

theorem tautEquiv'_apply (x : monoShell' (Gv D v)) :
    tautEquiv' v x = Shell.mk CategoryTheory.Equivalence.refl x := rfl

end Strip

end Iut.Multiradial.LogShell
