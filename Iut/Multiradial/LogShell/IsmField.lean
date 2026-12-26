/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.Kummer
import Iut.Multiradial.LogShell.KummerAction

/-!
# `Ism(G)` acting on `k` through the Kummer identification (MR30 WP-RAW3)

IUT II, Example 1.8 (iv); IUT III, Proposition 1.2 (vi), Theorem 3.11 (i), (Ind2). The library
has two group-theoretic incarnations of `𝒪^×(G) ⊗ ℚ` for a topological group `G`:

* `unitsQ G = ℚ ⊗ 𝒪^×(G)` (`Reconstruction/Local/MonoAnalytic.lean`), `𝒪^×(G) = abUnits G` the
  image of the reconstructed inertia in `G^ab`. Through `monoLogEquiv ψ : unitsQ G ≅ k` (for
  `ψ : G ≃ₜ* Gal(Ω/k)`) it is the factor `k` of the tensor packets, and `Aut(G)` acts on `k`
  through it (`kummerAct`, `LogShell/KummerAction.lean`);
* `KTildeG G = ℚ ⊗ O^{×μ}(G)` (`LogShell/Ism.lean`), `O^{×μ}(G)` the colimit `unitsBar G` along
  the transfer modulo torsion. `Ism(G)` (`IsmG G`) is defined on `O^{×μ}(G)`, and the
  (Ind2)-group of the raw output (`IsmOn`, `LogShell/Packet.lean`) acts on the log-shell
  `monoShell' G ⊆ KTildeG G`.

This file compares them. **`unitsQToTilde G : unitsQ G → KTildeG G`** is `ℚ ⊗ (𝒪^×(G) → O^{×μ}(G))`,
where `𝒪^×(G) → O^{×μ}(G)` is the canonical map into the colimit at the open subgroup `G` itself
(`unitsToOxMu`). It is built from `G` alone and is natural in isomorphisms of topological groups
(`unitsQToTilde_natural`); it maps the log-shell `monoLogShell G` onto `monoShell' G`
(`image_unitsQToTilde_monoLogShell`). **Injectivity** (`unitsQToTilde_injective`) is proved for
`G ≅ Gal(Ω/k)`: the kernel of `𝒪_k^× → 𝒪_Ω^×/μ` is torsion (local class field theory, through
`unitsBarEquiv`), and `ℚ ⊗ -` kills exactly the torsion.

With these, every `β ∈ Ism(G)` acts on `unitsQ G` (`ismUnitsQ`: `β` preserves the image of
`unitsQToTilde`, which is the `ℚ`-span of the lattice of `G`), hence on `k` (`ismKummer`, and
`ℚ_p`-linearly `ismKummerLin`). Proved:

* `ismKummer_mem_logShell_iff`: the action preserves the log-shell `𝓘_k` (IUT III,
  Proposition 1.2 (vi));
* `ismKummer_conj`: equivariance, `σ ∘ β ∘ σ⁻¹ = ismMap σ β` on `k` for `σ ∈ Aut(G)` acting by
  `kummerAct` (the compatibility needed to act on contracted products over `Aut(G)`);
* `ismKummer_mul`, `ismKummer_one`: it is an action;
* `ismKummer_congr`: it depends on `β` only through its action on the log-shell `monoShell' G`
  (the datum that `IsmOn` records).

**Inputs.** `G` with `ψ : G ≃ₜ* Gal(Ω/k)`; `ψ` is used for the identification with `k`
(`monoLogEquiv ψ`) and for the injectivity of `unitsQToTilde`. The comparison map itself does not
use `ψ`.
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open Iut.Reconstruction
open scoped TensorProduct Valued

/-! ### `𝒪^×(G) → O^{×μ}(G)` -/

section Group

variable {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group G'] [TopologicalSpace G'] [IsTopologicalGroup G'] [CompactSpace G']

variable (G) in
/-- `G ≅ ⊤`, the open subgroup `G` itself. -/
def topSub : G ≃ₜ* sg (topIdx G) where
  toFun g := ⟨g, mem_sg_topIdx g⟩
  invFun g := g
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_id.subtype_mk _
  continuous_invFun := continuous_subtype_val

variable (G) in
/-- **`𝒪^×(G) → 𝒪^×_{k̄}(G)`**: the canonical map into the colimit, at the open subgroup `G`. -/
def unitsToBar : abUnits G →* unitsBar G :=
  ((toBar G (topIdx G)).comp ((abUnits (sg (topIdx G))).subtype.comp
    (abUnitsEquiv (topSub G)).toMonoidHom)).codRestrict (unitsBar G) fun u =>
    (le_iSup (fun i : OpenIdx G => (abUnits (sg i)).map (toBar G i)) (topIdx G))
      (Subgroup.mem_map_of_mem _ (abUnitsEquiv (topSub G) u).2)

theorem coe_unitsToBar (u : abUnits G) :
    ((unitsToBar G u : unitsBar G) : AbBar G) =
      toBar G (topIdx G) (abUnitsEquiv (topSub G) u : AbFam G (topIdx G)) := rfl

variable (G) in
/-- **`𝒪^×(G) → O^{×μ}(G)`** (the lattice of `G`, `latticeG G (topIdx G)`, is its image,
`mem_latticeG_top_iff`). -/
def unitsToOxMu : abUnits G →* OxMuG G :=
  (QuotientGroup.mk' _).comp (unitsToBar G)

theorem unitsToOxMu_apply (u : abUnits G) :
    unitsToOxMu G u = QuotientGroup.mk (unitsToBar G u) := rfl

/-- **The lattice of `G` is the image of `𝒪^×(G)`.** -/
theorem mem_latticeG_top_iff (a : OxMuG G) :
    a ∈ latticeG G (topIdx G) ↔ ∃ u, unitsToOxMu G u = a := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyz⟩ := Subgroup.mem_map.1 hz
    refine ⟨(abUnitsEquiv (topSub G)).symm ⟨y, hy⟩, ?_⟩
    rw [unitsToOxMu_apply]
    congr 1
    apply Subtype.ext
    rw [coe_unitsToBar, MulEquiv.apply_symm_apply]
    exact hyz
  · rintro ⟨u, rfl⟩
    exact ⟨unitsToBar G u, Subgroup.mem_map_of_mem _ (abUnitsEquiv (topSub G) u).2, rfl⟩

theorem unitsToOxMu_mem_latticeG (u : abUnits G) : unitsToOxMu G u ∈ latticeG G (topIdx G) :=
  (mem_latticeG_top_iff _).2 ⟨u, rfl⟩

/-- **`𝒪^×(G) → O^{×μ}(G)` is natural** in isomorphisms of topological groups. -/
theorem unitsToOxMu_natural (ψ : G ≃ₜ* G') (u : abUnits G) :
    unitsToOxMu G' (abUnitsEquiv ψ u) = oxMuMap ψ (unitsToOxMu G u) := by
  rw [unitsToOxMu_apply, unitsToOxMu_apply, oxMuMap_mk]
  congr 1
  apply Subtype.ext
  rw [coe_unitsBarMap, coe_unitsToBar, coe_unitsToBar]
  obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective _ (u : TopologicalAbelianization G)
  have h1 : ((abUnitsEquiv (topSub G') (abUnitsEquiv ψ u) : abUnits _) :
      TopologicalAbelianization (sg (topIdx G'))) = abMk _ ⟨ψ g, mem_sg_topIdx _⟩ := by
    rw [coe_abUnitsEquiv, coe_abUnitsEquiv, ← hg]
    rfl
  have h2 : ((abUnitsEquiv (topSub G) u : abUnits _) :
      TopologicalAbelianization (sg (topIdx G))) = abMk _ ⟨g, mem_sg_topIdx _⟩ := by
    rw [coe_abUnitsEquiv, ← hg]
    rfl
  rw [h1, h2, barMap_toBar_mk]
  exact toBar_mk_eq (G := G') (i := topIdx G') (j := idxMap ψ (topIdx G))
    (by rw [idxMap_topIdx]) _ _ rfl

/-! ### `ℚ ⊗ 𝒪^×(G) → ℚ ⊗ O^{×μ}(G)` -/

variable (G) in
/-- **`unitsQ G → KTildeG G`**: `ℚ ⊗ (𝒪^×(G) → O^{×μ}(G))`. -/
def unitsQToTilde : unitsQ G →ₗ[ℤ] KTildeG G :=
  LinearMap.lTensor ℚ (unitsToOxMu G).toAdditive.toIntLinearMap

theorem unitsQToTilde_tmul (c : ℚ) (u : abUnits G) :
    unitsQToTilde G (c ⊗ₜ Additive.ofMul u) = c ⊗ₜ Additive.ofMul (unitsToOxMu G u) := rfl

/-- **Naturality**: `unitsQToTilde G' ∘ unitsQEquiv ψ = tildeMap ψ ∘ unitsQToTilde G`. -/
theorem unitsQToTilde_natural (ψ : G ≃ₜ* G') (x : unitsQ G) :
    unitsQToTilde G' (unitsQEquiv ψ x) = tildeMap ψ (unitsQToTilde G x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c u =>
    change c ⊗ₜ Additive.ofMul (unitsToOxMu G' (abUnitsEquiv ψ u.toMul)) =
      c ⊗ₜ Additive.ofMul (oxMuMap ψ (unitsToOxMu G u.toMul))
    rw [unitsToOxMu_natural]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- **The log-shell `𝓘(G) ⊆ unitsQ G` goes onto the log-shell `𝓘(G) ⊆ KTildeG G`.** -/
theorem image_unitsQToTilde_monoLogShell :
    unitsQToTilde G '' monoLogShell G = monoShell' G := by
  ext x
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
    exact ⟨_, unitsToOxMu_mem_latticeG u, unitsQToTilde_tmul _ _⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨u, rfl⟩ := (mem_latticeG_top_iff a).1 ha
    exact ⟨_, ⟨u, rfl⟩, unitsQToTilde_tmul _ _⟩

/-- `ℚ ⊗ β` is `ℚ`-linear. -/
theorem ismTildeG_smul (β : OxMuG G ≃* OxMuG G) (q : ℚ) (x : KTildeG G) :
    ismTildeG β (q • x) = q • ismTildeG β x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c a =>
    rw [TensorProduct.smul_tmul']
    change (q • c) ⊗ₜ Additive.ofMul (β a.toMul) = q • (c ⊗ₜ Additive.ofMul (β a.toMul))
    rw [TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

/-- **`Ism(G)` preserves the image of `unitsQToTilde`** (the `ℚ`-span of the lattice of `G`). -/
theorem ismTildeG_mem_range {β : OxMuG G ≃* OxMuG G} (hβ : β ∈ IsmG G) (x : unitsQ G) :
    ismTildeG β (unitsQToTilde G x) ∈ LinearMap.range (unitsQToTilde G) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c u =>
    change ismTildeG β (c ⊗ₜ Additive.ofMul (unitsToOxMu G u.toMul)) ∈ _
    rw [ismTildeG_tmul]
    obtain ⟨u', hu'⟩ := (mem_latticeG_top_iff _).1
      (((mem_IsmG.1 hβ).2 (topIdx G) _).1 (unitsToOxMu_mem_latticeG u.toMul))
    exact ⟨c ⊗ₜ Additive.ofMul u', by rw [unitsQToTilde_tmul, hu']⟩
  | add x y hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy

theorem map_range_ismTildeG (β : IsmG G) :
    (LinearMap.range (unitsQToTilde G)).map (ismTildeG (β : OxMuG G ≃* OxMuG G)).toLinearMap =
      LinearMap.range (unitsQToTilde G) := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ismTildeG_mem_range β.2 x
  · obtain ⟨x, rfl⟩ := hy
    obtain ⟨z, hz⟩ := ismTildeG_mem_range (β⁻¹).2 x
    refine ⟨unitsQToTilde G z, ⟨z, rfl⟩, ?_⟩
    change ismTildeG (β : OxMuG G ≃* OxMuG G) (unitsQToTilde G z) = _
    rw [hz, ← ismTildeG_mul]
    have : (β : OxMuG G ≃* OxMuG G) * ((β⁻¹ : IsmG G) : OxMuG G ≃* OxMuG G) = 1 := by
      rw [← Subgroup.coe_mul, mul_inv_cancel, Subgroup.coe_one]
    rw [this, ismTildeG_one]

end Group

/-! ### Injectivity for `G ≅ Gal(Ω/k)` -/

section Galois

variable (p : ℕ) [hp : Fact p.Prime]
variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] k Ω]
  [IsAlgClosed Ω] [IsGalois k Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

include hp

/-- **The kernel of `𝒪^×(G_k) → O^{×μ}(G_k)` is torsion** (`𝒪_k^× → 𝒪_Ω^×/μ`, local class field
theory: `unitsBarEquiv`, `unitsMap_injective`). -/
theorem isOfFinOrder_of_unitsToOxMu_gal {u : abUnits (Ω ≃ₐ[k] Ω)}
    (h : unitsToOxMu (Ω ≃ₐ[k] Ω) u = 1) : IsOfFinOrder u := by
  set x := abUnitsEquiv (topSub (Ω ≃ₐ[k] Ω)) u
  have h1 := congrArg (oxMuGalEquiv p k Ω) h
  rw [unitsToOxMu_apply, oxMuGalEquiv_mk, map_one] at h1
  have h2 : unitsBarEquiv p k Ω (unitsToBar _ u) = unitsMap p (topIdx _) x :=
    unitsBarEquiv_toBar (topIdx _) x
  rw [h2, QuotientGroup.eq_one_iff, CommGroup.mem_torsion] at h1
  have h3 : IsOfFinOrder x := (unitsMap_injective (p := p) (topIdx _)).isOfFinOrder_iff.1 h1
  exact (Function.Injective.isOfFinOrder_iff (f := (abUnitsEquiv (topSub (Ω ≃ₐ[k] Ω))).toMonoidHom)
    (abUnitsEquiv (topSub (Ω ≃ₐ[k] Ω))).injective).1 h3

/-- **The kernel of `𝒪^×(G) → O^{×μ}(G)` is torsion**, for `G ≅ Gal(Ω/k)`. -/
theorem isOfFinOrder_of_unitsToOxMu (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) {u : abUnits G}
    (h : unitsToOxMu G u = 1) : IsOfFinOrder u := by
  have h' : unitsToOxMu (Ω ≃ₐ[k] Ω) (abUnitsEquiv ψ u) = 1 := by
    rw [unitsToOxMu_natural, h, map_one]
  exact (Function.Injective.isOfFinOrder_iff (f := (abUnitsEquiv ψ).toMonoidHom)
    (abUnitsEquiv ψ).injective).1 (isOfFinOrder_of_unitsToOxMu_gal p h')

/-- **`unitsQToTilde` is injective**, for `G ≅ Gal(Ω/k)` (`ℚ ⊗ -` of a map with torsion kernel). -/
theorem unitsQToTilde_injective (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) :
    Function.Injective (unitsQToTilde G) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  haveI := IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
    (M := Additive (abUnits G))
  haveI := IsLocalization.tensorProduct_isLocalizedModule (nonZeroDivisors ℤ) ℚ
    (M := Additive (OxMuG G))
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ (Additive (abUnits G)) 1) x
  simp only [TensorProduct.mk_apply] at hs
  have h1 : (1 : ℚ) ⊗ₜ[ℤ] Additive.ofMul (unitsToOxMu G a.toMul) = 0 := by
    rw [← unitsQToTilde_tmul]
    change unitsQToTilde G ((1 : ℚ) ⊗ₜ[ℤ] a) = 0
    rw [← hs, Submonoid.smul_def, map_zsmul, hx, smul_zero]
  obtain ⟨r, hr⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ)
    (TensorProduct.mk ℤ ℚ (Additive (OxMuG G)) 1)).1 h1
  have hr' : unitsToOxMu G (a.toMul ^ (r : ℤ)) = 1 := by
    rw [map_zpow]
    exact congrArg Additive.toMul hr
  obtain ⟨n, hn, hpow⟩ := (isOfFinOrder_of_unitsToOxMu p ψ hr').exists_pow_eq_one
  have hz : ((n : ℤ) * r * s) • x = 0 := by
    have ha : ((n : ℤ) * r) • a = 0 := by
      change Additive.ofMul (a.toMul ^ ((n : ℤ) * r)) = 0
      rw [mul_comm, zpow_mul, zpow_natCast, hpow]
      rfl
    rw [mul_smul, ← Submonoid.smul_def, hs, ← TensorProduct.tmul_smul, ha,
      TensorProduct.tmul_zero]
  have hne : ((n : ℤ) * r * s : ℤ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Int.natCast_ne_zero.2 hn.ne') (nonZeroDivisors.coe_ne_zero r))
      (nonZeroDivisors.coe_ne_zero s)
  have hq : (((n : ℤ) * r * s : ℤ) : ℚ) • x = 0 := by
    rw [Int.cast_smul_eq_zsmul]
    exact hz
  exact (smul_eq_zero.1 hq).resolve_left (Int.cast_ne_zero.2 hne)

end Galois

/-! ### `Ism(G)` on `unitsQ G` -/

section IsmUnitsQ

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **`β ∈ Ism(G)` acting on `unitsQ G`**: the transport of `ℚ ⊗ β` along the injective
`unitsQToTilde G`, whose image `β` preserves (`map_range_ismTildeG`). -/
def ismUnitsQ (hJ : Function.Injective (unitsQToTilde G)) (β : IsmG G) :
    unitsQ G ≃ₗ[ℤ] unitsQ G :=
  (LinearEquiv.ofInjective _ hJ).trans
    (((ismTildeG (β : OxMuG G ≃* OxMuG G)).ofSubmodules _ _ (map_range_ismTildeG β)).trans
      (LinearEquiv.ofInjective _ hJ).symm)

/-- **The defining property**: `unitsQToTilde ∘ ismUnitsQ β = (ℚ ⊗ β) ∘ unitsQToTilde`. -/
theorem unitsQToTilde_ismUnitsQ (hJ : Function.Injective (unitsQToTilde G)) (β : IsmG G)
    (x : unitsQ G) :
    unitsQToTilde G (ismUnitsQ hJ β x) =
      ismTildeG (β : OxMuG G ≃* OxMuG G) (unitsQToTilde G x) := by
  have := congrArg Subtype.val ((LinearEquiv.ofInjective _ hJ).apply_symm_apply
    ((ismTildeG (β : OxMuG G ≃* OxMuG G)).ofSubmodules _ _ (map_range_ismTildeG β)
      (LinearEquiv.ofInjective _ hJ x)))
  exact this

theorem ismUnitsQ_mul (hJ : Function.Injective (unitsQToTilde G)) (β β' : IsmG G)
    (x : unitsQ G) : ismUnitsQ hJ (β * β') x = ismUnitsQ hJ β (ismUnitsQ hJ β' x) := by
  apply hJ
  rw [unitsQToTilde_ismUnitsQ, unitsQToTilde_ismUnitsQ, unitsQToTilde_ismUnitsQ, Subgroup.coe_mul,
    ismTildeG_mul]

theorem ismUnitsQ_one (hJ : Function.Injective (unitsQToTilde G)) (x : unitsQ G) :
    ismUnitsQ hJ 1 x = x := by
  apply hJ
  rw [unitsQToTilde_ismUnitsQ, Subgroup.coe_one, ismTildeG_one]

/-- **Equivariance**: `σ ∘ β ∘ σ⁻¹ = ismMap σ β` on `unitsQ G`. -/
theorem ismUnitsQ_conj (hJ : Function.Injective (unitsQToTilde G)) (σ : G ≃ₜ* G) (β : IsmG G)
    (x : unitsQ G) :
    unitsQEquiv σ (ismUnitsQ hJ β (unitsQEquiv σ.symm x)) =
      ismUnitsQ hJ ⟨ismMap σ β, ismMap_mem σ β.2⟩ x := by
  apply hJ
  rw [unitsQToTilde_natural, unitsQToTilde_ismUnitsQ, unitsQToTilde_natural,
    unitsQToTilde_ismUnitsQ, tildeMap_ismTildeG]

theorem ismUnitsQ_mem_monoLogShell (hJ : Function.Injective (unitsQToTilde G)) (β : IsmG G)
    {x : unitsQ G} (hx : x ∈ monoLogShell G) : ismUnitsQ hJ β x ∈ monoLogShell G := by
  have h1 : unitsQToTilde G (ismUnitsQ hJ β x) ∈ monoShell' G := by
    rw [unitsQToTilde_ismUnitsQ]
    have hx' : unitsQToTilde G x ∈ monoShell' G := by
      rw [← image_unitsQToTilde_monoLogShell]
      exact ⟨x, hx, rfl⟩
    exact ismTildeG_mem_monoShell' β hx'
  rw [← image_unitsQToTilde_monoLogShell] at h1
  obtain ⟨y, hy, hyx⟩ := h1
  rwa [← hJ hyx]

theorem ismUnitsQ_mem_monoLogShell_iff (hJ : Function.Injective (unitsQToTilde G)) (β : IsmG G)
    (x : unitsQ G) : ismUnitsQ hJ β x ∈ monoLogShell G ↔ x ∈ monoLogShell G := by
  refine ⟨fun h => ?_, ismUnitsQ_mem_monoLogShell hJ β⟩
  have := ismUnitsQ_mem_monoLogShell hJ β⁻¹ h
  rwa [← ismUnitsQ_mul, inv_mul_cancel, ismUnitsQ_one] at this

/-- **`ismUnitsQ β` depends on `β` only through its action on the log-shell `monoShell' G`**
(the `ℚ`-span of the log-shell is the image of `unitsQToTilde`). -/
theorem ismUnitsQ_congr (hJ : Function.Injective (unitsQToTilde G)) (hp : recPStar G ≠ 0)
    {β β' : IsmG G}
    (h : ∀ y ∈ monoShell' G, ismTildeG (β : OxMuG G ≃* OxMuG G) y =
      ismTildeG (β' : OxMuG G ≃* OxMuG G) y) (x : unitsQ G) :
    ismUnitsQ hJ β x = ismUnitsQ hJ β' x := by
  apply hJ
  rw [unitsQToTilde_ismUnitsQ, unitsQToTilde_ismUnitsQ]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c u =>
    have hq : ((recPStar G : ℚ)) ≠ 0 := Nat.cast_ne_zero.2 hp
    have e : unitsQToTilde G (c ⊗ₜ u) = (c * recPStar G) •
        (((recPStar G : ℚ)⁻¹) ⊗ₜ Additive.ofMul (unitsToOxMu G u.toMul)) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_assoc, mul_inv_cancel₀ hq, mul_one]
      rfl
    rw [e, ismTildeG_smul, ismTildeG_smul,
      h _ ⟨_, unitsToOxMu_mem_latticeG u.toMul, rfl⟩]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

end IsmUnitsQ

/-! ### `Ism(G)` on `k` -/

section Kummer

variable {p : ℕ} [hp : Fact p.Prime]
variable {k : Type} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [CompleteSpace k] [CharZero k]
variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] k Ω]
  [IsAlgClosed Ω] [IsGalois k Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (p) in
/-- **`β ∈ Ism(G)` acting on `k`**, through the Kummer identification
`monoLogEquiv ψ : unitsQ G ≅ k` (the same identification through which `Aut(G)` acts on `k`,
`kummerAct`). -/
def ismKummer (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (β : IsmG G) : k ≃+ k :=
  (monoLogEquiv (p := p) ψ).symm.trans
    ((ismUnitsQ (unitsQToTilde_injective p ψ) β).toAddEquiv.trans (monoLogEquiv (p := p) ψ))

theorem ismKummer_apply (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (β : IsmG G) (x : k) :
    ismKummer p ψ β x = monoLogEquiv (p := p) ψ
      (ismUnitsQ (unitsQToTilde_injective p ψ) β ((monoLogEquiv (p := p) ψ).symm x)) := rfl

theorem ismKummer_mul (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (β β' : IsmG G) (x : k) :
    ismKummer p ψ (β * β') x = ismKummer p ψ β (ismKummer p ψ β' x) := by
  rw [ismKummer_apply, ismKummer_apply, ismKummer_apply, ismUnitsQ_mul, AddEquiv.symm_apply_apply]

theorem ismKummer_one (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (x : k) : ismKummer p ψ 1 x = x := by
  rw [ismKummer_apply, ismUnitsQ_one, AddEquiv.apply_symm_apply]

/-- **The action of `Ism(G)` on `k` preserves the log-shell `𝓘_k`** (IUT III, Proposition 1.2
(vi)). -/
theorem ismKummer_mem_logShell_iff (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (β : IsmG G) (x : k) :
    ismKummer p ψ β x ∈ logShell k p ↔ x ∈ logShell k p := by
  rw [mem_logShell_iff_monoLog ψ, mem_logShell_iff_monoLog ψ x, ismKummer_apply,
    AddEquiv.symm_apply_apply, ismUnitsQ_mem_monoLogShell_iff]

/-- **Equivariance**: for `σ ∈ Aut(G)` acting on `k` by `kummerAct`,
`σ ∘ β ∘ σ⁻¹ = ismMap σ β` on `k`. -/
theorem ismKummer_conj (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (σ : G ≃ₜ* G) (β : IsmG G) (x : k) :
    kummerAct p ψ σ (ismKummer p ψ β (kummerAct p ψ σ.symm x)) =
      ismKummer p ψ ⟨ismMap σ β, ismMap_mem σ β.2⟩ x := by
  rw [kummerAct_apply, ismKummer_apply, kummerAct_apply, AddEquiv.symm_apply_apply,
    AddEquiv.symm_apply_apply, ismKummer_apply]
  congr 1
  exact ismUnitsQ_conj _ σ β _

include hp in
omit [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))] [CompleteSpace k]
  [CharZero k] [IsTopologicalGroup G] [CompactSpace G] in
variable (p) in
/-- `recPStar G = p* ≠ 0` for `G ≅ Gal(Ω/k)`. -/
theorem recPStar_ne_zero (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) : recPStar G ≠ 0 := by
  have h : recPStar G = recPStar (Ω ≃ₐ[k] Ω) := by
    simp only [recPStar, recPrime, charCountFun_congr ψ]
  rw [h, recPStar_gal p, pStar]
  split_ifs
  · norm_num
  · exact hp.out.ne_zero

/-- **`ismKummer ψ β` depends on `β` only through its action on the log-shell `monoShell' G`.** -/
theorem ismKummer_congr (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) {β β' : IsmG G}
    (h : ∀ y ∈ monoShell' G, ismTildeG (β : OxMuG G ≃* OxMuG G) y =
      ismTildeG (β' : OxMuG G ≃* OxMuG G) y) (x : k) :
    ismKummer p ψ β x = ismKummer p ψ β' x := by
  rw [ismKummer_apply, ismKummer_apply, ismUnitsQ_congr _ (recPStar_ne_zero p ψ) h]

variable [ProperSpace k]

/-- **The action of `β ∈ Ism(G)` on `k` is `ℚ_q`-linear** (for a continuous `ℚ_q`-structure):
it is additive and preserves the bounded open subgroup `𝓘_k` (`linearEquivOfPreserves`). -/
def ismKummerLin {q : ℕ} [Fact q.Prime] [Algebra ℚ_[q] k] (hc : Continuous (algebraMap ℚ_[q] k))
    (hqk : ‖(q : k)‖ < 1) (hpk : ‖(p : k)‖ < 1) (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (β : IsmG G) :
    k ≃ₗ[ℚ_[q]] k :=
  linearEquivOfPreserves hc hqk (logShellSub hp.out hpk)
    (AddSubgroup.isOpen_mono (integersSub_le hp.out hpk) isOpen_integersSub)
    (by rw [coe_logShellSub]; exact logShell_isBounded hp.out hpk) (ismKummer p ψ β)
    (fun x => by
      rw [← SetLike.mem_coe, ← SetLike.mem_coe, coe_logShellSub]
      exact ismKummer_mem_logShell_iff ψ β x)

omit [ProperSpace k] in
@[simp] theorem ismKummerLin_apply {q : ℕ} [Fact q.Prime] [Algebra ℚ_[q] k]
    (hc : Continuous (algebraMap ℚ_[q] k)) (hqk : ‖(q : k)‖ < 1) (hpk : ‖(p : k)‖ < 1)
    (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (β : IsmG G) (x : k) :
    ismKummerLin hc hqk hpk ψ β x = ismKummer p ψ β x := rfl

end Kummer

end Iut.Multiradial.LogShell
