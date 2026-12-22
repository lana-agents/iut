/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.NonArch
import Iut.Multiradial.LogShell.PadicLinear
import Iut.Reconstruction.Local.LogVolume

/-!
# The action of `Aut(G)` on `k` through the Kummer identification (MR30 WP-A3)

[AbsTopIII], Proposition 5.8; IUT III, Proposition 1.2 (vi), (viii), Proposition 3.2. For an
isomorphism `ψ : G ≃ₜ* G_k` of a topological group `G` with the absolute Galois group of a
`p`-adic field `k`, the group-theoretic `𝒪^×(G) ⊗ ℚ` is identified with `k` (`monoLogEquiv ψ`:
`ψ`, local class field theory and the `p`-adic logarithm), and `𝓘(G)` with the log-shell `𝓘_k`
(`image_monoLogEquiv`). Transporting the functorial action of `Aut(G)` on `𝒪^×(G) ⊗ ℚ` gives an
action of `Aut(G)` on `k` (`kummerAct`):

* by additive automorphisms, functorial (`kummerAct_refl`, `kummerAct_trans`);
* preserving the log-shell `𝓘_k` (`kummerAct_mem_logShell_iff`);
* hence **`ℚ_p`-linear** (`kummerActLin`, from `LogShell/PadicLinear.lean`: the log-shell is a
  bounded open subgroup).

This is the action through which the indeterminacy of the identification `†D^⊢_v ≌ B(G_v)⁰` acts
on the factor `K_v` of the tensor packets (`LogShell/TensorPacket.lean`). It is in general not
induced by field automorphisms of `k`.
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open Iut.Reconstruction
open scoped Valued

section Generic

variable {p : ℕ} [hp : Fact p.Prime]
variable {k : Type*} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [CompleteSpace k] [CharZero k]
variable {Ω : Type*} [Field Ω] [Algebra k Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] k Ω]
  [IsAlgClosed Ω] [IsGalois k Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

variable (p) in
/-- **The action of `σ ∈ Aut(G)` on `k`**, transported from `𝒪^×(G) ⊗ ℚ` through the Kummer
identification `monoLogEquiv ψ : 𝒪^×(G) ⊗ ℚ ≅ k`. -/
def kummerAct (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (σ : G ≃ₜ* G) : k ≃+ k :=
  (monoLogEquiv (p := p) ψ).symm.trans
    ((unitsQEquiv σ).toAddEquiv.trans (monoLogEquiv (p := p) ψ))

theorem kummerAct_apply (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (σ : G ≃ₜ* G) (x : k) :
    kummerAct p ψ σ x =
      monoLogEquiv (p := p) ψ (unitsQEquiv σ ((monoLogEquiv (p := p) ψ).symm x)) := rfl

theorem kummerAct_refl (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (x : k) :
    kummerAct p ψ (ContinuousMulEquiv.refl G) x = x := by
  rw [kummerAct_apply, unitsQEquiv_refl, AddEquiv.apply_symm_apply]

theorem kummerAct_trans (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (σ τ : G ≃ₜ* G) (x : k) :
    kummerAct p ψ (σ.trans τ) x = kummerAct p ψ τ (kummerAct p ψ σ x) := by
  rw [kummerAct_apply, kummerAct_apply, kummerAct_apply, unitsQEquiv_trans,
    AddEquiv.symm_apply_apply]

theorem mem_logShell_iff_monoLog (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (x : k) :
    x ∈ logShell k p ↔ (monoLogEquiv (p := p) ψ).symm x ∈ monoLogShell G := by
  rw [← image_monoLogEquiv (p := p) ψ]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [AddEquiv.symm_apply_apply]
  · intro h
    exact ⟨_, h, AddEquiv.apply_symm_apply _ x⟩

omit [IsTopologicalGroup G] in
theorem unitsQEquiv_mem_monoLogShell_iff [IsTopologicalGroup G] (σ : G ≃ₜ* G) (y : unitsQ G) :
    unitsQEquiv σ y ∈ monoLogShell G ↔ y ∈ monoLogShell G := by
  refine ⟨fun h => ?_, Iut.Reconstruction.unitsQEquiv_mem_monoLogShell σ⟩
  rw [← map_monoLogShell σ] at h
  obtain ⟨y', hy', hyy⟩ := h
  rwa [(unitsQEquiv σ).injective hyy] at hy'

/-- **The action preserves the log-shell `𝓘_k`.** -/
theorem kummerAct_mem_logShell_iff (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (σ : G ≃ₜ* G) (x : k) :
    kummerAct p ψ σ x ∈ logShell k p ↔ x ∈ logShell k p := by
  rw [mem_logShell_iff_monoLog ψ, mem_logShell_iff_monoLog ψ x, kummerAct_apply,
    AddEquiv.symm_apply_apply, unitsQEquiv_mem_monoLogShell_iff]

variable (p) in
/-- The action of `Aut(G)` on `k` as a functorial action (`AutAction`). -/
def kummerAutAction (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) : AutAction G k where
  act σ := kummerAct p ψ σ
  act_refl := kummerAct_refl ψ
  act_trans := kummerAct_trans ψ

variable [ProperSpace k]

/-- **The action is `ℚ_p`-linear** (for a continuous `ℚ_p`-structure): it is additive and
preserves the bounded open subgroup `𝓘_k` (`linearEquivOfPreserves`). The `ℚ_p`-structure is
an arbitrary continuous one, e.g. one for another presentation of the prime. -/
def kummerActLin {q : ℕ} [Fact q.Prime] [Algebra ℚ_[q] k] (hc : Continuous (algebraMap ℚ_[q] k))
    (hqk : ‖(q : k)‖ < 1) (hpk : ‖(p : k)‖ < 1) (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (σ : G ≃ₜ* G) :
    k ≃ₗ[ℚ_[q]] k :=
  linearEquivOfPreserves hc hqk (logShellSub hp.out hpk)
    (AddSubgroup.isOpen_mono (integersSub_le hp.out hpk) isOpen_integersSub)
    (by rw [coe_logShellSub]; exact logShell_isBounded hp.out hpk) (kummerAct p ψ σ)
    (fun x => by
      rw [← SetLike.mem_coe, ← SetLike.mem_coe, coe_logShellSub]
      exact kummerAct_mem_logShell_iff ψ σ x)

omit [ProperSpace k] in
@[simp] theorem kummerActLin_apply {q : ℕ} [Fact q.Prime] [Algebra ℚ_[q] k]
    (hc : Continuous (algebraMap ℚ_[q] k)) (hqk : ‖(q : k)‖ < 1) (hpk : ‖(p : k)‖ < 1)
    (ψ : G ≃ₜ* (Ω ≃ₐ[k] Ω)) (σ : G ≃ₜ* G) (x : k) :
    kummerActLin hc hqk hpk ψ σ x = kummerAct p ψ σ x := rfl

end Generic

end Iut.Multiradial.LogShell
