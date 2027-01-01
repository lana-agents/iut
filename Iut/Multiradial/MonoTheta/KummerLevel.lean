/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.KummerInj
import Iut.Util.SkipPremiseIndex

/-!
# Kummer classes at the open subgroups `J_L = aug⁻¹(G_L)`, generically (MR30 Phase I, WP-GAPJ)

Generic part of the direct limit over `J` in IUT III, Thm. 3.11 (iii)(c) (see
`Kummer/Thm311iiicLim.lean` for the genuine objects and the paper quotes). Setting (as in
`MonoTheta/KummerLim.lean`): a field `k ⊆ k̄ = kbar k Ω ⊆ Ω` (`Ω` algebraically closed), a group
`Π_X` with `aug : Π_X → G_k = Gal(k̄/k)`, a subgroup `Π_Ÿ ⊆ Π_X`.

For an intermediate field `k ⊆ L ⊆ Ω` integral over `k` this file forms:

* `fixL L ⊆ G_k`: the automorphisms of `k̄` fixing `L` pointwise (`G_L`), and the isomorphism
  `resLEquiv L : fixL L ≃* G_L = Gal(k̄_L/L)` (`k̄_L = kbar L Ω` has the same elements as `k̄`);
* `JL L = aug⁻¹(fixL L) ⊆ Π_X`, the augmentation `augL L : J_L → G_L` and `Π_Ÿ ∩ J_L`
  (`PYddL L`), i.e. the setting of `KummerLim.lean` for the field `L` and the group `J_L`;
* the restriction maps of classes `Π_Ÿ → μ_N` (modulo coboundaries) from `Π_X` to `J_L` and from
  `J_L` to `J_{L'}` (`L ⊆ L'`), generically `clsMapOf`;
* `kumL L : L^× → ∏_N Cls_L N`, the Kummer map of `L` on `Π_Ÿ ∩ J_L` (`kumHom` of
  `KummerLim.lean` for `L`), and its compatibility with the restriction maps.

Everything is defined from `aug`, `Π_Ÿ`, `L` and chosen roots (classes independent of them).
-/

noncomputable section

open KummerTheory KummerTheory.Curve

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN

universe u

/-! ### `G_L ⊆ G_k` and `G_L = Gal(k̄_L/L)` -/

section Res

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] (L : IntermediateField k Ω)
  [Algebra.IsIntegral k L]

/-- `k̄_L = k̄` as sets, for `L` integral over `k`. -/
lemma mem_kbarL_iff (x : Ω) : x ∈ kbar L Ω ↔ x ∈ kbar k Ω :=
  ⟨fun h => isIntegral_trans (R := k) (A := L) x h, fun h => IsIntegral.tower_top (A := L) h⟩

/-- The identification `k̄_L = k̄` (same elements of `Ω`). -/
def kbarLEquiv : kbar L Ω ≃+* kbar k Ω where
  toFun x := ⟨x, (mem_kbarL_iff L x).1 x.2⟩
  invFun x := ⟨x, (mem_kbarL_iff L x).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma coe_kbarLEquiv (x : kbar L Ω) : ((kbarLEquiv L x : kbar k Ω) : Ω) = x := rfl

@[simp] lemma coe_kbarLEquiv_symm (x : kbar k Ω) :
    (((kbarLEquiv L).symm x : kbar L Ω) : Ω) = x := rfl

/-- **`G_L ⊆ G_k`**: the automorphisms of `k̄` fixing `L` pointwise. -/
def fixL : Subgroup (Gk k Ω) where
  carrier := {σ | ∀ x : kbar k Ω, (x : Ω) ∈ L → σ x = x}
  mul_mem' {σ τ} hσ hτ x hx := by
    change σ (τ x) = x
    rw [hτ x hx, hσ x hx]
  one_mem' _ _ := rfl
  inv_mem' {σ} hσ x hx := by
    rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]
    exact (hσ x hx).symm

omit [Algebra.IsIntegral k L] in
lemma mem_fixL {σ : Gk k Ω} : σ ∈ fixL L ↔ ∀ x : kbar k Ω, (x : Ω) ∈ L → σ x = x := Iff.rfl

/-- `fixL` is antitone in `L`. -/
lemma fixL_anti {L L' : IntermediateField k Ω} [Algebra.IsIntegral k L]
    [Algebra.IsIntegral k L'] (h : L ≤ L') : fixL L' ≤ fixL L :=
  fun _ hσ x hx => hσ x (h hx)

/-- `σ ∈ G_L ⊆ G_k` as an `L`-automorphism of `k̄_L`. -/
def resLFun (σ : fixL L) : Gk L Ω :=
  AlgEquiv.ofRingEquiv (f := ((kbarLEquiv L).trans (σ : Gk k Ω).toRingEquiv).trans
    (kbarLEquiv L).symm) (fun l => Subtype.ext (by
      change (((σ : Gk k Ω) ⟨(l : Ω), _⟩ : kbar k Ω) : Ω) = (l : Ω)
      rw [σ.2 ⟨(l : Ω), _⟩ l.2]))

@[simp] lemma coe_resLFun (σ : fixL L) (x : kbar L Ω) :
    ((resLFun L σ x : kbar L Ω) : Ω) = ((σ : Gk k Ω) (kbarLEquiv L x) : Ω) := rfl

/-- `τ ∈ Gal(k̄_L/L)` as an element of `G_L ⊆ G_k`. -/
def liftLFun (τ : Gk L Ω) : fixL L :=
  ⟨AlgEquiv.ofRingEquiv (f := ((kbarLEquiv L).symm.trans τ.toRingEquiv).trans (kbarLEquiv L))
    (fun c => Subtype.ext (by
      change ((τ ⟨algebraMap k Ω c, _⟩ : kbar L Ω) : Ω) = algebraMap k Ω c
      have e : (⟨algebraMap k Ω c, (mem_kbarL_iff L _).2 (algebraMap k (kbar k Ω) c).2⟩ :
          kbar L Ω) = algebraMap L (kbar L Ω) (algebraMap k L c) := Subtype.ext rfl
      rw [e, AlgEquiv.commutes]
      rfl)),
    fun x hx => Subtype.ext (by
      change ((τ ⟨(x : Ω), _⟩ : kbar L Ω) : Ω) = x
      have e : (⟨(x : Ω), (mem_kbarL_iff L _).2 x.2⟩ : kbar L Ω) =
          algebraMap L (kbar L Ω) ⟨x, hx⟩ := Subtype.ext rfl
      rw [e, AlgEquiv.commutes]
      rfl)⟩

/-- **`G_L ≃* Gal(k̄_L/L)`** (restriction to `L`-automorphisms of `k̄_L = k̄`). -/
def resLEquiv : fixL L ≃* Gk L Ω where
  toFun := resLFun L
  invFun := liftLFun L
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] lemma coe_resLEquiv (σ : fixL L) (x : kbar L Ω) :
    ((resLEquiv L σ x : kbar L Ω) : Ω) = ((σ : Gk k Ω) (kbarLEquiv L x) : Ω) := rfl

end Res

end Iut.Multiradial.MonoTheta
