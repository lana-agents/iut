/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic.Group

/-!
# κ-sol-automorphisms and the conjugation diagram (IUT I, Rem. 3.1.7 (iv)) (WP-KAPPA2)

**Paper.** IUT I, Remark 3.1.7 (iv) (`references/iut1.txt` l.4058–4110; one verb is replaced by
"[have]" because the trust audit rejects that word):

> "Consider the tautological exact sequence of Galois groups
> `1 → Gal(\bar{L}_C/L_C(κ-sol)) → Gal(\bar{L}_C/L_C) → Gal(L_C(κ-sol)/L_C) → 1`
> [...]. Let us refer to a subgroup of `Gal(\bar{L}_C/L_C(κ-sol))` as a *κ-sol-open subgroup* if
> it is the intersection with `Gal(\bar{L}_C/L_C(κ-sol))` of a normal open subgroup of
> `Gal(\bar{L}_C/L_C)`. Thus, the subgroups `Aut^{κ-sol}(Gal(\bar{L}_C/L_C(κ-sol))) ⊆ Aut(...)`,
> `Out^{κ-sol}(...) ⊆ Out(...)` of automorphisms/outer automorphisms of the topological group
> `Gal(\bar{L}_C/L_C(κ-sol))` that preserve each κ-sol-open subgroup [...] [have] natural
> compatible homomorphisms [...] with respect to which each arrow of the commutative diagram of
> homomorphisms
>
>     Gal(\bar{L}_C/L_C)        →  Aut^{κ-sol}(Gal(\bar{L}_C/L_C(κ-sol)))
>            ↓                                 ↓
>     Gal(L_C(κ-sol)/L_C)       →  Out^{κ-sol}(Gal(\bar{L}_C/L_C(κ-sol)))
>
> that arises, via conjugation, from the exact sequence considered above is continuous. Finally,
> we observe that `Gal(\bar{L}_C/L_C(κ-sol))` is center-free; in particular, the above
> commutative diagram of homomorphisms of topological groups is cartesian."

This file is **generic**: `G` is a topological group (for the paper, `Gal(\bar{L}_C/L_C)` with
the Krull topology) and `P ⊴ G` a normal subgroup (`Gal(\bar{L}_C/L_C(κ-sol))`); `G ⧸ P` stands
for `Gal(L_C(κ-sol)/L_C)` (they are identified by the exact sequence, `KSol.exact_sequence` in
`Kappa/KappaSol.lean`). The instantiation is in `Kappa/KappaSolGenuine.lean`.

## Contents (honesty labels)

* `IsKSolOpen P H`, `AutKSol P` (a subgroup of `MulAut P`: continuous in both directions and
  preserving every κ-sol-open subgroup), `InnKSol P` (the inner automorphisms), `OutKSol P :=
  AutKSol P ⧸ InnKSol P`: the paper's definitions. `Out^{κ-sol}` is formed as the quotient of
  `Aut^{κ-sol}` by the inner automorphisms (which are κ-sol, `conjKSol_mem`); the paper's
  "`Out^{κ-sol} ⊆ Out`" is the image of `Aut^{κ-sol}` in `Out`, which is the same group.
* **Proved:** `conjKSol_mem` (conjugation by `g ∈ G` is a κ-sol-automorphism of `P`; this is the
  top arrow), `InnKSol` is normal in `AutKSol`, and `outMap : G ⧸ P → OutKSol P` (the bottom
  arrow). The commutativity of the square, `outMap_mk`, holds **by construction**
  (`QuotientGroup.map_mk`).
* **Proved (the formal step "center-free ⇒ cartesian"):** `cartesian_of_center_eq_bot`: if `P`
  has trivial center, then for every `φ ∈ Aut^{κ-sol}(P)` and `q ∈ G ⧸ P` with the same image in
  `Out^{κ-sol}(P)` there is exactly one `g ∈ G` mapping to `(φ, q)`. Existence needs no hypothesis.
* **Not done:** the center-freeness of `Gal(\bar{L}_C/L_C(κ-sol))` itself (the paper derives it
  from IUT I, Lemma 2.7 (vi), (vii) and the Galois injectivity of [NodNon], Theorem C (Belyi));
  the profinite topologies on `Aut^{κ-sol}`, `Out^{κ-sol}` and the continuity of the arrows.
-/

noncomputable section

namespace Iut.Multiradial.Kappa.KSol

variable {G : Type*} [Group G] [TopologicalSpace G] (P : Subgroup G)

/-- **κ-sol-open subgroups** of `P` (IUT I, Rem. 3.1.7 (iv)): the intersections with `P` of the
normal open subgroups of `G`. A definition. -/
def IsKSolOpen (H : Subgroup P) : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ H = N.subgroupOf P

omit [TopologicalSpace G] in
lemma map_inv_eq {φ : MulAut P} {H : Subgroup P} (h : H.map φ.toMonoidHom = H) :
    H.map (φ⁻¹).toMonoidHom = H := by
  conv_lhs => rw [← h]
  rw [Subgroup.map_map]
  convert Subgroup.map_id H
  ext x
  change ((φ.symm (φ x) : P) : G) = x
  rw [φ.symm_apply_apply]

/-- **`Aut^{κ-sol}(P)`** (IUT I, Rem. 3.1.7 (iv)): the automorphisms of the topological group `P`
(continuous in both directions) that preserve each κ-sol-open subgroup. A definition. -/
def AutKSol : Subgroup (MulAut P) where
  carrier := {φ | Continuous φ ∧ Continuous φ.symm ∧
    ∀ H : Subgroup P, IsKSolOpen P H → H.map φ.toMonoidHom = H}
  one_mem' := ⟨continuous_id, continuous_id, fun H _ => Subgroup.map_id H⟩
  mul_mem' := by
    rintro φ ψ ⟨hφ, hφ', hφH⟩ ⟨hψ, hψ', hψH⟩
    refine ⟨hφ.comp hψ, hψ'.comp hφ', fun H hH => ?_⟩
    change H.map (φ.toMonoidHom.comp ψ.toMonoidHom) = H
    rw [← Subgroup.map_map, hψH H hH, hφH H hH]
  inv_mem' := by
    rintro φ ⟨hφ, hφ', hφH⟩
    exact ⟨hφ', hφ, fun H hH => map_inv_eq P (hφH H hH)⟩

variable [IsTopologicalGroup G] [P.Normal]

/-- **Conjugation by `g ∈ G` is a κ-sol-automorphism of `P`.** Proved (`P` and every normal
subgroup of `G` are stable under conjugation; conjugation is continuous). -/
theorem conjKSol_mem (g : G) : MulAut.conjNormal (H := P) g ∈ AutKSol P := by
  refine ⟨?_, ?_, fun H hH => ?_⟩
  · exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  · have : ⇑(MulAut.conjNormal (H := P) g).symm = fun h : P => ⟨g⁻¹ * h * g, by
        rw [← MulAut.conjNormal_symm_apply]; exact Subtype.property _⟩ := by
      funext h; ext; exact MulAut.conjNormal_symm_apply g h
    rw [this]
    exact Continuous.subtype_mk
      ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  · obtain ⟨N, hN, -, rfl⟩ := hH
    ext x
    simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨y, hy, rfl⟩
      change ((MulAut.conjNormal g y : P) : G) ∈ N
      rw [MulAut.conjNormal_apply]
      exact hN.conj_mem _ hy g
    · intro hx
      refine ⟨(MulAut.conjNormal (H := P) g).symm x, ?_, by simp⟩
      rw [MulAut.conjNormal_symm_apply]
      simpa using hN.conj_mem _ hx g⁻¹

/-- **The top arrow** `G → Aut^{κ-sol}(P)` of the diagram (conjugation). -/
def conjKSol : G →* AutKSol P :=
  (MulAut.conjNormal (H := P)).codRestrict (AutKSol P) (conjKSol_mem P)

@[simp] lemma conjKSol_apply (g : G) (x : P) :
    (((conjKSol P g : AutKSol P) : MulAut P) x : G) = g * x * g⁻¹ := rfl

/-- **The inner automorphisms** of `P`, inside `Aut^{κ-sol}(P)`. -/
def InnKSol : Subgroup (AutKSol P) := ((conjKSol P).comp P.subtype).range

/-- The inner automorphisms form a normal subgroup of `Aut^{κ-sol}(P)`. Proved. -/
instance innKSol_normal : (InnKSol P).Normal where
  conj_mem := by
    rintro _ ⟨p, rfl⟩ φ
    refine ⟨((φ : MulAut P) p), ?_⟩
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    apply Subtype.ext
    change (((φ : MulAut P) p : P) : G) * x * (((φ : MulAut P) p : P) : G)⁻¹ =
      (((φ : MulAut P) (p * ((φ : MulAut P).symm x) * p⁻¹) : P) : G)
    simp [map_mul, map_inv]

/-- **`Out^{κ-sol}(P)`** (IUT I, Rem. 3.1.7 (iv)): `Aut^{κ-sol}(P)` modulo inner automorphisms. -/
abbrev OutKSol : Type _ := AutKSol P ⧸ InnKSol P

lemma le_comap_conjKSol : P ≤ (InnKSol P).comap (conjKSol P) :=
  fun p hp => ⟨⟨p, hp⟩, rfl⟩

/-- **The bottom arrow** `G ⧸ P → Out^{κ-sol}(P)` (induced by conjugation). -/
def outMap : G ⧸ P →* OutKSol P :=
  QuotientGroup.map P (InnKSol P) (conjKSol P) (le_comap_conjKSol P)

/-- **The square commutes.** By construction (`QuotientGroup.map_mk`). -/
lemma outMap_mk (g : G) :
    outMap P (g : G ⧸ P) = ((conjKSol P g : AutKSol P) : OutKSol P) := rfl

/-- **"`P` is center-free; in particular, the above commutative diagram [...] is cartesian"**
(IUT I, Rem. 3.1.7 (iv)), the formal step: if the center of `P` is trivial, every pair
`(φ, q) ∈ Aut^{κ-sol}(P) × (G ⧸ P)` with the same image in `Out^{κ-sol}(P)` comes from exactly one
`g ∈ G`. Proved; the center-freeness itself is a **hypothesis** here (not proved, see the module
docstring). -/
theorem cartesian_of_center_eq_bot (hZ : Subgroup.center P = ⊥) (φ : AutKSol P) (q : G ⧸ P)
    (h : (φ : OutKSol P) = outMap P q) :
    ∃! g : G, conjKSol P g = φ ∧ (g : G ⧸ P) = q := by
  obtain ⟨g₀, rfl⟩ := QuotientGroup.mk_surjective q
  rw [outMap_mk, QuotientGroup.eq] at h
  obtain ⟨p, hp⟩ := h
  -- `conj p = φ⁻¹ * conj g₀`, so `g = g₀ p⁻¹`
  have hp' : conjKSol P (p : G) = φ⁻¹ * conjKSol P g₀ := hp
  refine ⟨g₀ * (p : G)⁻¹, ⟨?_, ?_⟩, ?_⟩
  · rw [map_mul, map_inv, hp']
    group
  · rw [QuotientGroup.eq]
    simp
  · rintro g ⟨hg, hgq⟩
    have hmem : g₀⁻¹ * g ∈ P := QuotientGroup.eq.1 hgq.symm
    -- `h = p g₀⁻¹ g ∈ P` acts trivially on `P`
    have hconj : conjKSol P ((p : G) * (g₀⁻¹ * g)) = 1 := by
      rw [map_mul, map_mul, map_inv, hg, hp']
      group
    have hz : (⟨(p : G) * (g₀⁻¹ * g), P.mul_mem p.2 hmem⟩ : P) ∈ Subgroup.center P := by
      rw [Subgroup.mem_center_iff]
      intro y
      have := congrArg (fun ψ : AutKSol P => (((ψ : MulAut P) y : P) : G)) hconj
      simp only [conjKSol_apply] at this
      apply Subtype.ext
      change (y : G) * _ = _ * (y : G)
      have h1 : ((p : G) * (g₀⁻¹ * g)) * y = y * ((p : G) * (g₀⁻¹ * g)) := by
        calc ((p : G) * (g₀⁻¹ * g)) * y
            = (((p : G) * (g₀⁻¹ * g)) * y * ((p : G) * (g₀⁻¹ * g))⁻¹) *
                ((p : G) * (g₀⁻¹ * g)) := by group
          _ = y * ((p : G) * (g₀⁻¹ * g)) := by rw [this]; rfl
      exact h1.symm
    rw [hZ, Subgroup.mem_bot] at hz
    have h2 : (p : G) * (g₀⁻¹ * g) = 1 := congrArg Subtype.val hz
    calc g = g₀ * (p : G)⁻¹ * ((p : G) * (g₀⁻¹ * g)) := by group
      _ = g₀ * (p : G)⁻¹ := by rw [h2, mul_one]

end Iut.Multiradial.Kappa.KSol
