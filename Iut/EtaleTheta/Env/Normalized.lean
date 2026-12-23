/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.Model

/-!
# Normalisation of the theta datum of a mono-theta environment at an evaluation splitting

This file states, at the level of environments, the normalisation condition of [EtTh], Thm. 1.10
(restriction of the theta class to the decomposition group of an evaluation point), towards
rigidity of multiples by constants ([EtTh], Cor. 2.19(iii)).

Let `M` be a mono-theta environment. To speak of normalisation we need three further data
that are **not** part of `M` (see "Not done" below):

* `inc : μ →* M.G`, the cyclotome (`μ_N ⊆ Π_Y[μ_N]`);
* `pr : M.G →* G_K`, the augmentation;
* `E ≤ M.G`, an **evaluation splitting**: the image of a splitting of `M.G ↠ Π_Y` over the
  decomposition group `D_x ≅ G_K` of an evaluation point `x` (the `√-1`-points of `Ÿ`).

Let `Kμ` be a subgroup of the functions `G_K → μ` (in [EtTh], the Kummer cocycles of the roots of
unity `μ_{2l}`). **The theta datum of `M` is normalised at `E`** (`IsNormalizedEnv`) if some
theta subgroup `H ∈ M.thetaSubgroups` contains `inc(κ(pr e))·e` for all `e ∈ E` and for one
`κ ∈ Kμ`. In other words, over `D_x` the theta section is the evaluation splitting multiplied by
a cocycle in `Kμ`.

## Main results

* `MonoThetaEnv.Iso.isNormalizedEnv_iff`: **normalisation is an invariant of isomorphisms**
  that are compatible with `inc` and `pr`, when the evaluation splitting is transported along
  the isomorphism.
* `evalSplit`, `isNormalizedEnv_modelEnv_iff`: for the model environment `modelEnv η` and the
  evaluation splitting `s^alg(x(G_K))` of a section `x : G_K → Π_Ÿ` of the augmentation,
  normalisation means that `x^*η = η ∘ x` is cohomologous to an element of `Kμ`. This is
  `IsNormalizedAt` of `Multiradial/MonoTheta/Rigidity.lean`.
* `isNormalizedEnv_kummerIso_iff`: the Kummer isomorphism `modelEnv η ≅ modelEnv (η·(κ∘aug))`
  (`kummerIso`) carries the normalisation at `E` to the normalisation at the twisted splitting.

## Not done

Mochizuki obtains the evaluation splittings group-theoretically from the environment (through
the decomposition groups of the evaluation points, [EtTh], Prop. 1.8, Cor. 2.19(iii)). Here
`E` is an extra datum, so the results are about the *pair* (environment, evaluation splitting).
Constructing `E` from `M` is open (`TODO(MR23)` in `Multiradial/MonoTheta/ConstMult.lean`).
-/

namespace Iut.EtaleTheta

open SemidirectProduct

universe u

namespace MonoThetaEnv

variable {Gk μ : Type*} [Group Gk] [CommGroup μ]

/-- **Normalisation of the theta datum at an evaluation splitting** (towards [EtTh], Thm. 1.10,
Cor. 2.19(iii)): there are a theta subgroup `H` of `M` and `κ ∈ Kμ` such that `inc(κ(pr e))·e ∈ H`
for every `e` in the evaluation splitting `E`. -/
def IsNormalizedEnv (M : MonoThetaEnv.{u}) (inc : μ →* M.G) (pr : M.G →* Gk)
    (Kμ : Subgroup (Gk → μ)) (E : Subgroup M.G) : Prop :=
  ∃ H ∈ M.thetaSubgroups, ∃ κ ∈ Kμ, ∀ e ∈ E, inc (κ (pr e)) * e ∈ H

/-- **Normalisation is invariant under isomorphisms of environments** that are compatible with
the cyclotomes and the augmentations, when the evaluation splitting is transported along the
isomorphism. -/
theorem Iso.isNormalizedEnv_iff {M M' : MonoThetaEnv.{u}} (f : Iso M M') {inc : μ →* M.G}
    {pr : M.G →* Gk} {inc' : μ →* M'.G} {pr' : M'.G →* Gk}
    (hinc : ∀ m, f.e (inc m) = inc' m) (hpr : ∀ y, pr' (f.e y) = pr y)
    (Kμ : Subgroup (Gk → μ)) (E : Subgroup M.G) :
    IsNormalizedEnv M' inc' pr' Kμ (E.map f.e.toMulEquiv.toMonoidHom) ↔
      IsNormalizedEnv M inc pr Kμ E := by
  have key : ∀ (κ : Gk → μ) (e : M.G),
      inc' (κ (pr' (f.e e))) * f.e e = f.e (inc (κ (pr e)) * e) := by
    intro κ e
    rw [map_mul, hinc, hpr]
  constructor
  · rintro ⟨H', hH', κ, hκ, h⟩
    rw [← f.map_theta] at hH'
    obtain ⟨H, hH, rfl⟩ := hH'
    refine ⟨H, hH, κ, hκ, fun e he => ?_⟩
    have := h (f.e e) ⟨e, he, rfl⟩
    rw [key] at this
    obtain ⟨y, hy, hye⟩ := this
    rwa [← f.e.injective hye]
  · rintro ⟨H, hH, κ, hκ, h⟩
    refine ⟨H.map f.e.toMulEquiv.toMonoidHom, f.map_theta ▸ ⟨H, hH, rfl⟩, κ, hκ, ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact ⟨_, h e he, (key κ e).symm⟩

end MonoThetaEnv

namespace Env

variable {PX G μ : Type u} [Group PX] [Group G] [CommGroup μ] (aug : PX →* G)
  (ψ : G →* MulAut μ)

/-- `inl ζ · (a, g) · (inl ζ)⁻¹ = (ζ·a·(g·ζ)⁻¹, g)` in `Π_X[μ]`. -/
lemma inl_mul_mk_mul_inl_inv (ζ a : μ) (g : PX) :
    (inl ζ * ⟨a, g⟩ * (inl ζ)⁻¹ : EnvX aug ψ) = ⟨ζ * a * (ψ (aug g) ζ)⁻¹, g⟩ := by
  refine SemidirectProduct.ext ?_ (by simp)
  simp [mul_left, inv_left, map_inv]

/-- The augmentation `Π_Y[μ] → Π_Y → G_K` of the model environment. -/
def prY (PY : Subgroup PX) : envY aug ψ PY →* G :=
  (aug.comp rightHom).comp (envY aug ψ PY).subtype

@[simp] lemma prY_apply (PY : Subgroup PX) (z : envY aug ψ PY) :
    prY aug ψ PY z = aug (z : EnvX aug ψ).right := rfl

variable {PY PYdd : Subgroup PX} (hle : PYdd ≤ PY)

omit [Group G] in
lemma comm_aux₁ (ζ a b : μ) : ζ * (ζ * a⁻¹ * b⁻¹)⁻¹ * b⁻¹ = a := by
  rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_comm b, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel_right, mul_comm ζ, mul_assoc, mul_inv_cancel, mul_one]

omit [Group G] in
lemma comm_aux₂ (ζ a b : μ) : ζ * (ζ * a * b⁻¹)⁻¹ * b⁻¹ = a⁻¹ := by
  rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_comm b, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel_right, mul_comm ζ, mul_assoc, mul_inv_cancel, mul_one]

lemma coe_inlY_mul_algSection (m : μ) (g : PYdd) :
    ((inlY aug ψ PY m * algSection aug ψ hle g : envY aug ψ PY) : EnvX aug ψ) = ⟨m, g⟩ :=
  SemidirectProduct.ext (by simp [mul_left]) (by simp)

/-- **The evaluation splitting** of the model environment at an evaluation section
`x : G_K → Π_Ÿ` (the decomposition group of an evaluation point): the image of the algebraic
section over `x(G_K)`, `s^alg(x(G_K)) ⊆ Π_Y[μ]`. -/
def evalSplit (x : G →* PX) (hx : ∀ σ, x σ ∈ PYdd) : Subgroup (envY aug ψ PY) :=
  ((algSection aug ψ hle).comp (x.codRestrict PYdd hx)).range

lemma mem_evalSplit {x : G →* PX} {hx : ∀ σ, x σ ∈ PYdd} (z : envY aug ψ PY) :
    z ∈ evalSplit aug ψ hle x hx ↔ ∃ σ, (z : EnvX aug ψ) = inr (x σ) := by
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ, rfl⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, Subtype.ext hσ.symm⟩

section ModelEnv

variable [TopologicalSpace PX] [IsTopologicalGroup PX] [TopologicalSpace μ] [DiscreteTopology μ]
  (Kum : Subgroup (G → μ)) (hψ : IsOpen ((act aug ψ).ker : Set PX))
  (hKum : ∀ κ ∈ Kum, IsCocycle ψ κ) {x : G →* PX} (hx : ∀ σ, x σ ∈ PYdd)
  (hxs : ∀ σ, aug (x σ) = σ) (Kμ : Subgroup (G → μ))

omit [TopologicalSpace PX] [IsTopologicalGroup PX] [TopologicalSpace μ]
  [DiscreteTopology μ] in
include hxs in
/-- The element `inl(m)·s^alg(x(σ))` of the evaluation splitting multiplied by `m ∈ μ` lies in the
`ζ`-conjugate of the image of the theta section iff `ζ·η(x(σ))⁻¹·(σ·ζ)⁻¹ = m`. -/
lemma inlY_mul_algSection_mem_iff {η : PYdd → μ} (hη : IsCocycle (actDD aug ψ PYdd) η)
    (ζ m : μ) (σ : G) :
    inlY aug ψ PY m * algSection aug ψ hle ⟨x σ, hx σ⟩ ∈
        (thetaSection aug ψ hle hη).range.map (MulAut.conj (inlY aug ψ PY ζ)).toMonoidHom ↔
      ζ * (η ⟨x σ, hx σ⟩)⁻¹ * (ψ σ ζ)⁻¹ = m := by
  have key : ∀ g : PYdd, ((MulAut.conj (inlY aug ψ PY ζ) (thetaSection aug ψ hle hη g) :
      envY aug ψ PY) : EnvX aug ψ) = ⟨ζ * (η g)⁻¹ * (ψ (aug g) ζ)⁻¹, g⟩ := by
    intro g
    rw [MulAut.conj_apply, Subgroup.coe_mul, Subgroup.coe_mul, InvMemClass.coe_inv, coe_inlY,
      coe_thetaSection, inl_mul_mk_mul_inl_inv]
  constructor
  · rintro ⟨_, ⟨g, rfl⟩, hg⟩
    have hg' := congrArg (fun z : envY aug ψ PY => (z : EnvX aug ψ)) hg
    simp only [MulEquiv.coe_toMonoidHom] at hg'
    rw [key, coe_inlY_mul_algSection] at hg'
    have hr : (g : PX) = x σ := congrArg SemidirectProduct.right hg'
    obtain rfl : g = ⟨x σ, hx σ⟩ := Subtype.ext hr
    have := congrArg SemidirectProduct.left hg'
    simpa only [hxs] using this
  · intro h
    refine ⟨_, ⟨⟨x σ, hx σ⟩, rfl⟩, Subtype.ext ?_⟩
    simp only [MulEquiv.coe_toMonoidHom]
    rw [key, coe_inlY_mul_algSection, hxs, h]

include hxs in
/-- **Normalisation of the model environment at the evaluation splitting** ([EtTh], Thm. 1.10):
the theta datum of `modelEnv η` is normalised at `s^alg(x(G_K))` iff the restriction
`x^*η = η ∘ x` is cohomologous to an element of `Kμ`. -/
theorem isNormalizedEnv_modelEnv_iff {η : PYdd → μ} (hη : IsCocycle (actDD aug ψ PYdd) η) :
    MonoThetaEnv.IsNormalizedEnv (modelEnv aug ψ Kum hle hψ hKum hη) (inlY aug ψ PY)
        (prY aug ψ PY) Kμ (evalSplit aug ψ hle x hx) ↔
      ∃ κ ∈ Kμ, Cohomologous ψ κ (fun σ => η ⟨x σ, hx σ⟩) := by
  constructor
  · rintro ⟨H, hH, κ, hκ, h⟩
    obtain ⟨ζ, rfl⟩ := (mem_thetaSubgroups_iff aug ψ hle hη H).1 hH
    refine ⟨κ⁻¹, Kμ.inv_mem hκ, ζ, fun σ => ?_⟩
    have h' : inlY aug ψ PY (κ σ) * algSection aug ψ hle ⟨x σ, hx σ⟩ ∈
        (thetaSection aug ψ hle hη).range.map (MulAut.conj (inlY aug ψ PY ζ)).toMonoidHom := by
      have := h (algSection aug ψ hle ⟨x σ, hx σ⟩) ⟨σ, rfl⟩
      change inlY aug ψ PY (κ (aug (x σ))) * algSection aug ψ hle ⟨x σ, hx σ⟩ ∈ _ at this
      rwa [hxs] at this
    rw [inlY_mul_algSection_mem_iff aug ψ hle hx hxs] at h'
    rw [Pi.inv_apply, ← h', comm_aux₁]
  · rintro ⟨κ, hκ, ζ, hζ⟩
    refine ⟨(thetaSection aug ψ hle hη).range.map (MulAut.conj (inlY aug ψ PY ζ)).toMonoidHom,
      (mem_thetaSubgroups_iff aug ψ hle hη _).2 ⟨ζ, rfl⟩, κ⁻¹, Kμ.inv_mem hκ, ?_⟩
    rintro _ ⟨σ, rfl⟩
    have h' : inlY aug ψ PY (κ⁻¹ σ) * algSection aug ψ hle ⟨x σ, hx σ⟩ ∈
        (thetaSection aug ψ hle hη).range.map (MulAut.conj (inlY aug ψ PY ζ)).toMonoidHom := by
      have hσ : η ⟨x σ, hx σ⟩ = ζ * κ σ * (ψ σ ζ)⁻¹ := hζ σ
      rw [inlY_mul_algSection_mem_iff aug ψ hle hx hxs, hσ, Pi.inv_apply, comm_aux₂]
    change inlY aug ψ PY (κ⁻¹ (aug (x σ))) * algSection aug ψ hle ⟨x σ, hx σ⟩ ∈ _
    rwa [hxs]

variable (hKc : ∀ κ ∈ Kum, Continuous fun g : PX => κ (aug g))

omit [IsTopologicalGroup PX] in
/-- The Kummer twists fix the cyclotome. -/
lemma twistY_inlY {κ : G → μ} (hκ : κ ∈ Kum) (m : μ) :
    twistY aug ψ Kum hKum hKc (PY := PY) hκ (inlY aug ψ PY m) = inlY aug ψ PY m :=
  Subtype.ext (twist_inl _ _ m)

omit [IsTopologicalGroup PX] in
/-- The Kummer twists commute with the augmentation. -/
lemma prY_twistY {κ : G → μ} (hκ : κ ∈ Kum) (z : envY aug ψ PY) :
    prY aug ψ PY (twistY aug ψ Kum hKum hKc (PY := PY) hκ z) = prY aug ψ PY z := rfl

/-- **The Kummer isomorphism preserves normalisation at the transported evaluation splitting**:
the theta datum of `modelEnv η` is normalised at an evaluation splitting `E` iff the theta datum
of the isomorphic environment `modelEnv (η·(κ∘aug))` (`kummerIso`) is normalised at the image of
`E` under the Kummer twist. -/
theorem isNormalizedEnv_kummerIso_iff {η : PYdd → μ} (hη : IsCocycle (actDD aug ψ PYdd) η)
    {κ : G → μ} (hκ : κ ∈ Kum) (E : Subgroup (envY aug ψ PY)) :
    MonoThetaEnv.IsNormalizedEnv
        (modelEnv aug ψ Kum hle hψ hKum (isCocycle_mul_kummer hη (hKum κ hκ))) (inlY aug ψ PY)
        (prY aug ψ PY) Kμ
        (E.map (kummerIso aug ψ Kum hle hψ hKum hKc hη hκ).e.toMulEquiv.toMonoidHom) ↔
      MonoThetaEnv.IsNormalizedEnv (modelEnv aug ψ Kum hle hψ hKum hη) (inlY aug ψ PY)
        (prY aug ψ PY) Kμ E :=
  (kummerIso aug ψ Kum hle hψ hKum hKc hη hκ).isNormalizedEnv_iff
    (twistY_inlY aug ψ Kum hKum hKc (Kum.inv_mem hκ))
    (prY_twistY aug ψ Kum hKum hKc (Kum.inv_mem hκ)) Kμ E

end ModelEnv

end Env

end Iut.EtaleTheta
