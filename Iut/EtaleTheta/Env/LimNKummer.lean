/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.LimN

/-!
# Kummer maps of split monoids `U · θ^ℕ` (MR30 Phase I, WP-FROB, generic part)

IUT II, Prop. 3.3 (i) (`references/iut2.txt`, l.5305–5363): "By forming Kummer classes relative to
the Frobenioid structure of `†F_v` […] one obtains […] collections of isomorphisms of monoids
`Ψ_{†F^Θ_v,α} ⥲ Ψ^ι_env(M^Θ_∗)`; `∞Ψ_{†F^Θ_v,α} ⥲ ∞Ψ^ι_env(M^Θ_∗)` — each of which is well-defined
up to composition with an inner automorphism […] and compatible with both the respective
conjugation actions by `Π_X(M^Θ_∗)` and the splittings up to torsion on the monoids under
consideration."

Both sides have the shape `U · θ^ℕ` (`envOf`, `Env/LimN.lean`): on the Frobenius-like side
`O^×(A^Θ_∞) · Θ^ℕ` (IUT II, Ex. 3.2 (i), with `ℕ` in place of `ℚ≥0`), on the étale-like side
`M^×_TM · ∞θ^ℕ_env` (IUT II, Prop. 3.1 (i)). This file proves, for an arbitrary homomorphism of
commutative groups `κ : Γ → Γ'` (to be the Kummer map), the algebra behind such an isomorphism:

* `map_envOf` (**proved**): `κ(U · θ^ℕ) = κ(U) · κ(θ)^ℕ`;
* `envKum κ U θ : U · θ^ℕ →* κ(U) · κ(θ)^ℕ`, the restriction of `κ`; **surjective**
  (`envKum_surjective`), sends `θ` to `κ θ` (`envKum_theta`, by definition) and `U` onto `κ(U)`;
* `envKum_injective_iff` (**proved**): if no positive power of `κ θ` lies in `κ(U)`, then `envKum`
  is injective **iff** `κ` is injective on `U`; `envKumEquiv`, the resulting isomorphism of monoids;
* `envKum_mem_perpOf` / `envKum_mem_unitsOf` / `envKum_mem_torsionOf` (**proved**): `envKum`
  maps the splitting monoid `M^⊥ = ⟨θ, M^μ⟩`, the units and the torsion of `U · θ^ℕ` into those of
  `κ(U) · κ(θ)^ℕ` ("compatible with the splittings up to torsion"; the reverse inclusions follow from
  surjectivity and `envKum_mem_*_iff` under the injectivity hypothesis).

Nothing here refers to theta functions or Kummer classes; the instantiation is
`Kummer/FrobThetaV.lean`.
-/

noncomputable section

namespace Iut.EtaleTheta.Env.LimN

section Kummer

variable {Γ Γ' : Type*} [CommGroup Γ] [CommGroup Γ'] (κ : Γ →* Γ') (U : Subgroup Γ) (θ : Γ)

/-- **`κ(U · θ^ℕ) = κ(U) · κ(θ)^ℕ`** (**proved**). -/
theorem map_envOf : (envOf U θ).map κ = envOf (U.map κ) (κ θ) := by
  ext c
  simp only [Submonoid.mem_map, mem_envOf]
  constructor
  · rintro ⟨_, ⟨u, hu, n, rfl⟩, rfl⟩
    exact ⟨κ u, ⟨u, hu, rfl⟩, n, by rw [map_mul, map_pow]⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, n, rfl⟩
    exact ⟨u * θ ^ n, ⟨u, hu, n, rfl⟩, by rw [map_mul, map_pow]⟩

lemma map_mem_envOf {c : Γ} (hc : c ∈ envOf U θ) : κ c ∈ envOf (U.map κ) (κ θ) := by
  rw [← map_envOf]
  exact ⟨c, hc, rfl⟩

/-- **The Kummer map of split monoids** `U · θ^ℕ → κ(U) · κ(θ)^ℕ` (the restriction of `κ`). -/
def envKum : envOf U θ →* envOf (U.map κ) (κ θ) :=
  (κ.comp (envOf U θ).subtype).codRestrict _ fun c => map_mem_envOf κ U θ c.2

@[simp] lemma coe_envKum (c : envOf U θ) : (envKum κ U θ c : Γ') = κ c := rfl

/-- `envKum` sends `θ` to `κ θ` (**by definition**). -/
lemma envKum_theta : (envKum κ U θ ⟨θ, theta_mem_envOf U θ⟩ : Γ') = κ θ := rfl

/-- `envKum` sends `U` onto `κ(U)` (**by definition** of `U.map κ`). -/
lemma envKum_units (u : U) : (envKum κ U θ ⟨u, le_envOf U θ u.2⟩ : Γ') ∈ U.map κ :=
  ⟨u, u.2, rfl⟩

/-- **`envKum` is surjective** (**proved**, `map_envOf`). -/
theorem envKum_surjective : Function.Surjective (envKum κ U θ) := by
  rintro ⟨c, hc⟩
  rw [← map_envOf] at hc
  obtain ⟨d, hd, rfl⟩ := hc
  exact ⟨⟨d, hd⟩, rfl⟩

/-- If `κ u · κ(θ)^n = κ u' · κ(θ)^m` with `n < m`, then `κ(θ)^{m-n} ∈ κ(U)`. -/
lemma pow_mem_of_eq {u u' : Γ} (hu : u ∈ U) (hu' : u' ∈ U) {n m : ℕ} (hlt : n < m)
    (e : κ u * κ θ ^ n = κ u' * κ θ ^ m) : κ θ ^ (m - n) ∈ U.map κ := by
  refine ⟨u'⁻¹ * u, U.mul_mem (U.inv_mem hu') hu, ?_⟩
  rw [← pow_sub_mul_pow (κ θ) hlt.le, ← mul_assoc] at e
  rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul]
  exact mul_right_cancel e

/-- **`envKum` is injective iff `κ` is injective on `U`**, if no positive power of `κ θ` lies in
`κ(U)` (**proved**). -/
theorem envKum_injective_iff (hθ : ∀ k : ℕ, 0 < k → κ θ ^ k ∉ U.map κ) :
    Function.Injective (envKum κ U θ) ↔ Function.Injective (κ.comp U.subtype) := by
  constructor
  · intro h a b hab
    have := @h ⟨a, le_envOf U θ a.2⟩ ⟨b, le_envOf U θ b.2⟩ (Subtype.ext hab)
    exact Subtype.ext (congrArg (fun z : envOf U θ => (z : Γ)) this)
  · intro h ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨u, hu, n, rfl⟩ := mem_envOf.1 hx
    obtain ⟨u', hu', m, rfl⟩ := mem_envOf.1 hy
    have e : κ u * κ θ ^ n = κ u' * κ θ ^ m := by
      have := congrArg Subtype.val hxy
      simpa only [coe_envKum, map_mul, map_pow] using this
    have hnm : n = m := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · exact hθ (m - n) (by omega) (pow_mem_of_eq κ U θ hu hu' hlt e)
      · exact hθ (n - m) (by omega) (pow_mem_of_eq κ U θ hu' hu hlt e.symm)
    subst hnm
    have hκ : κ u = κ u' := mul_right_cancel e
    have := @h ⟨u, hu⟩ ⟨u', hu'⟩ hκ
    exact Subtype.ext (congrArg (fun z => (z : Γ) * θ ^ n) (congrArg Subtype.val this))

/-- **The Kummer isomorphism of split monoids** `U · θ^ℕ ≃* κ(U) · κ(θ)^ℕ`, if `κ` is injective on
`U` and no positive power of `κ θ` lies in `κ(U)`. -/
def envKumEquiv (hθ : ∀ k : ℕ, 0 < k → κ θ ^ k ∉ U.map κ)
    (hU : Function.Injective (κ.comp U.subtype)) : envOf U θ ≃* envOf (U.map κ) (κ θ) :=
  MulEquiv.ofBijective (envKum κ U θ)
    ⟨(envKum_injective_iff κ U θ hθ).2 hU, envKum_surjective κ U θ⟩

@[simp] lemma coe_envKumEquiv (hθ : ∀ k : ℕ, 0 < k → κ θ ^ k ∉ U.map κ)
    (hU : Function.Injective (κ.comp U.subtype)) (c : envOf U θ) :
    (envKumEquiv κ U θ hθ hU c : Γ') = κ c := rfl

/-! ### Compatibility with units, torsion and the splitting monoids -/

/-- `κ` maps the units of `U · θ^ℕ` into the units of `κ(U) · κ(θ)^ℕ` (**proved**). -/
theorem map_mem_unitsOf {c : Γ} (hc : c ∈ unitsOf (envOf U θ)) :
    κ c ∈ unitsOf (envOf (U.map κ) (κ θ)) :=
  ⟨map_mem_envOf κ U θ hc.1, by rw [← map_inv]; exact map_mem_envOf κ U θ hc.2⟩

/-- `κ` maps the torsion of `U · θ^ℕ` into the torsion of `κ(U) · κ(θ)^ℕ` (**proved**). -/
theorem map_mem_torsionOf {c : Γ} (hc : c ∈ torsionOf (envOf U θ)) :
    κ c ∈ torsionOf (envOf (U.map κ) (κ θ)) :=
  ⟨map_mem_envOf κ U θ hc.1, MonoidHom.isOfFinOrder κ hc.2⟩

/-- `κ` maps the splitting monoid `⟨θ, M^μ⟩` of `M = U · θ^ℕ` into that of `κ(U) · κ(θ)^ℕ`
(**proved**). -/
theorem map_mem_perpOf {c : Γ} (hc : c ∈ perpOf (envOf U θ) θ) :
    κ c ∈ perpOf (envOf (U.map κ) (κ θ)) (κ θ) := by
  induction hc using Submonoid.closure_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact theta_mem_perpOf _ _
    · exact torsionOf_le_perpOf _ _ (map_mem_torsionOf κ U θ hx)
  | one => rw [map_one]; exact Submonoid.one_mem _
  | mul x y _ _ hx hy => rw [map_mul]; exact Submonoid.mul_mem _ hx hy

/-- **Under the injectivity hypotheses, `κ` reflects units** on `U · θ^ℕ` (**proved**). -/
theorem mem_unitsOf_iff_map (hθ : ∀ k : ℕ, 0 < k → κ θ ^ k ∉ U.map κ)
    {c : Γ} (hc : c ∈ envOf U θ) :
    c ∈ unitsOf (envOf U θ) ↔ κ c ∈ unitsOf (envOf (U.map κ) (κ θ)) := by
  refine ⟨map_mem_unitsOf κ U θ, fun h => ?_⟩
  have hθ' : ∀ k : ℕ, 0 < k → θ ^ k ∉ U := fun k hk hm =>
    hθ k hk ⟨_, hm, map_pow κ θ k⟩
  rw [unitsOf_envOf hθ] at h
  rw [unitsOf_envOf hθ']
  obtain ⟨u, hu, n, rfl⟩ := mem_envOf.1 hc
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using hu
  · exfalso
    refine hθ n hn ?_
    have : κ u⁻¹ * κ (u * θ ^ n) ∈ U.map κ := (U.map κ).mul_mem ⟨u⁻¹, U.inv_mem hu, rfl⟩ h
    rwa [← map_mul, inv_mul_cancel_left, map_pow] at this

end Kummer

end Iut.EtaleTheta.Env.LimN
