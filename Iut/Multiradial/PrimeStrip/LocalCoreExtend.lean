/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.LocalOpenBridge
import Iut.Multiradial.PrimeStrip.PiToGGood
import Iut.HodgeTheater.ExtendAut
import Iut.Reconstruction.Cusp.HemiGenuine
import CurvesJacobian.LocAn.PadicSlim
import CurvesJacobian.Cusp.ArithmeticPadic

/-!
# `PivAutExtends` from the `K_v`-core `C_v = X_v / {±1}`

Let `X = (E, ℓ, M, false)` be a model orbicurve over a field `k` of characteristic `0` with
`ℓ > 0` and `M ⊆ E[ℓ]` (at `v`: `X̲_v = Xv D v`), `X_E = E ∖ {O}` and `C = [X_E / {±1}]`
(`coreOrb E`, iut's model orbicurve `(E, 1, ⊥, ±)`). The genuine fundamental groups form a chain
of open embeddings

  `π₁(X) ↪ π₁(E ∖ {O}) ↪ π₁(C)`   (`piToOnce X`, `piToCore E`),

the second with normal image of index `2` (`index_range_piToCore`, from curves-jacobian's
`hemi_orbiIncl` through `HemiGenuine.genuinePi1Cover_hemi`), all compatible with the restriction
to the constants `piConstX` (`piConstX_piToCore`).

**The extension** (`autExtendsOnce_of_core`, no new input). Suppose

* `π₁(E ∖ {O})` is slim (`hslimX`; over a field with slim `G_K`, e.g. `k / ℚ_p` finite, this is
  `isSlim_oncePunctured`, through `piXArith`),
* `Gal(k̄ / k)` is slim (`hG`; for `k / ℚ_p` finite this is curves-jacobian's
  `isSlim_galoisGroup_padic`, [AbsTopI] Thm 1.7 (ii)),
* `π₁(C)` is self-commensurating over `Gal(k̄ / k)` (`hSC`, `ExtendAut.SelfComm`: two open
  injections of a compact group into `π₁(C)` lying over `Gal(k̄ / k)` up to conjugation by some
  `g` differ by an inner automorphism of `π₁(C)`; [AbsTopII] Cor 3.3 (i), the core property of
  `C`; over number fields this is MR8's `HemiCore.hemi_selfComm`),
* the index `[π₁(E ∖ {O}) : π₁(X)]` is odd (`hodd`; for `X̲_v` this is `pivIndexOdd`,
  `LocalCoverIndex.lean`).

Then every automorphism `α` of `π₁(X)` preserving `Δ = ker piConstX` extends along `piToOnce` to
a `Δ`-preserving automorphism of `π₁(E ∖ {O})` (`AutExtendsOnce X`). Proof, by cases:

* `π₁(C)` slim (`autExtendsOnce_of_core_of_isSlim`): `HodgeTheater/ExtendAut.exists_extend` with
  `P = M = π₁(C)` and `H = π₁(X)` (`exists_extend_of_open`; the twist `g` in `SelfComm` is what
  allows `α` to act non-trivially on `Gal(k̄ / k)`) extends `α` to a `Δ`-preserving
  `β ∈ Aut(π₁(C))`. Then `β(π₁(E ∖ {O}))` is a subgroup of index `2` containing
  `β(π₁(X)) = π₁(X)`, which has odd index in `π₁(E ∖ {O})`; so it contains `π₁(E ∖ {O})`
  (`le_map_of_odd_relIndex`), and the same for `β⁻¹`. Hence `β` restricts to `π₁(E ∖ {O})`
  (`exists_restrict_of_maps_range`). This replaces the characterisation of `Δ_{X_v}` as the
  unique torsion-free index-`2` subgroup of `Δ_{C_v}` by an index count.
* `π₁(C)` not slim: then some `z ∈ π₁(C) ∖ π₁(E ∖ {O})` centralises `π₁(E ∖ {O})`
  (`exists_central_of_not_isSlim`, from the slimness of `π₁(E ∖ {O})`), so `π₁(E ∖ {O})` is
  itself self-commensurating over `Gal(k̄ / k)` (`selfComm_once_of_not_isSlim`: replace `γ` by
  `γ z`), and `exists_extend` applies to `π₁(E ∖ {O})` directly
  (`autExtendsOnce_of_selfComm_once`).

**At `v`** (`pivAutExtends_of_core`): `PivAutExtends D v` follows from `PivCoreSelfComm D v`
(the self-commensuration of `π₁(C_v)` over `G_v`, proved from `hDGCp` and `j(E_F) ∉ excJ` in
`LocalCoreSelfComm.lean`) and
`PivIndexOdd D v` (`[π₁(X_v) : π₁(X̲_v)]` is odd), which is a theorem (`LocalCoverIndex.lean`,
`pivIndexOdd`; there `pivAutExtends_of_selfComm`). The slimness of `π₁(E_v ∖ {O})`
(`isSlim_pivOnce`) and of `Gal(\bar{K_v} / K_v)` is proved.
-/

open CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp Belyi Belyi.Anabelian
  Pi1.Orbifold AffOrbicurve Topology Iut.Anabelian Iut.Reconstruction Iut.Reconstruction.Thm19
  Iut.Reconstruction.HemiGenuine Pi1.Profinite

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

/-! ### Group theory -/

section GroupTheory

variable {M : Type*} [Group M]

/-- **Index-two subgroups containing a subgroup of odd index**: if `[M : Y] = 2`, `H ≤ Y` has
odd index in `Y` and `φ` is an automorphism with `H ≤ φ(Y)`, then `Y ≤ φ(Y)`. (`[Y : Y ∩ φ(Y)]`
divides `[M : φ(Y)] = 2` and `[Y : H]`.) -/
theorem le_map_of_odd_relIndex {Y H : Subgroup M} (hY : Y.index = 2)
    (hodd : Odd (H.relIndex Y)) (φ : M ≃* M) (hH : H ≤ Y.map (φ : M →* M)) :
    Y ≤ Y.map (φ : M →* M) := by
  have hY' : (Y.map (φ : M →* M)).index = 2 := by rw [Subgroup.index_map_equiv, hY]
  haveI := Subgroup.normal_of_index_eq_two hY'
  have h2 : (Y.map (φ : M →* M)).relIndex Y ∣ 2 := by
    have h := Subgroup.relIndex_dvd_index_of_normal (Y.map (φ : M →* M)) Y
    rwa [hY'] at h
  have hd : (Y.map (φ : M →* M)).relIndex Y ∣ H.relIndex Y :=
    Subgroup.relIndex_dvd_of_le_left Y hH
  have hodd' : Odd ((Y.map (φ : M →* M)).relIndex Y) := Odd.of_dvd_nat hodd hd
  have h1 : (Y.map (φ : M →* M)).relIndex Y = 1 := by
    rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h | h
    · exact h
    · rw [h] at hodd'
      exact absurd hodd' (Nat.not_odd_iff_even.2 even_two)
  exact Subgroup.relIndex_eq_one.1 h1

/-- A commutator identity: if `z` commutes with `b` and with `a b a⁻¹`, then `a⁻¹ (z a z⁻¹)`
commutes with `b`. -/
lemma comm_aux {z a b : M} (h1 : Commute z b) (h2 : Commute z (a * b * a⁻¹)) :
    a⁻¹ * (z * a * z⁻¹) * b = b * (a⁻¹ * (z * a * z⁻¹)) := by
  have h1' : z⁻¹ * b = b * z⁻¹ := h1.inv_left.eq
  have h2' : z * (a * b * a⁻¹) = a * b * a⁻¹ * z := h2.eq
  calc a⁻¹ * (z * a * z⁻¹) * b = a⁻¹ * z * a * (z⁻¹ * b) := by group
    _ = a⁻¹ * z * a * (b * z⁻¹) := by rw [h1']
    _ = a⁻¹ * (z * (a * b * a⁻¹)) * a * z⁻¹ := by group
    _ = a⁻¹ * (a * b * a⁻¹ * z) * a * z⁻¹ := by rw [h2']
    _ = b * (a⁻¹ * (z * a * z⁻¹)) := by group

end GroupTheory

/-! ### Topological groups -/

section TopGroup

variable {Q M : Type*} [Group Q] [TopologicalSpace Q] [Group M] [TopologicalSpace M]

/-- A compact group embedded openly into a Hausdorff group is isomorphic to the image. -/
theorem exists_rangeEquiv [CompactSpace Q] [T2Space M] (j : Q →* M) (hj : IsOpenEmbedding j) :
    ∃ θ : Q ≃ₜ* j.range, ∀ q, (θ q : M) = j q := by
  let φ : Q ≃* j.range := MonoidHom.ofInjective hj.injective
  have hφ : (Subtype.val ∘ φ) = j := funext fun q => MonoidHom.ofInjective_apply hj.injective
  have hc : Continuous φ := continuous_induced_rng.2 (by rw [hφ]; exact hj.continuous)
  let h : Q ≃ₜ j.range := hc.homeoOfEquivCompactToT2 (f := φ.toEquiv)
  exact ⟨{ φ with
    continuous_toFun := h.continuous_toFun
    continuous_invFun := h.continuous_invFun },
    fun q => MonoidHom.ofInjective_apply hj.injective⟩

/-- **Restriction of an automorphism along an open embedding**: an automorphism `β` of `M`
which, together with `β⁻¹`, maps the image of an embedding `j : Q → M` into itself restricts to
an automorphism of `Q`. -/
theorem exists_restrict_of_maps_range (j : Q →* M) (hj : IsOpenEmbedding j) (β : M ≃ₜ* M)
    (hβ : ∀ q, β (j q) ∈ j.range) (hβ' : ∀ q, β.symm (j q) ∈ j.range) :
    ∃ β' : Q ≃ₜ* Q, ∀ q, j (β' q) = β (j q) := by
  simp only [MonoidHom.mem_range] at hβ hβ'
  choose a ha using hβ
  choose b hb using hβ'
  have hab : ∀ q, a (b q) = q := fun q => hj.injective (by
    rw [ha, hb, ContinuousMulEquiv.apply_symm_apply])
  have hba : ∀ q, b (a q) = q := fun q => hj.injective (by
    rw [hb, ha, ContinuousMulEquiv.symm_apply_apply])
  have hmul : ∀ x y, a (x * y) = a x * a y := fun x y => hj.injective (by
    rw [map_mul, ha, ha, ha, map_mul, map_mul])
  have hca : Continuous a := by
    refine hj.isInducing.continuous_iff.mpr ?_
    have e : (j ∘ a) = β ∘ j := funext ha
    rw [e]
    exact β.continuous.comp hj.continuous
  have hcb : Continuous b := by
    refine hj.isInducing.continuous_iff.mpr ?_
    have e : (j ∘ b) = β.symm ∘ j := funext hb
    rw [e]
    exact β.symm.continuous.comp hj.continuous
  let m : Q ≃* Q :=
    { toFun := a
      invFun := b
      left_inv := hba
      right_inv := hab
      map_mul' := hmul }
  exact ⟨⟨m, hca, hcb⟩, ha⟩

end TopGroup

/-! ### `ExtendAut.exists_extend` along an open embedding -/

section ExtendOpen

variable {Q M G : Type} [Group Q] [TopologicalSpace Q] [CompactSpace Q]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [CompactSpace M] [T2Space M]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

/-- **`ExtendAut.exists_extend` for an open embedding `j : Q ↪ M`**: if `M` and `G` are slim and
`M` is self-commensurating over `pr : M ↠ G`, and `pr ∘ j` is still surjective, then every
automorphism `α` of `Q` preserving `ker (pr ∘ j)` extends along `j` to an automorphism of `M`
preserving `ker pr`. -/
theorem exists_extend_of_open (j : Q →* M) (hj : IsOpenEmbedding j) (pr : M →ₜ* G)
    (hM : IsSlim M) (hG : IsSlim G) (hpr : Function.Surjective pr)
    (hsurj : ∀ m : M, ∃ q : Q, pr (j q) = pr m) (hSC : HodgeTheater.ExtendAut.SelfComm pr)
    (α : Q ≃ₜ* Q) (hα : ∀ q, pr (j (α q)) = 1 ↔ pr (j q) = 1) :
    ∃ β : M ≃ₜ* M, (∀ q, β (j q) = j (α q)) ∧ ∀ m, pr (β m) = 1 ↔ pr m = 1 := by
  obtain ⟨θ, hθ⟩ := exists_rangeEquiv j hj
  let a : j.range ≃ₜ* j.range := θ.symm.trans (α.trans θ)
  have ha_θ : ∀ q, a (θ q) = θ (α q) := fun q => by
    change θ (α (θ.symm (θ q))) = θ (α q)
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hH : IsOpen ((j.range : Subgroup M) : Set M) := by
    rw [MonoidHom.coe_range]
    exact hj.isOpen_range
  have hsurj' : ∀ ρ : M, ∃ x : j.range,
      pr (ContinuousMonoidHom.id M (x : M)) = pr (ContinuousMonoidHom.id M ρ) := by
    intro ρ
    obtain ⟨q, hq⟩ := hsurj ρ
    exact ⟨⟨j q, q, rfl⟩, hq⟩
  have ha : ∀ h : j.range, pr (ContinuousMonoidHom.id M (a h : M)) = 1 ↔
      pr (ContinuousMonoidHom.id M (h : M)) = 1 := by
    intro h
    obtain ⟨q, rfl⟩ := θ.surjective h
    change pr ((a (θ q) : j.range) : M) = 1 ↔ pr ((θ q : j.range) : M) = 1
    rw [ha_θ, hθ, hθ]
    exact hα q
  obtain ⟨β, hβH, hβΔ⟩ := HodgeTheater.ExtendAut.exists_extend
    (ι := ContinuousMonoidHom.id M) (H := j.range) (pr := pr)
    IsOpenEmbedding.id hM hG hpr (fun y _ _ => ⟨y, rfl⟩) hH hsurj' hSC a ha
  refine ⟨β, fun q => ?_, hβΔ⟩
  have e := hβH (θ q)
  rw [ha_θ, hθ, hθ] at e
  exact e

end ExtendOpen

/-- A topological group mapping to a slim group with open image and slim kernel is slim (as
`HodgeTheater.isSlim_of_ker`). -/
lemma isSlim_of_ker' {P G : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [CompactSpace P] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (p : P →ₜ* G) (hG : IsSlim G) (hp : IsOpen (Set.range p)) (hΔ : IsSlim (p : P →* G).ker) :
    IsSlim P := by
  intro U z hz
  have h1 : p z = 1 := eq_one_of_commute_open₄ hG p hp U.isOpen
    (fun u hu => by rw [← map_mul, ← map_mul, hz u hu])
  have hΔU : IsOpen (((U : Subgroup P).subgroupOf (p : P →* G).ker :
      Subgroup (p : P →* G).ker) : Set (p : P →* G).ker) :=
    U.isOpen.preimage continuous_subtype_val
  have := hΔ ⟨_, hΔU⟩ ⟨z, h1⟩ (by
    rintro ⟨u, hu⟩ hu'
    exact Subtype.ext (hz u hu'))
  exact congrArg Subtype.val this

/-! ### The core `C = [(E ∖ {O}) / {±1}]` -/

section Core

variable {k : Type} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]

/-- **The hemi-elliptic orbicurve `C = [(E ∖ {O}) / {±1}]`** (iut's model orbicurve
`(E, 1, ⊥, ±)`; the `k`-core of every `X = (E, ℓ, M, ±)` with non-exceptional `j(E)`,
[CanLift] Prop 2.7). -/
abbrev coreOrb : Orbicurve k := Orbicurve.pmQuotient (Orbicurve.oncePunctured E)

/-- **`π₁(E ∖ {O}) ↪ π₁(C)`**: the map of genuine fundamental groups induced by the cover
`E ∖ {O} → C` (`genuinePi1Cover (hemiCover E)`). -/
def piToCore : (Orbicurve.oncePunctured E).genuinePi1 →* (coreOrb E).genuinePi1 :=
  genuinePi1Cover (hemiCover E)

omit [CharZero k] in
lemma isOpenEmbedding_piToCore : IsOpenEmbedding (piToCore E) :=
  genuinePi1Cover_isOpenEmbedding (hemiCover E)

/-- `π₁(E ∖ {O})` has index `2` in `π₁(C)` (curves-jacobian's `hemi_orbiIncl`, through the
identification `genuinePi1Cover_hemi`). -/
theorem index_range_piToCore : (piToCore E).range.index = 2 := by
  have h : (piToCore E).range = (orbiIncl (hemiData E)).toMonoidHom.range.comap
      (genuinePi1HemiEquiv E).toMulEquiv.toMonoidHom := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨genuinePi1HemiXEquiv E x, (genuinePi1Cover_hemi E x).symm⟩
    · rintro ⟨z, hz⟩
      refine ⟨(genuinePi1HemiXEquiv E).symm z, (genuinePi1HemiEquiv E).injective ?_⟩
      change genuinePi1HemiEquiv E (genuinePi1Cover (hemiCover E) _) = _
      rw [genuinePi1Cover_hemi, ContinuousMulEquiv.apply_symm_apply]
      exact hz
  rw [h, Subgroup.index_comap_of_surjective (f := (genuinePi1HemiEquiv E).toMulEquiv.toMonoidHom)
    (hf := (genuinePi1HemiEquiv E).surjective)]
  exact (hemi_orbiIncl E).2.2.1

/-- **`piToCore` is compatible with the restriction to the constants** (`k̄` only depends on
`E`). -/
theorem piConstX_piToCore (x : (Orbicurve.oncePunctured E).genuinePi1) :
    piConstX (coreOrb E) (piToCore E x) = piConstX (Orbicurve.oncePunctured E) x := by
  have hle : Anabelian.Genuine.Hgp E 1 ⊥ false ≤ Anabelian.Genuine.Hgp E 1 ⊥ true ∧
      Anabelian.Genuine.SgenC E 1 ⊥ ⊆ Anabelian.Genuine.SgenC E 1 ⊥ :=
    ⟨fun σ _ => mem_Hgp_one_bot_true E σ, subset_refl _⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change piConstX (coreOrb E) (Anabelian.Genuine.pi1MapC E (QuotientGroup.mk g)) = _
  unfold Anabelian.Genuine.pi1MapC
  split_ifs with h
  · rfl
  · exact absurd hle h

/-- **`π₁(C) → Gal(k̄ / k)`** as a continuous homomorphism (the projection `pr` of
`ExtendAut.SelfComm`). -/
def prCore : (coreOrb E).genuinePi1 →ₜ* (kbar (coreOrb E) ≃ₐ[k] kbar (coreOrb E)) :=
  ⟨piConstX (coreOrb E), continuous_piConstX (coreOrb E)⟩

lemma prCore_apply (y : (coreOrb E).genuinePi1) : prCore E y = piConstX (coreOrb E) y := rfl

/-- **`π₁(E ∖ {O}) → Gal(k̄ / k)`** as a continuous homomorphism (`k̄` of `C`, which is that of
`E ∖ {O}`). -/
def prOnce : (Orbicurve.oncePunctured E).genuinePi1 →ₜ*
    (kbar (coreOrb E) ≃ₐ[k] kbar (coreOrb E)) :=
  ⟨piConstX (Orbicurve.oncePunctured E), continuous_piConstX (Orbicurve.oncePunctured E)⟩

lemma prOnce_apply (y : (Orbicurve.oncePunctured E).genuinePi1) :
    prOnce E y = piConstX (Orbicurve.oncePunctured E) y := rfl

/-- **If `π₁(C)` is not slim**, then (as `π₁(E ∖ {O})` is slim) some `z ∈ π₁(C) ∖ π₁(E ∖ {O})`
centralises `π₁(E ∖ {O})`: an element `z ≠ 1` centralising an open subgroup `U` is not in
`π₁(E ∖ {O})`, and conjugation by `z` is an automorphism of the slim normal subgroup
`π₁(E ∖ {O})` which is the identity on an open subgroup, hence the identity. -/
theorem exists_central_of_not_isSlim (hslimX : IsSlim (Orbicurve.oncePunctured E).genuinePi1)
    (hns : ¬ IsSlim (coreOrb E).genuinePi1) :
    ∃ z : (coreOrb E).genuinePi1, z ∉ (piToCore E).range ∧
      ∀ x, z * piToCore E x = piToCore E x * z := by
  have hι := isOpenEmbedding_piToCore E
  simp only [IsSlim, not_forall] at hns
  obtain ⟨U, z, hz, hz1⟩ := hns
  let V0 := U.comap (piToCore E) hι.continuous
  refine ⟨z, ?_, fun x => ?_⟩
  · rintro ⟨p, rfl⟩
    apply hz1
    have hp : p = 1 := hslimX V0 p (fun u hu => hι.injective (by
      have hu' : piToCore E u ∈ U := hu
      rw [map_mul, map_mul]
      exact hz _ hu'))
    rw [hp, map_one]
  · have hN : (piToCore E).range.Normal := Subgroup.normal_of_index_eq_two (index_range_piToCore E)
    obtain ⟨y, hy⟩ := hN.conj_mem (piToCore E x) ⟨x, rfl⟩ z
    let c : (Orbicurve.oncePunctured E).genuinePi1 →* (Orbicurve.oncePunctured E).genuinePi1 :=
      (MulAut.conj x).toMonoidHom
    have hc : Continuous c := by
      change Continuous fun w => x * w * x⁻¹
      exact (continuous_const.mul continuous_id).mul continuous_const
    have hxy : x⁻¹ * y = 1 := hslimX (V0 ⊓ V0.comap c hc) (x⁻¹ * y) (fun w hw => by
      obtain ⟨hw1, hw2⟩ := hw
      have hw1' : piToCore E w ∈ U := hw1
      have hw2' : piToCore E (x * w * x⁻¹) ∈ U := hw2
      have h1 : Commute z (piToCore E w) := hz _ hw1'
      have h2 : Commute z (piToCore E x * piToCore E w * (piToCore E x)⁻¹) := by
        have e := hz _ hw2'
        simp only [map_mul, map_inv] at e
        exact e
      apply hι.injective
      simp only [map_mul, map_inv]
      rw [hy]
      exact comm_aux h1 h2)
    have hyx : y = x := (inv_mul_eq_one.1 hxy).symm
    rw [hyx] at hy
    calc z * piToCore E x = z * piToCore E x * z⁻¹ * z := by group
      _ = piToCore E x * z := by rw [← hy]

/-- **If `π₁(C)` is not slim, `π₁(E ∖ {O})` is self-commensurating** (given that `π₁(C)` is): an
element `γ ∈ π₁(C) ∖ π₁(E ∖ {O})` given by `SelfComm` for `π₁(C)` can be replaced by `γ z ∈
π₁(E ∖ {O})`, with `z` as in `exists_central_of_not_isSlim`. -/
theorem selfComm_once_of_not_isSlim (hslimX : IsSlim (Orbicurve.oncePunctured E).genuinePi1)
    (hSC : HodgeTheater.ExtendAut.SelfComm (prCore E)) (hns : ¬ IsSlim (coreOrb E).genuinePi1) :
    HodgeTheater.ExtendAut.SelfComm (prOnce E) := by
  obtain ⟨z, hzY, hzc⟩ := exists_central_of_not_isSlim E hslimX hns
  have hι := isOpenEmbedding_piToCore E
  intro R _ _ _ _ f₁ f₂ hi₁ ho₁ hi₂ ho₂ g hg
  let ιc : (Orbicurve.oncePunctured E).genuinePi1 →ₜ* (coreOrb E).genuinePi1 :=
    ⟨piToCore E, hι.continuous⟩
  have hrange : ∀ f : R →ₜ* (Orbicurve.oncePunctured E).genuinePi1, IsOpen (Set.range f) →
      IsOpen (Set.range (ιc.comp f)) := fun f hf => by
    change IsOpen (Set.range (piToCore E ∘ f))
    rw [Set.range_comp]
    exact hι.isOpenMap _ hf
  obtain ⟨γ, hγ⟩ := hSC R (ιc.comp f₁) (ιc.comp f₂) (hι.injective.comp hi₁) (hrange f₁ ho₁)
    (hι.injective.comp hi₂) (hrange f₂ ho₂) g (fun x => by
      change prCore E (piToCore E (f₂ x)) = g * prCore E (piToCore E (f₁ x)) * g⁻¹
      rw [prCore_apply, prCore_apply, piConstX_piToCore, piConstX_piToCore]
      exact hg x)
  have hγ' : ∀ x, piToCore E (f₂ x) = γ * piToCore E (f₁ x) * γ⁻¹ := hγ
  by_cases hγY : γ ∈ (piToCore E).range
  · obtain ⟨p, rfl⟩ := hγY
    refine ⟨p, fun x => hι.injective ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hγ' x
  · have hγz : γ * z ∈ (piToCore E).range :=
      (Subgroup.mul_mem_iff_of_index_two (index_range_piToCore E)).2 (iff_of_false hγY hzY)
    obtain ⟨p, hp⟩ := hγz
    refine ⟨p, fun x => hι.injective ?_⟩
    rw [map_mul, map_mul, map_inv, hp, hγ' x]
    have hzx := hzc (f₁ x)
    calc γ * piToCore E (f₁ x) * γ⁻¹ = γ * (piToCore E (f₁ x) * z) * z⁻¹ * γ⁻¹ := by group
      _ = γ * (z * piToCore E (f₁ x)) * z⁻¹ * γ⁻¹ := by rw [hzx]
      _ = γ * z * piToCore E (f₁ x) * (γ * z)⁻¹ := by group

end Core

/-! ### `π₁(E ∖ {O})` is slim over fields with slim `G_K` -/

section SlimOnce

variable {K : Type} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]

/-- **`π₁(E ∖ {O})` is slim** if `G_K` is (through `piXArith`, the arithmetic `Π_U` of
curves-jacobian's `arithmeticExt`, whose `Δ` and `G` are slim). -/
theorem isSlim_oncePunctured (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K Ω] [CharZero Ω] [IsSlimGk K Ω] :
    IsSlim (Orbicurve.oncePunctured E).genuinePi1 := by
  have h : IsSlim (arithmeticExt Ω (hypCurveE E) (compl_XE_nonempty E)).Pi :=
    isSlim_of_ker' (arithmeticExt Ω (hypCurveE E) (compl_XE_nonempty E)).pr
      (arithmeticExt Ω (hypCurveE E) (compl_XE_nonempty E)).slim_G
      (by
        rw [(arithmeticExt Ω (hypCurveE E) (compl_XE_nonempty E)).pr_surjective.range_eq]
        exact isOpen_univ)
      (arithmeticExt Ω (hypCurveE E) (compl_XE_nonempty E)).slim_delta
  exact IsSlim.of_continuousMulEquiv (piXArith E Ω).symm h

end SlimOnce

/-! ### The extension -/

section Extend

variable {k : Type} [Field k] [CharZero k] {X : Orbicurve k}

/-- `π₁(X) ↪ π₁(C)`, the composite of `piToOnce` and `piToCore`. -/
lemma piConstX_piToCore_piToOnce (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion)
    (hpm : X.pm = false) (q : X.genuinePi1) :
    prCore X.E (piToCore X.E (piToOnce X q)) = piConstX X q := by
  rw [prCore_apply, piConstX_piToCore]
  exact piConstX_piToOnce hℓ hM hpm q

/-- **Case `π₁(C)` slim**: `ExtendAut.exists_extend` on `π₁(C)`, then the index count
(`le_map_of_odd_relIndex`) shows that the extension preserves `π₁(E ∖ {O})`. -/
theorem autExtendsOnce_of_core_of_isSlim (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion)
    (hpm : X.pm = false) (hslim : IsSlim (coreOrb X.E).genuinePi1)
    (hG : IsSlim (kbar (coreOrb X.E) ≃ₐ[k] kbar (coreOrb X.E)))
    (hSC : HodgeTheater.ExtendAut.SelfComm (prCore X.E))
    (hodd : Odd (piToOnce X).range.index) : AutExtendsOnce X := by
  intro α hα
  set j : X.genuinePi1 →* (coreOrb X.E).genuinePi1 := (piToCore X.E).comp (piToOnce X) with hjdef
  have hj : IsOpenEmbedding j :=
    (isOpenEmbedding_piToCore X.E).comp (isOpenEmbedding_piToOnce hℓ hM hpm)
  have hjpr : ∀ q, prCore X.E (j q) = piConstX X q :=
    piConstX_piToCore_piToOnce hℓ hM hpm
  obtain ⟨β, hβj, hβΔ⟩ := exists_extend_of_open j hj (prCore X.E) hslim hG
    (piConstX_surjective (coreOrb X.E))
    (fun m => by
      obtain ⟨q, hq⟩ := piConstX_surjective X (prCore X.E m)
      exact ⟨q, (hjpr q).trans hq⟩)
    hSC α (fun q => by rw [hjpr, hjpr]; exact hα q)
  have hβj' : ∀ q, β.symm (j q) = j (α.symm q) := fun q => by
    have e := hβj (α.symm q)
    rw [ContinuousMulEquiv.apply_symm_apply] at e
    rw [← e, ContinuousMulEquiv.symm_apply_apply]
  -- `β` preserves `π₁(E ∖ {O})`
  set Y := (piToCore X.E).range with hYdef
  have hY : Y.index = 2 := index_range_piToCore X.E
  have hjY : ∀ q, j q ∈ Y := fun q => ⟨piToOnce X q, rfl⟩
  have hodd' : Odd (j.range.relIndex Y) := by
    have e : j.range.relIndex Y = (piToOnce X).range.index := by
      rw [hjdef, MonoidHom.range_comp, hYdef, MonoidHom.range_eq_map (piToCore X.E),
        Subgroup.relIndex_map_map_of_injective _ _ (isOpenEmbedding_piToCore X.E).injective,
        Subgroup.relIndex_top_right]
    rw [e]
    exact hodd
  have hle₁ : Y ≤ Y.map (β.toMulEquiv : _ →* _) := by
    refine le_map_of_odd_relIndex hY hodd' β.toMulEquiv ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨j (α.symm q), hjY _, by
      change β (j (α.symm q)) = j q
      rw [hβj, ContinuousMulEquiv.apply_symm_apply]⟩
  have hle₂ : Y ≤ Y.map (β.symm.toMulEquiv : _ →* _) := by
    refine le_map_of_odd_relIndex hY hodd' β.symm.toMulEquiv ?_
    rintro _ ⟨q, rfl⟩
    exact ⟨j (α q), hjY _, by
      change β.symm (j (α q)) = j q
      rw [hβj', ContinuousMulEquiv.symm_apply_apply]⟩
  have hβY : ∀ y, β (piToCore X.E y) ∈ Y := fun y => by
    obtain ⟨z, hz, hzy⟩ := hle₂ (⟨y, rfl⟩ : piToCore X.E y ∈ Y)
    change β.symm z = piToCore X.E y at hzy
    rw [← hzy, ContinuousMulEquiv.apply_symm_apply]
    exact hz
  have hβY' : ∀ y, β.symm (piToCore X.E y) ∈ Y := fun y => by
    obtain ⟨z, hz, hzy⟩ := hle₁ (⟨y, rfl⟩ : piToCore X.E y ∈ Y)
    change β z = piToCore X.E y at hzy
    rw [← hzy, ContinuousMulEquiv.symm_apply_apply]
    exact hz
  obtain ⟨β', hβ'⟩ := exists_restrict_of_maps_range (piToCore X.E)
    (isOpenEmbedding_piToCore X.E) β hβY hβY'
  refine ⟨β', fun g => (isOpenEmbedding_piToCore X.E).injective ?_, fun g => ?_⟩
  · rw [hβ']
    exact hβj g
  · rw [← piConstX_piToCore, ← piConstX_piToCore, ← prCore_apply, ← prCore_apply, hβ']
    exact hβΔ (piToCore X.E g)

/-- **Case `π₁(E ∖ {O})` self-commensurating**: `ExtendAut.exists_extend` on `π₁(E ∖ {O})`
directly. -/
theorem autExtendsOnce_of_selfComm_once (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion)
    (hpm : X.pm = false) (hslimX : IsSlim (Orbicurve.oncePunctured X.E).genuinePi1)
    (hG : IsSlim (kbar (coreOrb X.E) ≃ₐ[k] kbar (coreOrb X.E)))
    (hSC : HodgeTheater.ExtendAut.SelfComm (prOnce X.E)) : AutExtendsOnce X := by
  intro α hα
  have hpr : ∀ q, prOnce X.E (piToOnce X q) = piConstX X q := fun q => by
    rw [prOnce_apply]
    exact piConstX_piToOnce hℓ hM hpm q
  obtain ⟨β, hβj, hβΔ⟩ := exists_extend_of_open (piToOnce X)
    (isOpenEmbedding_piToOnce hℓ hM hpm) (prOnce X.E) hslimX hG
    (piConstX_surjective (Orbicurve.oncePunctured X.E))
    (fun m => by
      obtain ⟨q, hq⟩ := piConstX_surjective X (prOnce X.E m)
      exact ⟨q, (hpr q).trans hq⟩)
    hSC α (fun q => by rw [hpr, hpr]; exact hα q)
  exact ⟨β, hβj, hβΔ⟩

/-- **Automorphisms of `π₁(X)` extend to `π₁(E ∖ {O})`, given the core `C`** (module docstring):
from the slimness of `π₁(E ∖ {O})` and `Gal(k̄ / k)`, the self-commensuration of `π₁(C)` over
`Gal(k̄ / k)` and the oddness of `[π₁(E ∖ {O}) : π₁(X)]`. If `π₁(C)` is slim, extend to `π₁(C)` and
restrict (`autExtendsOnce_of_core_of_isSlim`); otherwise `π₁(E ∖ {O})` is itself
self-commensurating (`selfComm_once_of_not_isSlim`). -/
theorem autExtendsOnce_of_core (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion) (hpm : X.pm = false)
    (hslimX : IsSlim (Orbicurve.oncePunctured X.E).genuinePi1)
    (hG : IsSlim (kbar (coreOrb X.E) ≃ₐ[k] kbar (coreOrb X.E)))
    (hSC : HodgeTheater.ExtendAut.SelfComm (prCore X.E))
    (hodd : Odd (piToOnce X).range.index) : AutExtendsOnce X := by
  by_cases hslim : IsSlim (coreOrb X.E).genuinePi1
  · exact autExtendsOnce_of_core_of_isSlim hℓ hM hpm hslim hG hSC hodd
  · exact autExtendsOnce_of_selfComm_once hℓ hM hpm hslimX hG
      (selfComm_once_of_not_isSlim X.E hslimX hSC hslim)

end Extend

/-! ### At `v` -/

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **`π₁(C_v)` is self-commensurating over `G_v`**: [AbsTopII] Cor 3.3 (i) for the `K_v`-core
`C_v` of `X̲_v`; over number fields this is MR8's `HemiCore.hemi_selfComm`. **Proved** (wave 8,
`PrimeStrip/LocalCoreSelfComm.lean`, `pivCoreSelfComm_of_hDGCp`) from the rel-isom-DGC over
finite extensions of `ℚ_p` (`hDGCp`, [LocAn] Thm A) and `j(E_F) ∉ excJ`. **It holds because
`j(E_v) = j(E_F) ∉ excJ`** (so that `C_v` is a `K_v`-core; for initial Θ-data
`DStarCore.j_notMem_excJ`, from `CanLift27ArithNonCMAlgClosed`, IUT I Def 3.1 (d) (`CKu_core`)
and the proved ascent
`CoreAscent.isCoreOf_hemi_baseChange`); for an arbitrary elliptic curve `E` with
exceptional `j` the statement can fail, so it must not be assumed for arbitrary `E`. -/
def PivCoreSelfComm : Prop := HodgeTheater.ExtendAut.SelfComm (prCore (Xv D v).E)

/-- **`[π₁(X_v) : π₁(X̲_v)]` is odd** (a definition, proved in `LocalCoverIndex.lean`,
`pivIndexOdd`): the cover `X̲_v → X_v` of type `(1, ℓ-tors)` has degree a power of `ℓ` (in the
Galois model, `σ ↦ σ(Q_ℓ) − Q_ℓ` maps `Hgp E 1 ⊥ false / Hgp E ℓ M false` into `E[ℓ] / M`, as
`E[ℓ]` is `K_v`-rational). -/
def PivIndexOdd : Prop := Odd (piToOnce (Xv D v)).range.index

/-- **`π₁(E_v ∖ {O})` is slim** (`isSlim_oncePunctured`, with `G_{K_v}` slim). -/
theorem isSlim_pivOnce : IsSlim (Orbicurve.oncePunctured (Xv D v).E).genuinePi1 := by
  letI := padicAlg D v
  haveI : FiniteDimensional ℚ_[pv D v] (Kv D v) :=
    LocalConstruct.finite_padicAlgebra (p := pv D v) rfl
  haveI : CharZero (AlgebraicClosure (Kv D v)) :=
    charZero_of_injective_algebraMap (algebraMap (Kv D v) (AlgebraicClosure (Kv D v))).injective
  haveI := isSlimGk_padic (pv D v) (K := Kv D v) (AlgebraicClosure (Kv D v))
  exact isSlim_oncePunctured (Xv D v).E (AlgebraicClosure (Kv D v))

/-- **`PivAutExtends` from the core `C_v`**: the self-commensuration of `π₁(C_v)` and the oddness
of `[π₁(X_v) : π₁(X̲_v)]` (a theorem, `pivIndexOdd`) give `PivAutExtends D v` (the slimness of
`π₁(E_v ∖ {O})` and of `Gal(\bar{K_v} / K_v)`, curves-jacobian's `isSlim_galoisGroup_padic`,
are proved). -/
theorem pivAutExtends_of_core (hSC : PivCoreSelfComm D v) (hodd : PivIndexOdd D v) :
    PivAutExtends D v := by
  letI := padicAlg D v
  haveI : FiniteDimensional ℚ_[pv D v] (Kv D v) :=
    LocalConstruct.finite_padicAlgebra (p := pv D v) rfl
  obtain ⟨hℓ, hM, hpm⟩ := piToOnce_cond_Xv D v
  exact autExtendsOnce_of_core hℓ hM hpm (isSlim_pivOnce D v)
    (CurvesJacobian.LocAn.isSlim_galoisGroup_padic (pv D v) (Kv D v) _) hSC hodd

end AtV

end PrimeStrip

end Multiradial

end Iut
