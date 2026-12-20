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

* `π₁(C)` is slim (`hslim`),
* `Gal(k̄ / k)` is slim (`hG`; for `k / ℚ_p` finite this is curves-jacobian's
  `isSlim_galoisGroup_padic`, [AbsTopI] Thm 1.7 (ii)),
* `π₁(C)` is self-commensurating over `Gal(k̄ / k)` (`hSC`, `ExtendAut.SelfComm`: two open
  injections of a compact group into `π₁(C)` lying over `Gal(k̄ / k)` up to conjugation by some
  `g` differ by an inner automorphism of `π₁(C)`; [AbsTopII] Cor 3.3 (i), the core property of
  `C`; over number fields this is MR8's `HemiCore.hemi_selfComm`),
* the index `[π₁(E ∖ {O}) : π₁(X)]` is odd (`hodd`; geometrically it is the degree `ℓ` of
  `X̲_v → X_v`).

Then every automorphism `α` of `π₁(X)` preserving `Δ = ker piConstX` extends along `piToOnce` to
a `Δ`-preserving automorphism of `π₁(E ∖ {O})` (`AutExtendsOnce X`). Proof:
`HodgeTheater/ExtendAut.exists_extend` with `P = M = π₁(C)` and `H = π₁(X)` (the twist `g` in
`SelfComm` is what allows `α` to act non-trivially on `Gal(k̄ / k)`) extends `α` to a
`Δ`-preserving `β ∈ Aut(π₁(C))`. Then `β(π₁(E ∖ {O}))` is a subgroup of index `2` containing
`β(π₁(X)) = π₁(X)`, which has odd index in `π₁(E ∖ {O})`; so it contains `π₁(E ∖ {O})`
(`le_map_of_odd_relIndex`), and the same for `β⁻¹`. Hence `β` restricts to `π₁(E ∖ {O})`
(`exists_restrict_of_maps_range`). This replaces the characterisation of `Δ_{X_v}` as the unique
torsion-free index-`2` subgroup of `Δ_{C_v}` by an index count.

**At `v`** (`pivAutExtends_of_core`): `PivAutExtends D v` follows from `PivCoreSlim D v`
(`π₁(C_v)` is slim) and `PivCoreSelfComm D v` (the self-commensuration of `π₁(C_v)` over `G_v`),
the two named debts of `scripts/debts.txt`, and `PivIndexOdd D v` (`[π₁(X_v) : π₁(X̲_v)]` is odd),
which is a theorem (`LocalCoverIndex.lean`, `pivIndexOdd`; there `pivAutExtends_of_core'`). The
slimness of `Gal(\bar{K_v} / K_v)` is proved.
-/

open CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp Belyi Belyi.Anabelian
  Pi1.Orbifold AffOrbicurve Topology Iut.Anabelian Iut.Reconstruction Iut.Reconstruction.HemiGenuine
  Pi1.Profinite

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

end Core

/-! ### The extension -/

section Extend

variable {k : Type} [Field k] [CharZero k] {X : Orbicurve k}

/-- `π₁(X) ↪ π₁(C)`, the composite of `piToOnce` and `piToCore`. -/
lemma piConstX_piToCore_piToOnce (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion)
    (hpm : X.pm = false) (q : X.genuinePi1) :
    prCore X.E (piToCore X.E (piToOnce X q)) = piConstX X q := by
  rw [prCore_apply, piConstX_piToCore]
  exact piConstX_piToOnce hℓ hM hpm q

/-- **Automorphisms of `π₁(X)` extend to `π₁(E ∖ {O})`, given the core `C`** (module docstring):
from the slimness of `π₁(C)` and `Gal(k̄ / k)`, the self-commensuration of `π₁(C)` over
`Gal(k̄ / k)` and the oddness of `[π₁(E ∖ {O}) : π₁(X)]`. -/
theorem autExtendsOnce_of_core (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion) (hpm : X.pm = false)
    (hslim : IsSlim (coreOrb X.E).genuinePi1)
    (hG : IsSlim (kbar (coreOrb X.E) ≃ₐ[k] kbar (coreOrb X.E)))
    (hSC : HodgeTheater.ExtendAut.SelfComm (prCore X.E))
    (hodd : Odd (piToOnce X).range.index) : AutExtendsOnce X := by
  intro α hα
  set j : X.genuinePi1 →* (coreOrb X.E).genuinePi1 := (piToCore X.E).comp (piToOnce X) with hjdef
  have hj : IsOpenEmbedding j :=
    (isOpenEmbedding_piToCore X.E).comp (isOpenEmbedding_piToOnce hℓ hM hpm)
  have hjpr : ∀ q, prCore X.E (j q) = piConstX X q :=
    piConstX_piToCore_piToOnce hℓ hM hpm
  -- `α` as an automorphism of the open subgroup `H = j(π₁(X))` of `π₁(C)`
  obtain ⟨θ, hθ⟩ := exists_rangeEquiv j hj
  let a : j.range ≃ₜ* j.range := θ.symm.trans (α.trans θ)
  have ha_θ : ∀ q, a (θ q) = θ (α q) := fun q => by
    change θ (α (θ.symm (θ q))) = θ (α q)
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hH : IsOpen ((j.range : Subgroup (coreOrb X.E).genuinePi1) :
      Set (coreOrb X.E).genuinePi1) := by
    rw [MonoidHom.coe_range]
    exact hj.isOpen_range
  have hsurj : ∀ ρ : (coreOrb X.E).genuinePi1, ∃ x : j.range,
      prCore X.E (ContinuousMonoidHom.id _ (x : (coreOrb X.E).genuinePi1)) =
        prCore X.E (ContinuousMonoidHom.id _ ρ) := by
    intro ρ
    obtain ⟨q, hq⟩ := piConstX_surjective X (prCore X.E ρ)
    exact ⟨⟨j q, q, rfl⟩, (hjpr q).trans hq⟩
  have ha : ∀ h : j.range,
      prCore X.E (ContinuousMonoidHom.id _ (a h : (coreOrb X.E).genuinePi1)) = 1 ↔
        prCore X.E (ContinuousMonoidHom.id _ (h : (coreOrb X.E).genuinePi1)) = 1 := by
    intro h
    obtain ⟨q, rfl⟩ := θ.surjective h
    change prCore X.E ((a (θ q) : j.range) : (coreOrb X.E).genuinePi1) = 1 ↔
      prCore X.E ((θ q : j.range) : (coreOrb X.E).genuinePi1) = 1
    rw [ha_θ, hθ, hθ, hjpr, hjpr]
    exact hα q
  obtain ⟨β, hβH, hβΔ⟩ := HodgeTheater.ExtendAut.exists_extend
    (ι := ContinuousMonoidHom.id (coreOrb X.E).genuinePi1) (H := j.range) (pr := prCore X.E)
    IsOpenEmbedding.id hslim hG (piConstX_surjective (coreOrb X.E)) (fun y _ _ => ⟨y, rfl⟩) hH
    hsurj hSC a ha
  -- `β` extends `α` on `j(π₁(X))`
  have hβj : ∀ q, β (j q) = j (α q) := fun q => by
    have e := hβH (θ q)
    rw [ha_θ, hθ, hθ] at e
    exact e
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

end Extend

/-! ### At `v` -/

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **`π₁(C_v)` is slim (named debt)**, `C_v = [(E_v ∖ {O}) / {±1}]`: as `π₁(C_K)` over number
fields (`isSlim_piCmod`, from curves-jacobian's `isSlim_ker_hemiCorePr₄`: `Δ_C` is generated by
involutions outside `Δ_X`, `HemiInvolutionGen`, which is stated over number fields only), with
the slimness of `G_v` ([AbsTopI] Thm 1.7 (ii)). -/
def PivCoreSlim : Prop := IsSlim (coreOrb (Xv D v).E).genuinePi1

/-- **`π₁(C_v)` is self-commensurating over `G_v` (named debt)**: [AbsTopII] Cor 3.3 (i) for the
`K_v`-core `C_v` of `X̲_v`; over number fields this is MR8's `HemiCore.hemi_selfComm` (from the
existence half of the rel-isom-DGC and the core property [CanLift] Prop 2.7); over `K_v` it
should follow in the same way from the rel-isom-DGC over finite extensions of `ℚ_p` ([LocAn]
Thm A), once the cover machinery of `Cusp/CoverIsoDGC.lean` is available over `p`-adic fields. -/
def PivCoreSelfComm : Prop := HodgeTheater.ExtendAut.SelfComm (prCore (Xv D v).E)

/-- **`[π₁(X_v) : π₁(X̲_v)]` is odd** (a definition, proved in `LocalCoverIndex.lean`,
`pivIndexOdd`): the cover `X̲_v → X_v` of type `(1, ℓ-tors)` has degree a power of `ℓ` (in the
Galois model, `σ ↦ σ(Q_ℓ) − Q_ℓ` maps `Hgp E 1 ⊥ false / Hgp E ℓ M false` into `E[ℓ] / M`, as
`E[ℓ]` is `K_v`-rational). -/
def PivIndexOdd : Prop := Odd (piToOnce (Xv D v)).range.index

/-- **`PivAutExtends` from the core `C_v`**: the slimness and self-commensuration of `π₁(C_v)`
and the oddness of `[π₁(X_v) : π₁(X̲_v)]` (a theorem, `pivIndexOdd`) give `PivAutExtends D v` (the
slimness of `Gal(\bar{K_v} / K_v)` is curves-jacobian's `isSlim_galoisGroup_padic`). -/
theorem pivAutExtends_of_core (hslim : PivCoreSlim D v) (hSC : PivCoreSelfComm D v)
    (hodd : PivIndexOdd D v) : PivAutExtends D v := by
  letI := padicAlg D v
  haveI : FiniteDimensional ℚ_[pv D v] (Kv D v) :=
    LocalConstruct.finite_padicAlgebra (p := pv D v) rfl
  obtain ⟨hℓ, hM, hpm⟩ := piToOnce_cond_Xv D v
  exact autExtendsOnce_of_core hℓ hM hpm hslim
    (CurvesJacobian.LocAn.isSlim_galoisGroup_padic (pv D v) (Kv D v) _) hSC hodd

end AtV

end PrimeStrip

end Multiradial

end Iut
