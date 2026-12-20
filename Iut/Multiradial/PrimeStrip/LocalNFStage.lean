/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.LocalNFPoints

/-!
# Step (c) of `FieldLiftEtAlg`: `LocalNFConj` from the `\bar{ℚ}`-descent of NF-points and the
local NF-stage reconstruction (MR9 wave 7, track C)

The named debt `LocalNFConj p k E₀` (`LocalOpenBridge.lean`; the local [AbsTopIII] Thm 1.9 (e) for
`(E₀ ∖ {O})_k`, `k/ℚ_p` finite, `E₀` over a number field `K₀ ⊆ k`) asks that every automorphism `αX`
of the Galois model `Π_X` of `(E₀ ∖ {O})_k` preserving the geometric subgroup has the conjugation
property on `\bar{ℚ}` (`NFConj`). Mochizuki's proof ([AbsTopIII] Thm 1.9 over a sub-`p`-adic field,
`Topics in Absolute Anabelian Geometry III.txt` l.2109–2199) has two independent parts:

1. **(a)/(b): the NF-points are preserved.** The decomposition groups of the NF-points are the
   decomposition groups of the cusps of the Belyi cuspidalisations ([AbsTopII] Cor 3.7, 3.8), so an
   automorphism maps them to decomposition groups of points (proved, `map_mem_ptDecomps_padic_aut`,
   from the rel-isom-DGC over `p`-adic fields), and these points are again NF-points (the
   `\bar{ℚ}`-descent of the covers of `ℙ¹ ∖ {0, 1, ∞}` produced by Cor 3.8 (d); not available).
2. **(b)–(e): the NF-stage reconstruction.** Given 1, the Kummer classes of the NF-rational
   functions, their valuations at the NF-points and the cusp synchronisation reconstruct the
   NF-portion `\bar{ℚ}(X)` with its `Π_X`-action functorially (the local form of the Thm19 chain
   `RecTripleIso` → `nfRingEquiv` → `nfConst_galois` → `gkIso_eq_conj`), which gives `NFConj`.

This file separates the two parts into two named debts and proves the debt of step (c) from them.
Neither is a restatement of it: the first is about decomposition groups only (no fields), the
second is the debt of step (c) restricted to NF-point preserving automorphisms (formally weaker:
implied by `LocalNFConj`, see `localNFStageConj_of_localNFConj`; it still contains the whole
local NF-stage chain, i.e. the hard part of step (c) moved into it, it did not shrink):

* **`AutPreservesNFPoints p k E₀`** (named debt, part 1 minus what is proved): a `Δ`-preserving
  automorphism `Φ` of `Π_U` of `(E₀ ∖ {O})_k` maps the decomposition group `D` of an NF-point
  to that of an NF-point *provided* `Φ(D)` is the decomposition group of a closed point. The
  proviso is the proved first half (`map_mem_ptDecomps_padic_aut`), so the debt is exactly the
  `\bar{ℚ}`-descent of the image point.
* **`LocalNFStageConj p k E₀`** (named debt, part 2): `NFConj` for those `Δ`-preserving `αX` which,
  transported to `Π_U` along *every* `Δ`-matching identification `Ψ : Π_X ≃ₜ* Π_U` (one exists:
  `exists_galoisModelBridge`, so the premise is not vacuous), permute the NF-point decomposition
  groups. It is the debt of step (c) restricted to NF-point preserving automorphisms, i.e.
  formally weaker (implied by `LocalNFConj`, see `localNFStageConj_of_localNFConj`); it still
  contains the whole local NF-stage chain; it does not imply the debt of step (c) without part 1.
* **`localNFConj_of_autPreservesNFPoints`**: the two debts, the rel-isom-DGC over `p`-adic fields
  and `E₀[2]` rational give the debt of step (c): for a `Δ`-matching `Ψ`, the transport
  `Φ = Ψ⁻¹ ∘ αX ∘ Ψ` and its inverse map NF-points to points (first half of (b)), hence to
  NF-points (`AutPreservesNFPoints`), so `Φ` permutes them.
* At `v`: `AutPreservesNFPointsAt D v`, `LocalNFStageConjAt D v` (instances at `K_v`, `E_K`),
  `localNFConjAt_of_autPreservesNFPoints`, and **`fieldLiftEtAlg_of_autPreservesNFPoints(_good)`**:
  the field statement at `v` from the two wave-5 inputs of step (a), the rel-isom-DGC over `p`-adic
  fields and the two debts of step (c) at `v`.

**Not proved here:** neither debt. The local NF-stage chain (part 2) needs the Thm19 files over
`k/ℚ_p` with points restricted to NF-points (`Plans/MR9Plan.md`, "Wave 6", "Wave 7").
-/

open CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp Belyi Belyi.Anabelian
  Pi1.Orbifold AffOrbicurve Topology KummerTheory KummerTheory.Curve Iut.Anabelian
  Iut.Reconstruction Iut.Reconstruction.Thm19 Iut.Reconstruction.HemiGenuine

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

/-! ### The two debts and the reduction (generic) -/

section Generic

/-- **Step (b), second half: the `\bar{ℚ}`-descent of the image points (named debt)**: for every
`Δ`-preserving automorphism `Φ` of `Π_U` of `(E₀ ∖ {O})_k` (`k/ℚ_p` finite, `E₀` over a number
field `K₀ ⊆ k`) and every decomposition group `D` of an NF-point, if `Φ(D)` is the decomposition
group of a closed point (which `map_mem_ptDecomps_padic_aut` proves, from MR7), then that point
is an NF-point. Mathematically: the open `U_{X₂}` of [AbsTopII] Cor 3.8 (d) (`BelyiCuspSpecPadic`)
is again defined over a number field (descent of the finite covers of `ℙ¹ ∖ {0, 1, ∞}`
from `\bar{k}` to `\bar{ℚ}`, finiteness of the `Isom` scheme of hyperbolic curves);
[AbsTopII] Cor 3.7 (a). -/
def AutPreservesNFPoints (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] {K₀ : Type} [Field K₀] [NumberField K₀]
    [Algebra K₀ k]
    (E₀ : WeierstrassCurve K₀) [E₀.IsElliptic] : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω] [CharZero Ω]
    [IsSlimGk k Ω]
    (Φ : (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi ≃ₜ*
      (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi),
    (∀ x, (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (Φ x) = 1 ↔
      (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr x = 1) →
    ∀ D ∈ ptDecompsNF Ω (compl_XEK_nonempty k E₀),
      D.map Φ.toMulEquiv.toMonoidHom ∈ ptDecomps Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀) →
        D.map Φ.toMulEquiv.toMonoidHom ∈ ptDecompsNF Ω (compl_XEK_nonempty k E₀)

/-- **The local NF-stage reconstruction, `\bar{ℚ}`-form (named debt)**: every automorphism `αX` of
the Galois model of `(E₀ ∖ {O})_k` preserving the geometric subgroup *and permuting the NF-points*
(for every `Δ`-matching identification `Ψ` of the Galois model with `Π_U` of `(E₀ ∖ {O})_k`, the
transport `Ψ⁻¹ ∘ αX ∘ Ψ` maps exactly the NF-point decomposition groups to NF-point decomposition
groups) has the conjugation property on `\bar{ℚ}` (`NFConj`). This is the local form of the Thm19
chain on NF-stages (NF-Kummer classes, valuations at NF-points, cusp synchronisation,
`recTripleIso`, `nfRingEquiv`, `nfConst_galois`, `gkIso_eq_conj`), whose point input is the
NF-point preservation. It is the debt of step (c) restricted to NF-point preserving automorphisms
(`localNFStageConj_of_localNFConj`). -/
def LocalNFStageConj (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] {K₀ : Type} [Field K₀] [NumberField K₀]
    [Algebra K₀ k]
    (E₀ : WeierstrassCurve K₀) [E₀.IsElliptic] : Prop :=
  ∀ αX : Pi (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) ≃ₜ*
      Pi (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))),
    (∀ q, piToGk (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) (αX q) = 1 ↔
      piToGk (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) q = 1) →
    (∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω] [CharZero Ω]
      [IsSlimGk k Ω]
      (Ψ : Pi (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) ≃ₜ*
        (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi),
      (∀ q, (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (Ψ q) = 1 ↔
        piToGk (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) q = 1) →
      ∀ D : Subgroup (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi,
        D.map (Ψ.symm.trans (αX.trans Ψ)).toMulEquiv.toMonoidHom ∈
            ptDecompsNF Ω (compl_XEK_nonempty k E₀) ↔
          D ∈ ptDecompsNF Ω (compl_XEK_nonempty k E₀)) →
    NFConj (E₀.map (algebraMap K₀ k)) αX

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] {K₀ : Type} [Field K₀] [NumberField K₀] [Algebra K₀ k]
  (E₀ : WeierstrassCurve K₀) [E₀.IsElliptic]

/-- **`LocalNFStageConj` is weaker than the debt of step (c)** (it only asks `NFConj` for the
NF-point preserving automorphisms). -/
theorem localNFStageConj_of_localNFConj (h : LocalNFConj p k E₀) : LocalNFStageConj p k E₀ :=
  fun αX hαX _ => h αX hαX

/-- **A `Δ`-matching identification of the Galois model with `Π_U` exists** (`genuinePi1HemiXEquiv`,
then `exists_piEquiv_once_bcExt`): the premise of `LocalNFStageConj` is not vacuous. -/
theorem exists_galoisModelBridge (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic k Ω] [CharZero Ω] [IsSlimGk k Ω] :
    ∃ Ψ : Pi (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) ≃ₜ*
        (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi,
      ∀ q, (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (Ψ q) = 1 ↔
        piToGk (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) q = 1 := by
  obtain ⟨Ψ₁, hΨ₁⟩ := exists_piEquiv_once_bcExt E₀ Ω (E₀.map (algebraMap K₀ k)) rfl
  refine ⟨(genuinePi1HemiXEquiv (E₀.map (algebraMap K₀ k))).symm.trans Ψ₁, fun q => ?_⟩
  have h1 := hΨ₁ ((genuinePi1HemiXEquiv (E₀.map (algebraMap K₀ k))).symm q)
  have h2 := piConstX_eq_one_iff (E₀.map (algebraMap K₀ k))
    ((genuinePi1HemiXEquiv (E₀.map (algebraMap K₀ k))).symm q)
  exact h1.trans (h2.trans (iff_of_eq (congrArg (· = 1)
    (congrArg (piToGk (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))))
      (ContinuousMulEquiv.apply_symm_apply (genuinePi1HemiXEquiv (E₀.map (algebraMap K₀ k)))
        q)))))

/-- **Step (c) from the two debts**: the `\bar{ℚ}`-descent of the image points
(`AutPreservesNFPoints`) and the local NF-stage reconstruction (`LocalNFStageConj`), with the
rel-isom-DGC over the finite extensions of `ℚ_p` (for the proved first half of step (b),
`map_mem_ptDecomps_padic_aut`) and `E₀[2]` rational, give the debt of step (c). -/
theorem localNFConj_of_autPreservesNFPoints
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} p fun L _ _ ↦ RelIsomDGC.Exists L)
    (hE : E₀.Ψ₂Sq.Splits) (hA : AutPreservesNFPoints p k E₀) (hB : LocalNFStageConj p k E₀) :
    LocalNFConj p k E₀ := by
  unfold LocalNFConj AutNFConj
  intro αX hαX
  refine hB αX hαX fun Ω _ _ _ _ _ _ Ψ hΨ D => ?_
  -- a `Δ`-preserving automorphism of `Π_U` maps NF-points to NF-points
  have fwd : ∀ (Φ : (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi ≃ₜ*
      (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi),
      (∀ x, (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (Φ x) = 1 ↔
        (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr x = 1) →
      ∀ D ∈ ptDecompsNF Ω (compl_XEK_nonempty k E₀),
        D.map Φ.toMulEquiv.toMonoidHom ∈ ptDecompsNF Ω (compl_XEK_nonempty k E₀) :=
    fun Φ hΦ D hD => hA Ω Φ hΦ D hD (map_mem_ptDecomps_padic_aut p hDGCp hE Φ hΦ hD)
  let Φ := Ψ.symm.trans (αX.trans Ψ)
  have hΦ : ∀ q, Φ (Ψ q) = Ψ (αX q) := fun q => by
    change Ψ (αX (Ψ.symm (Ψ q))) = Ψ (αX q)
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hΦΔ : ∀ x, (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (Φ x) = 1 ↔
      (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr x = 1 := fun x => by
    obtain ⟨q, rfl⟩ := Ψ.surjective x
    rw [hΦ, hΨ, hΨ]
    exact hαX q
  have hΦΔ' : ∀ x,
      (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (Φ.symm x) = 1 ↔
        (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr x = 1 := fun x => by
    obtain ⟨y, rfl⟩ := Φ.surjective x
    rw [ContinuousMulEquiv.symm_apply_apply]
    exact (hΦΔ y).symm
  refine ⟨fun h => ?_, fwd Φ hΦΔ D⟩
  have h' := fwd Φ.symm hΦΔ' (D.map Φ.toMulEquiv.toMonoidHom) h
  have e : (D.map Φ.toMulEquiv.toMonoidHom).map Φ.symm.toMulEquiv.toMonoidHom = D := by
    rw [Subgroup.map_map]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change Φ.symm (Φ y) ∈ D
      rwa [ContinuousMulEquiv.symm_apply_apply]
    · intro hx
      exact ⟨x, hx, ContinuousMulEquiv.symm_apply_apply Φ x⟩
  rwa [e] at h'

end Generic

/-! ### At `v` -/

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **The named debt `AutPreservesNFPoints` at `v`**: for `K_v / ℚ_{p_v}` and the curve `E_K` of
`X̲_K` over the number field `K`. -/
abbrev AutPreservesNFPointsAt : Prop :=
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  AutPreservesNFPoints (pv D v) (Kv D v) D.orb.XKu.E

/-- **The named debt `LocalNFStageConj` at `v`**: for `K_v / ℚ_{p_v}` and the curve `E_K` of `X̲_K`
over the number field `K`. -/
abbrev LocalNFStageConjAt : Prop :=
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  LocalNFStageConj (pv D v) (Kv D v) D.orb.XKu.E

set_option maxHeartbeats 1000000 in
-- unifying the generic statement with `K_v`, `E_K` unfolds the completion `K_v`
/-- **Step (c) at `v` from the two debts at `v`** (`E_K[2]` is rational: `splits_Ψ₂Sq_XKu`). -/
theorem localNFConjAt_of_autPreservesNFPoints
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} (pv D v) fun L _ _ ↦ RelIsomDGC.Exists L)
    (hA : AutPreservesNFPointsAt D v) (hB : LocalNFStageConjAt D v) : LocalNFConjAt D v := by
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  exact localNFConj_of_autPreservesNFPoints (pv D v) (Kv D v) (K₀ := D.Kt) D.orb.XKu.E hDGCp
    (splits_Ψ₂Sq_XKu D) hA hB

/-- **The field statement at `v` from step (c) reduced**: the inputs of step (a), the rel-isom-DGC
over `p`-adic fields, and the two debts of step (c) at `v`. -/
theorem fieldLiftEtAlg_of_autPreservesNFPoints (hΔ : DeltaCharacteristicEt D v)
    (hext : PivAutExtends D v)
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} (pv D v) fun L _ _ ↦ RelIsomDGC.Exists L)
    (hA : AutPreservesNFPointsAt D v) (hB : LocalNFStageConjAt D v) : FieldLiftEtAlg D v :=
  fieldLiftEtAlg_of_localNFConj D v hΔ hext (localNFConjAt_of_autPreservesNFPoints D v hDGCp hA hB)

/-- **At `v ∉ V^bad`** (`Δ`-characteristicity for the profinite `Π_v`). -/
theorem fieldLiftEtAlg_of_autPreservesNFPoints_good (hv : v ∉ D.VBad)
    (hΔ : DeltaCharacteristic D v) (hext : PivAutExtends D v)
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} (pv D v) fun L _ _ ↦ RelIsomDGC.Exists L)
    (hA : AutPreservesNFPointsAt D v) (hB : LocalNFStageConjAt D v) : FieldLiftEtAlg D v :=
  fieldLiftEtAlg_of_localNFConj_good D v hv hΔ hext
    (localNFConjAt_of_autPreservesNFPoints D v hDGCp hA hB)

end AtV

end PrimeStrip

end Multiradial

end Iut
