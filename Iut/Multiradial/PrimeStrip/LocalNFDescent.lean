/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.LocalCoreSelfComm
import Iut.Reconstruction.Thm19.DecompIsoAutGen

/-!
# Step (b), second half: `AutPreservesNFPoints` from the comparison with `K₁ = \bar{ℚ} ∩ k`
(MR9 wave 10, track B)

The named debt `AutPreservesNFPoints p k E₀` (`PrimeStrip/LocalNFStage.lean`) asks that a
`Δ`-preserving automorphism `Φ` of `Π_U` of `X = (E₀ ∖ {O})_k` (`k/ℚ_p` finite, `E₀` over a number
field `K₀ ⊆ k`) maps the decomposition groups of the NF-points to decomposition groups of
NF-points. Over `k` itself the proved [AbsTopIII] Thm 1.9 (a) (`map_mem_ptDecomps_padic_aut`) only
gives decomposition groups of closed points: the open `U_{X₂}` of [AbsTopII] Cor 3.8 (d) is not
known to be defined over a number field.

**The route here.** Let `K₁ = \bar{ℚ} ∩ k` (the algebraic closure of `ℚ` in `k`, a henselian
sub-`p`-adic field containing `K₀`). Over `K₁` every closed point of `X_{K₁}` is an NF-point, so the
descent problem disappears there, and the generic [AbsTopIII] Thm 1.9 (a)
(`map_mem_ptDecomps_aut_gen`, `Thm19/DecompIsoAutGen.lean`; curves-jacobian's generic
Cor 3.8 `cor38_exists_of_data`) holds over `K₁` with the rel-isom-DGC over the finite extensions
of `K₁` as its only input. The comparison of `Π_{X_k}` with `Π_{X_{K₁}}` then transports `Φ`:

* **`NFHenselComparison p k E₀`** (named debt, standard theorems; no anabelian geometry, no
  automorphism): there are a subfield `K₁ ⊇ K₀` of `k` and an algebraic closure `Ω₁` of `K₁`
  (with `G_{K₁}` slim and the mod-`3` cyclotomic character without finite exponent on open
  subgroups) and an isomorphism `c : Π_{X_k} ≃ₜ* Π_{X_{K₁}}` matching `Δ`, mapping the
  decomposition groups of the NF-points of `X_k` to those of the NF-points of `X_{K₁}`, and such
  that `c⁻¹` maps the decomposition group of *every* closed point of `X_{K₁}` to that of an
  NF-point of `X_k`. For `K₁ = \bar{ℚ} ∩ k`, `Ω₁ = \bar{ℚ} ⊆ Ω` and `c` the restriction map
  `Gal(Ω(X)^{U}/k(X)) → Gal(\bar{ℚ}(X)^{U}/K₁(X))` this is: `G_k ≅ G_{K₁}` (`K₁` is henselian with
  completion `k`, Krasner's lemma; so `G_{K₁}` is slim and has the cyclotomic property of `G_k`);
  `Δ_{U_Ω} ≅ Δ_{U_{\bar{ℚ}}}` (invariance of the geometric fundamental group of a curve under an
  extension of algebraically closed fields of characteristic `0`, [SGA1] Exp. XIII Cor. 2.12, 4.6
  / Exp. X Cor. 1.8 — this is the `\bar{ℚ}`-descent of finite étale covers, e.g. of the Belyi
  covers of `ℙ¹ ∖ {0, 1, ∞}`); and the decomposition groups of a point `y ∈ X(\bar{ℚ})` and of
  its image in `X(Ω)` correspond (`k(y) = k·K₁(y)`, `G_{k(y)} ≅ G_{K₁(y)}`). The closed points of
  `X_{K₁}` are `\bar{ℚ}`-points, i.e. NF-points of `X_k`.
* **`SubPadicDGC k`** (named debt, the literature theorem of `hDGC`/`hDGCp`): the existence half of
  the rel-isom-DGC over every subfield of `k` and its finite extensions (sub-`p`-adic fields;
  [LocAn] Thm A, [Mzk5] Thm 4.12 are stated for sub-`p`-adic fields; lead decision of wave 2,
  "widen the DGC debt to sub-`p`-adic fields").
* **`autPreservesNFPoints_of_nfHenselComparison`** (proved): the two debts and `E₀[2]` rational
  give `AutPreservesNFPoints p k E₀`; in fact the stronger statement without the proviso that
  `Φ(D)` is a point decomposition group. Proof: `Φ₁ = c ∘ Φ ∘ c⁻¹` is a `Δ`-preserving automorphism
  of `Π_{X_{K₁}}`; it maps `c(D)` (an NF-point decomposition group of `X_{K₁}`) to the
  decomposition group of a closed point of `X_{K₁}` (`map_mem_ptDecomps_aut_gen` over `K₁`), and
  `c⁻¹` of that is an NF-point decomposition group of `X_k`.
* At `v`: `NFHenselComparisonAt D v`, `autPreservesNFPointsAt_of_nfHenselComparison`, and
  **`fieldLiftEtAlg_of_nfHenselComparison_hj(_good)`**: the field statement at `v` with the input
  `AutPreservesNFPointsAt` replaced by `SubPadicDGC (K_v)` and `NFHenselComparisonAt D v`.

**What moved and what is new.** The `\bar{ℚ}`-descent of covers is now the standard invariance of
`π₁` under `\bar{ℚ} ⊆ Ω` (inside `NFHenselComparison`), stated for the natural comparison map,
with no automorphism and no Belyi cuspidalisation; the finiteness of `Isom` schemes is not needed
(the descent of the morphism `U_{X₂} ⊆ X` is replaced by working over `K₁`). The anabelian part
(Belyi cuspidalisation of an automorphism) is proved over `K₁` from `SubPadicDGC`.
**Not proved:** `NFHenselComparison`, `SubPadicDGC`.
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

/-- **The rel-isom-DGC over the sub-`p`-adic subfields of `k` (named debt)**: for every subfield
`K₁` of `k` (a field with `K₁ → k`), the existence half of the rel-isom-DGC holds over every finite
extension of `K₁` (`RelIsomDGCFin K₁`). These fields are sub-`p`-adic when `k/ℚ_p` is finite; the
statement is [LocAn] Thm A / [Mzk5] Thm 4.12 (stated for sub-`p`-adic fields), the literature
theorem of `hDGC` (number fields) and `hDGCp` (finite extensions of `ℚ_p`). -/
def SubPadicDGC (k : Type) [Field k] : Prop :=
  ∀ (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra K₁ k], RelIsomDGCFin K₁

/-- **The comparison of `Π_{X_k}` with `Π_{X_{K₁}}`, `K₁ = \bar{ℚ} ∩ k` (named debt)**: for
`X = (E₀ ∖ {O})`, `E₀` over a number field `K₀ ⊆ k`, `k/ℚ_p` finite, and every algebraic closure
`Ω` of `k`, there are a field `K₁ ⊇ K₀` with `K₁ → k`, an algebraic closure `Ω₁` of `K₁` (`G_{K₁}`
slim, `CycNoExponent K₁ Ω₁ 3`) and `c : Π_{X_k} ≃ₜ* Π_{X_{K₁}}` such that `c` matches the
geometric subgroups, maps NF-point decomposition groups of `X_k` to NF-point decomposition groups
of `X_{K₁}`, and `c⁻¹` maps every closed point decomposition group of `X_{K₁}` to an NF-point
decomposition group of `X_k`. True for `K₁ = \bar{ℚ} ∩ k` and the restriction map: `G_k ≅ G_{K₁}`
(henselian `K₁`, Krasner), invariance of the geometric `π₁` of curves under `\bar{ℚ} ⊆ Ω` in
characteristic `0` ([SGA1] XIII 2.12, 4.6; X 1.8), functoriality of decomposition groups. -/
def NFHenselComparison (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] {K₀ : Type} [Field K₀] [NumberField K₀]
    [Algebra K₀ k] (E₀ : WeierstrassCurve K₀) [E₀.IsElliptic] : Prop :=
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω] [CharZero Ω]
    [IsSlimGk k Ω],
    ∃ (K₁ : Type) (_ : Field K₁) (_ : CharZero K₁) (_ : Algebra K₀ K₁) (_ : Algebra K₁ k)
      (Ω₁ : Type) (_ : Field Ω₁) (_ : Algebra K₁ Ω₁) (_ : IsAlgClosed Ω₁)
      (_ : Algebra.IsAlgebraic K₁ Ω₁) (_ : CharZero Ω₁) (_ : IsSlimGk K₁ Ω₁)
      (_ : CurvesJacobian.CuspChar.CycNoExponent K₁ Ω₁ 3)
      (c : (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi ≃ₜ*
        (arithmeticExt Ω₁ (hypCurveXK K₁ E₀) (compl_XEK_nonempty K₁ E₀)).Pi),
      (∀ x, (arithmeticExt Ω₁ (hypCurveXK K₁ E₀) (compl_XEK_nonempty K₁ E₀)).pr (c x) = 1 ↔
        (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr x = 1) ∧
      (∀ D ∈ ptDecompsNF Ω (compl_XEK_nonempty k E₀),
        D.map c.toMulEquiv.toMonoidHom ∈ ptDecompsNF Ω₁ (compl_XEK_nonempty K₁ E₀)) ∧
      ∀ D₁ ∈ ptDecomps Ω₁ (hypCurveXK K₁ E₀) (compl_XEK_nonempty K₁ E₀),
        D₁.map c.symm.toMulEquiv.toMonoidHom ∈ ptDecompsNF Ω (compl_XEK_nonempty k E₀)

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] {K₀ : Type} [Field K₀] [NumberField K₀] [Algebra K₀ k]
  (E₀ : WeierstrassCurve K₀) [E₀.IsElliptic]

/-- **Step (b), second half, from the comparison with `K₁ = \bar{ℚ} ∩ k`**: the rel-isom-DGC over
the subfields of `k` (`SubPadicDGC`), `E₀[2]` rational and the comparison `NFHenselComparison`
give `AutPreservesNFPoints p k E₀` (even without its proviso: `Φ(D)` is an NF-point decomposition
group for every NF-point decomposition group `D`). -/
theorem autPreservesNFPoints_of_nfHenselComparison (hDGCs : SubPadicDGC k)
    (hE : E₀.Ψ₂Sq.Splits) (hC : NFHenselComparison p k E₀) : AutPreservesNFPoints p k E₀ := by
  intro Ω _ _ _ _ _ _ Φ hΦ D hD _
  obtain ⟨K₁, _, _, _, _, Ω₁, _, _, _, _, _, _, _, c, hcΔ, hcNF, hcPt⟩ := hC Ω
  let Φ₁ := c.symm.trans (Φ.trans c)
  have hΦ₁ : ∀ y,
      (arithmeticExt Ω₁ (hypCurveXK K₁ E₀) (compl_XEK_nonempty K₁ E₀)).pr (Φ₁ y) = 1 ↔
        (arithmeticExt Ω₁ (hypCurveXK K₁ E₀) (compl_XEK_nonempty K₁ E₀)).pr y = 1 := fun y => by
    have e := hcΔ (c.symm y)
    rw [ContinuousMulEquiv.apply_symm_apply] at e
    exact (hcΔ (Φ (c.symm y))).trans ((hΦ (c.symm y)).trans e.symm)
  have h2 := hcPt _ (map_mem_ptDecomps_aut_gen (hDGCs K₁) hE Φ₁ hΦ₁ (hcNF D hD))
  have e : ((D.map c.toMulEquiv.toMonoidHom).map Φ₁.toMulEquiv.toMonoidHom).map
      c.symm.toMulEquiv.toMonoidHom = D.map Φ.toMulEquiv.toMonoidHom := by
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      change Φ x = c.symm (c (Φ (c.symm (c x))))
      rw [ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨Φ₁ (c x), ⟨c x, ⟨x, hx, rfl⟩, rfl⟩, ?_⟩
      change c.symm (c (Φ (c.symm (c x)))) = Φ x
      rw [ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply]
  rwa [e] at h2

end Generic

/-! ### At `v` -/

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **The named debt `NFHenselComparison` at `v`**: for `K_v / ℚ_{p_v}` and the curve `E_K` of
`X̲_K` over the number field `K` (`K₁ = \bar{ℚ} ∩ K_v`). -/
abbrev NFHenselComparisonAt : Prop :=
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  NFHenselComparison (pv D v) (Kv D v) D.orb.XKu.E

set_option maxHeartbeats 1000000 in
-- unifying the generic statement with `K_v`, `E_K` unfolds the completion `K_v`
/-- **`AutPreservesNFPointsAt D v` from the comparison at `v`** and the rel-isom-DGC over the
subfields of `K_v` (`E_K[2]` is rational: `splits_Ψ₂Sq_XKu`). -/
theorem autPreservesNFPointsAt_of_nfHenselComparison (hDGCs : SubPadicDGC (Kv D v))
    (hC : NFHenselComparisonAt D v) : AutPreservesNFPointsAt D v := by
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  exact autPreservesNFPoints_of_nfHenselComparison (pv D v) (Kv D v) (K₀ := D.Kt) D.orb.XKu.E
    hDGCs (splits_Ψ₂Sq_XKu D) hC

/-- **The field statement at `v` without the input `AutPreservesNFPointsAt`**
(`fieldLiftEtAlg_of_autPreservesNFPoints_hj` with
`autPreservesNFPointsAt_of_nfHenselComparison`). -/
theorem fieldLiftEtAlg_of_nfHenselComparison_hj (hΔ : DeltaCharacteristicEt D v)
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} (pv D v) fun L _ _ ↦ RelIsomDGC.Exists L)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (hDGCs : SubPadicDGC (Kv D v))
    (hC : NFHenselComparisonAt D v) (hB : LocalNFStageConjAt D v) : FieldLiftEtAlg D v :=
  fieldLiftEtAlg_of_autPreservesNFPoints_hj D v hΔ hDGCp hj
    (autPreservesNFPointsAt_of_nfHenselComparison D v hDGCs hC) hB

/-- **At `v ∉ V^bad`**, without the input `AutPreservesNFPointsAt`. -/
theorem fieldLiftEtAlg_of_nfHenselComparison_hj_good (hv : v ∉ D.VBad)
    (hΔ : DeltaCharacteristic D v)
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} (pv D v) fun L _ _ ↦ RelIsomDGC.Exists L)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (hDGCs : SubPadicDGC (Kv D v))
    (hC : NFHenselComparisonAt D v) (hB : LocalNFStageConjAt D v) : FieldLiftEtAlg D v :=
  fieldLiftEtAlg_of_autPreservesNFPoints_hj_good D v hv hΔ hDGCp hj
    (autPreservesNFPointsAt_of_nfHenselComparison D v hDGCs hC) hB

end AtV

end PrimeStrip

end Multiradial

end Iut
