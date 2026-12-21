/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.LocalNFStage
import Iut.Reconstruction.Thm19.NFConjAssembly
import Iut.Reconstruction.Thm19.NFModelE

/-!
# The local NF-stage debt from the Kummer-compatible constants (MR9 wave 8, track B)

The named debt of the local NF-stage chain (`LocalNFStage.lean`) asks `NFConj` (the conjugation
property on `\bar{ℚ}`) for the `Δ`-preserving, NF-point permuting automorphisms `αX` of the Galois
model of `(E₀ ∖ {O})_k`, `k/ℚ_p` finite. In the global chain of [AbsTopIII] Thm 1.9 the last two
steps are the Galois equivariance on the constants (`nfConst_galois`) and the restriction to the
constants (`kbarRestrict`). They are proved here over `k/ℚ_p` (`Thm19/NFConjAssembly.lean`), so the
debt is reduced to the output of the steps before them:

* **`LocalNFConstKummer p k E₀`** (new named debt): for every such `αX` there are a colimit map
  `H` of `lim→_V H¹(Π_V, Ẑ(1))` intertwining the stage conjugations along `αX`
  (`StageConjEquivariant`) and an automorphism `σ` of `\bar{ℚ}` with `κ(σ c) = H (κ c)` for the
  Kummer classes of the algebraic numbers `c ≠ 0` (`KummerConstCompat`, NF-model `nfModelEMap`).
  In the global chain `H` is `h1LimCycloEquiv` (stage-equivariant by `h1Congr_stageConj`) and `σ`
  is `nfRingEquiv` on the constants (`kummerNF_nfRingEquiv`); locally these are the lift data
  over NF-stages and the local `RecTripleIso`, i.e. the hard part of the local NF-stage chain:
  **that content moved into the new debt, it did not shrink.** The new debt is not formally weaker
  than the debt it replaces (it asks for `H`, which `NFConj` does not provide).
* **`localNFStageConj_of_localNFConstKummer`** (proved): the new debt implies the old one
  (`exists_qbarConj_of_kummerConstCompat`, with `k` torally Kummer-faithful,
  `isTorallyKummerFaithful_of_finite_padic`).
* `localNFConstKummer_of_ringEquiv` (proved): a ring automorphism `ψ` of the NF-portion
  `\bar{ℚ}(x, y)` with `κ(ψ f) = H (κ f)` for all NF-rational units (the form in which the global
  `RecTripleIso` chain produces it, `kummerNF_nfRingEquiv`) suffices
  (`kummerConstCompat_qbarRestrict`).
* At `v`: `LocalNFConstKummerAt D v` and `localNFStageConjAt_of_localNFConstKummerAt`.
-/

open CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Kummer CurvesJacobian.Cusp
  Belyi Belyi.Anabelian Pi1.Orbifold AffOrbicurve Topology KummerTheory KummerTheory.Curve
  Iut.Anabelian Iut.Reconstruction Iut.Reconstruction.Thm19 Iut.Reconstruction.HemiGenuine

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

section Generic

/-- **The local NF-stage chain up to the constants (named debt)**: for every automorphism `αX` of
the Galois model of `(E₀ ∖ {O})_k` (`k/ℚ_p` finite, `E₀` over a number field `K₀ ⊆ k`) preserving
the geometric subgroup and permuting the NF-points (the premise of the local NF-stage debt), there
are a map `H` of the colimit `lim→_V H¹(Π_V, Ẑ(1))` intertwining the stage conjugations along `αX`
and an automorphism `σ` of `\bar{ℚ}` compatible with `H` on the Kummer classes of the algebraic
numbers (NF-model `\bar{ℚ}(x, y)`, `nfModelEMap`). Globally: `h1LimCycloEquiv` with
`h1Congr_stageConj`, and `nfRingEquiv` on the constants ([AbsTopIII] Thm 1.9 (d), (e), the local
lift data and `RecTripleIso` over the NF-stages). -/
def LocalNFConstKummer (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k]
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
    ∃ (H : H1Lim (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) →*
        H1Lim (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))))
      (σ : algebraicClosure ℚ (FFClosure (curveE (E₀.map (algebraMap K₀ k)))) ≃+*
        algebraicClosure ℚ (FFClosure (curveE (E₀.map (algebraMap K₀ k))))),
      StageConjEquivariant (transcendental_xN (E₀.map (algebraMap K₀ k))) αX.toMulEquiv H ∧
        KummerConstCompat (nfModelEMap (k := k) E₀) H σ

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] {K₀ : Type} [Field K₀] [NumberField K₀] [Algebra K₀ k]
  (E₀ : WeierstrassCurve K₀) [E₀.IsElliptic]

/-- **The local NF-stage debt from the Kummer-compatible constants**: the Galois equivariance on
`\bar{ℚ}` and the conjugation property follow (`exists_qbarConj_of_kummerConstCompat`; `k/ℚ_p`
finite is torally Kummer-faithful). -/
theorem localNFStageConj_of_localNFConstKummer (h : LocalNFConstKummer p k E₀) :
    LocalNFStageConj p k E₀ := by
  intro αX hαX hNF
  obtain ⟨H, σ, hH, hσ⟩ := h αX hαX hNF
  haveI : Fact (IsTorallyKummerFaithful k) := ⟨isTorallyKummerFaithful_of_finite_padic p k⟩
  exact exists_qbarConj_of_kummerConstCompat (nfModelEMap (k := k) E₀) αX.toMulEquiv H hH σ hσ

/-- **The form produced by a `RecTripleIso` chain suffices**: a ring automorphism `ψ` of the
NF-portion `\bar{ℚ}(x, y)` with `κ(ψ f) = H (κ f)` for all NF-rational units (as
`kummerNF_nfRingEquiv` globally), for a stage-equivariant `H`, gives the debt
(`kummerConstCompat_qbarRestrict`). -/
theorem localNFConstKummer_of_ringEquiv
    (h : ∀ αX : Pi (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) ≃ₜ*
        Pi (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))),
      (∀ q, piToGk (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) (αX q) = 1 ↔
        piToGk (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) q = 1) →
      (∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
        [CharZero Ω] [IsSlimGk k Ω]
        (Ψ : Pi (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) ≃ₜ*
          (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi),
        (∀ q, (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (Ψ q) = 1 ↔
          piToGk (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) q = 1) →
        ∀ D : Subgroup (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi,
          D.map (Ψ.symm.trans (αX.trans Ψ)).toMulEquiv.toMonoidHom ∈
              ptDecompsNF Ω (compl_XEK_nonempty k E₀) ↔
            D ∈ ptDecompsNF Ω (compl_XEK_nonempty k E₀)) →
      ∃ (H : H1Lim (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) →*
          H1Lim (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))))
        (ψ : fnf (nfModelEMap (k := k) E₀) ≃+* fnf (nfModelEMap (k := k) E₀)),
        StageConjEquivariant (transcendental_xN (E₀.map (algebraMap K₀ k))) αX.toMulEquiv H ∧
          ∀ f : (fnf (nfModelEMap (k := k) E₀))ˣ,
            kummerNF (nfModelEMap (k := k) E₀)
                (mem_range_of_isAlgebraic_F k (transcendental_xN (E₀.map (algebraMap K₀ k))))
                (Units.map ψ.toMonoidHom f) =
              H (kummerNF (nfModelEMap (k := k) E₀)
                (mem_range_of_isAlgebraic_F k (transcendental_xN (E₀.map (algebraMap K₀ k))))
                f)) :
    LocalNFConstKummer p k E₀ := by
  intro αX hαX hNF
  obtain ⟨H, ψ, hH, hψ⟩ := h αX hαX hNF
  exact ⟨H, Iut.Reconstruction.Thm19.qbarRestrict _ _ ψ, hH,
    kummerConstCompat_qbarRestrict _ H ψ hψ⟩

end Generic

/-! ### At `v` -/

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **The named debt `LocalNFConstKummer` at `v`**: for `K_v / ℚ_{p_v}` and the curve `E_K` of
`X̲_K` over the number field `K`. -/
abbrev LocalNFConstKummerAt : Prop :=
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  LocalNFConstKummer (pv D v) (Kv D v) D.orb.XKu.E

set_option maxHeartbeats 1000000 in
-- unifying the generic statement with `K_v`, `E_K` unfolds the completion `K_v`
/-- **The debt of the local NF-stage chain at `v` from the Kummer-compatible constants at `v`.** -/
theorem localNFStageConjAt_of_localNFConstKummerAt (h : LocalNFConstKummerAt D v) :
    LocalNFStageConjAt D v := by
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  exact localNFStageConj_of_localNFConstKummer (pv D v) (Kv D v) (K₀ := D.Kt) D.orb.XKu.E h

end AtV

end PrimeStrip

end Multiradial

end Iut
