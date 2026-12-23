/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.LocalNFConstKummer
import Iut.Reconstruction.Thm19.ConstStageKummer

/-!
# The local NF-stage debt from the stages of constants (MR9 wave 9)

`LocalNFConstKummer` (`LocalNFConstKummer.lean`, wave 8) asks, for every `Δ`-preserving,
NF-point permuting automorphism `αX` of the Galois model of `(E₀ ∖ {O})_k` (`k/ℚ_p` finite), for a
map `H` of the **whole** colimit `lim→_V H¹(Π_V, Ẑ(1))` intertwining the stage conjugations at
**every** stage `V`, and for `σ ∈ Aut(\bar{ℚ})` compatible with `H` on the Kummer classes of the
algebraic numbers. Locally the stages `V` that remove non-NF points carry no Belyi
cuspidalisation ([AbsTopII] Cor 3.8 only lifts to opens defined over a number field), so the
`H` part of that debt was not reachable by the lift data of the global chain. The proof of the
conjugation property only uses `H` at the stages of constants `U_K` (`Thm19/ConstStageKummer.lean`):

* **`LocalConstKummer p k E₀`** (new named debt): the same premise; the conclusion asks only
  for a family `H_K` of maps of the stages of constants with the stage-conjugation property there
  (`ConstStageConjEquivariant`) and `σ` with `κ(σ c) = H_K (κ_K(c))` for the algebraic
  numbers `c ∈ K^×` (`KummerConstCompatConst`).
* **`localConstKummer_of_localNFConstKummer`** (proved): `LocalNFConstKummer → LocalConstKummer`
  (restriction to the stages of constants), i.e. the new debt is **formally weaker**.
* **`localNFStageConj_of_localConstKummer`** (proved): the new debt still implies the local
  NF-stage debt (`exists_qbarConj_of_kummerConstCompatConst`).
* **`localConstKummer_of_constStageMap`** (proved): the `H` part is no longer an input. For the
  automorphism `ψ` of `G_k` induced by `αX` and any `αX`-equivariant automorphism `χ` of `Ẑ(1)`,
  the canonical family `constStageMap αX ψ χ` (the restriction of `αX` to `Π_{U_K}` with
  coefficients `χ`) has the stage-conjugation property
  (`constStageConjEquivariant_constStageMap`); so `σ` compatible with it suffices.
* At `v`: `LocalConstKummerAt D v`, `localNFStageConjAt_of_localConstKummerAt`,
  `localConstKummerAt_of_localNFConstKummerAt`.

**Honest scope.** What remains in `LocalConstKummer` is the `σ` part: an automorphism of
`\bar{ℚ}` compatible, on the Kummer classes of the algebraic numbers at the stages of constants,
with a family of maps of the stages of constants (for instance the canonical one). This is the
content of the local `RecTripleIso` chain restricted to the constants ([AbsTopIII] Thm 1.9 (e)
for the NF constants); it did not shrink. Nothing is discharged.
-/

open CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Kummer CurvesJacobian.Cusp
  Belyi Belyi.Anabelian Pi1.Orbifold AffOrbicurve Topology KummerTheory KummerTheory.Curve
  Iut.Anabelian Iut.Reconstruction Iut.Reconstruction.Thm19 Iut.Reconstruction.HemiGenuine

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

section Generic

/-- **The local NF-stage chain on the stages of constants (named debt)**: for every automorphism
`αX` of the Galois model of `(E₀ ∖ {O})_k` (`k/ℚ_p` finite, `E₀` over a number field `K₀ ⊆ k`)
preserving the geometric subgroup and permuting the NF-points (the premise of the local NF-stage
debt), there are maps `H_K` of the stages of constants `U_K` (`K / k` finite) into
`lim→_V H¹(Π_V, Ẑ(1))` intertwining the stage conjugations along `αX` there, and an automorphism
`σ` of `\bar{ℚ}` with `κ(σ c) = H_K (κ_K(c))` for the algebraic numbers `c ∈ K^×` (NF-model
`\bar{ℚ}(x, y)`, `nfModelEMap`). Formally weaker than the wave 8 debt (it only restricts its
`H`); by `localConstKummer_of_constStageMap` the family `H` can be the canonical one. -/
def LocalConstKummer (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k]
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
    ∃ (H : ConstStageMaps (transcendental_xN (E₀.map (algebraMap K₀ k))))
      (σ : algebraicClosure ℚ (FFClosure (curveE (E₀.map (algebraMap K₀ k)))) ≃+*
        algebraicClosure ℚ (FFClosure (curveE (E₀.map (algebraMap K₀ k))))),
      ConstStageConjEquivariant (transcendental_xN (E₀.map (algebraMap K₀ k))) αX.toMulEquiv H ∧
        KummerConstCompatConst (nfModelEMap (k := k) E₀) H σ

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] {K₀ : Type} [Field K₀] [NumberField K₀] [Algebra K₀ k]
  (E₀ : WeierstrassCurve K₀) [E₀.IsElliptic]

/-- **The new debt is formally weaker than the wave 8 debt**: restrict `H` to the stages of
constants (`constStageConjEquivariant_restrictConst`, `kummerConstCompatConst_restrictConst`). -/
theorem localConstKummer_of_localNFConstKummer (h : LocalNFConstKummer p k E₀) :
    LocalConstKummer p k E₀ := by
  intro αX hαX hNF
  obtain ⟨H, σ, hH, hσ⟩ := h αX hαX hNF
  haveI : Fact (IsTorallyKummerFaithful k) := ⟨isTorallyKummerFaithful_of_finite_padic p k⟩
  exact ⟨restrictConst H, σ, constStageConjEquivariant_restrictConst hH,
    kummerConstCompatConst_restrictConst _ H σ hσ⟩

/-- **The local NF-stage debt from the stages of constants**: the Galois equivariance on `\bar{ℚ}`
and the conjugation property follow (`exists_qbarConj_of_kummerConstCompatConst`; `k/ℚ_p` finite
is torally Kummer-faithful). -/
theorem localNFStageConj_of_localConstKummer (h : LocalConstKummer p k E₀) :
    LocalNFStageConj p k E₀ := by
  intro αX hαX hNF
  obtain ⟨H, σ, hH, hσ⟩ := h αX hαX hNF
  haveI : Fact (IsTorallyKummerFaithful k) := ⟨isTorallyKummerFaithful_of_finite_padic p k⟩
  exact exists_qbarConj_of_kummerConstCompatConst (nfModelEMap (k := k) E₀) αX.toMulEquiv H hH σ
    hσ

set_option synthInstance.maxHeartbeats 400000 in
-- the action of the Galois model `Π_U` on `Ẑ(1)` is found slowly
/-- **The `H` part is not an input**: for each such `αX`, the automorphism `ψ` of `G_k` it
induces, an `αX`-equivariant automorphism `χ` of `Ẑ(1)` and an automorphism `σ` of `\bar{ℚ}`
compatible with the canonical family `constStageMap αX ψ χ` give the debt
(`constStageConjEquivariant_constStageMap`). -/
theorem localConstKummer_of_constStageMap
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
      ∃ (ψ : Gk k (FFClosure (curveE (E₀.map (algebraMap K₀ k)))) ≃*
          Gk k (FFClosure (curveE (E₀.map (algebraMap K₀ k)))))
        (he : ∀ q, piToGk (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k))))
            (αX q) =
          ψ (piToGk (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) q))
        (χ : ZHatOne (F (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))))
            (FFClosure (curveE (E₀.map (algebraMap K₀ k)))) ≃ₜ*
          ZHatOne (F (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))))
            (FFClosure (curveE (E₀.map (algebraMap K₀ k)))))
        (hχ : ∀ (q : Pi (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))))
            (z : ZHatOne (F (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))))
              (FFClosure (curveE (E₀.map (algebraMap K₀ k))))), χ (q • z) = αX q • χ z)
        (σ : algebraicClosure ℚ (FFClosure (curveE (E₀.map (algebraMap K₀ k)))) ≃+*
          algebraicClosure ℚ (FFClosure (curveE (E₀.map (algebraMap K₀ k))))),
        KummerConstCompatConst (nfModelEMap (k := k) E₀) (constStageMap αX ψ he χ hχ) σ) :
    LocalConstKummer p k E₀ := by
  intro αX hαX hNF
  obtain ⟨ψ, he, χ, hχ, σ, hσ⟩ := h αX hαX hNF
  exact ⟨constStageMap αX ψ he χ hχ, σ, constStageConjEquivariant_constStageMap αX ψ he χ hχ, hσ⟩

end Generic

/-! ### At `v` -/

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **The named debt `LocalConstKummer` at `v`**: for `K_v / ℚ_{p_v}` and the curve `E_K` of
`X̲_K` over the number field `K`. -/
abbrev LocalConstKummerAt : Prop :=
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  LocalConstKummer (pv D v) (Kv D v) D.orb.XKu.E

set_option maxHeartbeats 1000000 in
-- unifying the generic statement with `K_v`, `E_K` unfolds the completion `K_v`
/-- **The debt of the local NF-stage chain at `v` from the stages of constants at `v`.** -/
theorem localNFStageConjAt_of_localConstKummerAt (h : LocalConstKummerAt D v) :
    LocalNFStageConjAt D v := by
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  exact localNFStageConj_of_localConstKummer (pv D v) (Kv D v) (K₀ := D.Kt) D.orb.XKu.E h

set_option maxHeartbeats 1000000 in
-- unifying the generic statement with `K_v`, `E_K` unfolds the completion `K_v`
/-- **At `v` the new debt is formally weaker than the wave 8 debt.** -/
theorem localConstKummerAt_of_localNFConstKummerAt (h : LocalNFConstKummerAt D v) :
    LocalConstKummerAt D v := by
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  exact localConstKummer_of_localNFConstKummer (pv D v) (Kv D v) (K₀ := D.Kt) D.orb.XKu.E h

end AtV

end PrimeStrip

end Multiradial

end Iut
