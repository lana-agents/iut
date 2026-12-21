/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.LocalConstKummer

/-!
# The local NF-stage debts from the absolute `p`-adic Grothendieck conjecture (MR9 wave 10)

The debt `LocalConstKummer` (wave 9) asks, for a `Δ`-preserving, NF-point permuting automorphism
`αX` of the Galois model of `U = (E₀ ∖ {O})_k` (`k/ℚ_p` finite, `E₀` over a number field), for an
automorphism `σ` of `\bar{ℚ}` compatible with `αX` on the Kummer classes of the algebraic numbers
(local [AbsTopIII] Thm 1.9 (e) for the NF constants). Here it is reduced to a **published
theorem**:

* [Mzk, *Absolute anabelian cuspidalizations of proper hyperbolic curves*, J. Math. Kyoto Univ.
  47 (2007)], **Corollary 2.12** (the absolute `p`-adic Grothendieck conjecture for hyperbolic
  curves of Belyi type): every isomorphism of profinite groups `Π_U ≃ Π_V` between étale
  fundamental groups of hyperbolic curves over nonarchimedean local fields, one of them of Belyi
  type, arises from a uniquely determined isomorphism of the profinite étale coverings
  `Ũ ≃ Ṽ` over an isomorphism of schemes `U ≃ V`. By loc. cit. Def. 2.9, Remark 2.13.2 every
  hyperbolic curve of genus `≤ 1` over a nonarchimedean local field which is defined over a
  number field is of Belyi type; in particular `U = (E₀ ∖ {O})_k` is.

Restricted to the constants `k̄ ⊆ Ũ` (the algebraic closure of `k` in the function field of `Ũ`,
i.e. `kbar k Ω` in the Galois model `Π_U = Gal(F̃ / F)`, `F̃ ⊆ Ω`), the scheme isomorphism
`Ũ ≃ Ũ` lying over `αX` gives a field automorphism `s` of `k̄` with `s (g · z) = αX(g) · s z`.
This consequence, only for the automorphisms in the premise of `LocalConstKummer`, is the new
named debt:

* **`LocalAbsGCConst p k E₀`** (named debt): for every `Δ`-preserving, NF-point permuting `αX`
  (the premise of `LocalConstKummer` and `LocalNFStageConj`) there is a ring automorphism `s` of
  `k̄` with `s (piToGk q z) = piToGk (αX q) (s z)`.
* **`localNFStageConj_of_localAbsGCConst`** (proved): `LocalAbsGCConst → LocalNFStageConj`
  (restrict `s` to `\bar{ℚ} ⊆ k̄`, `ratClosureRestrict`).
* At `v`: `LocalAbsGCConstAt D v`, `localNFStageConjAt_of_localAbsGCConstAt`.

**Honest scope.** The content of `LocalConstKummer` / `LocalNFStageConj` (that `αX` induces a
*field* automorphism on the constants) is now the published Cor 2.12 of [Mzk 2007], in the weak
form "constant field part, for the automorphisms in the premise". It is **not** proved from the
group-theoretic data here; it is a reduction to a published, refereed theorem (the same paper
series as the rel-isom-DGC, [LocAn] Thm A, on which its proof rests).
-/

open CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Kummer CurvesJacobian.Cusp
  Belyi Belyi.Anabelian Pi1.Orbifold AffOrbicurve Topology KummerTheory KummerTheory.Curve
  Iut.Anabelian Iut.Reconstruction Iut.Reconstruction.Thm19 Iut.Reconstruction.HemiGenuine

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

section Restrict

variable {L : Type*} [Field L] [CharZero L]

/-- **A ring automorphism of a field `L` restricts to `\bar{ℚ} ⊆ L`** (the algebraic closure of
`ℚ` in `L`). -/
def ratClosureRestrict (s : L ≃+* L) : algebraicClosure ℚ L ≃+* algebraicClosure ℚ L where
  toFun y := ⟨s y, mem_algebraicClosure_iff.2
    (isAlgebraic_rat_map s.toRingHom (mem_algebraicClosure_iff.1 y.2))⟩
  invFun y := ⟨s.symm y, mem_algebraicClosure_iff.2
    (isAlgebraic_rat_map s.symm.toRingHom (mem_algebraicClosure_iff.1 y.2))⟩
  left_inv y := Subtype.ext (s.symm_apply_apply _)
  right_inv y := Subtype.ext (s.apply_symm_apply _)
  map_mul' y z := Subtype.ext (map_mul s _ _)
  map_add' y z := Subtype.ext (map_add s _ _)

@[simp] lemma coe_ratClosureRestrict (s : L ≃+* L) (y : algebraicClosure ℚ L) :
    ((ratClosureRestrict s y : algebraicClosure ℚ L) : L) = s y := rfl

end Restrict

section Generic

/-- **The constant field part of the absolute `p`-adic Grothendieck conjecture for
`(E₀ ∖ {O})_k` (named debt)**: for every automorphism `αX` of the Galois model of `(E₀ ∖ {O})_k`
(`k/ℚ_p` finite, `E₀` over a number field `K₀ ⊆ k`) preserving the geometric subgroup and
permuting the NF-points (the premise of `LocalConstKummer`), there is a field automorphism `s` of
`k̄` with `s (g · z) = αX(g) · s z`. A consequence of [Mzk, Absolute anabelian cuspidalizations
of proper hyperbolic curves, J. Math. Kyoto Univ. 47 (2007)] Cor 2.12 (`(E₀ ∖ {O})_k` is of
Belyi type, loc. cit. Remark 2.13.2): `αX` arises from an automorphism of the universal
profinite étale covering, which acts on its constants `k̄`. -/
def LocalAbsGCConst (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k]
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
    ∃ s : algebraicClosure k (FFClosure (curveE (E₀.map (algebraMap K₀ k)))) ≃+*
        algebraicClosure k (FFClosure (curveE (E₀.map (algebraMap K₀ k)))),
      ∀ (q : Pi (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))))
        (z : algebraicClosure k (FFClosure (curveE (E₀.map (algebraMap K₀ k))))),
        s (piToGk (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) q z) =
          piToGk (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) (αX q) (s z)

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] {K₀ : Type} [Field K₀] [NumberField K₀] [Algebra K₀ k]
  (E₀ : WeierstrassCurve K₀) [E₀.IsElliptic]

/-- **The local NF-stage debt from the absolute `p`-adic GC**: restrict the automorphism `s` of
`k̄` to `\bar{ℚ} ⊆ k̄`. -/
theorem localNFStageConj_of_localAbsGCConst (h : LocalAbsGCConst p k E₀) :
    LocalNFStageConj p k E₀ := by
  intro αX hαX hNF
  obtain ⟨s, hs⟩ := h αX hαX hNF
  refine ⟨ratClosureRestrict s, fun q x y hxy => ?_⟩
  rw [coe_ratClosureRestrict, coe_ratClosureRestrict, hxy]
  exact hs q _

end Generic

/-! ### At `v` -/

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **The named debt `LocalAbsGCConst` at `v`**: for `K_v / ℚ_{p_v}` and the curve `E_K` of
`X̲_K` over the number field `K`. -/
abbrev LocalAbsGCConstAt : Prop :=
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  LocalAbsGCConst (pv D v) (Kv D v) D.orb.XKu.E

set_option maxHeartbeats 1000000 in
-- unifying the generic statement with `K_v`, `E_K` unfolds the completion `K_v`
/-- **The local NF-stage debt at `v` from the absolute `p`-adic GC at `v`.** -/
theorem localNFStageConjAt_of_localAbsGCConstAt (h : LocalAbsGCConstAt D v) :
    LocalNFStageConjAt D v := by
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  exact localNFStageConj_of_localAbsGCConst (pv D v) (Kv D v) (K₀ := D.Kt) D.orb.XKu.E h

end AtV

end PrimeStrip

end Multiradial

end Iut
