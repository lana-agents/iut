/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.DecompIsoPadicAut

/-!
# [AbsTopIII] Thm 1.9 (a) for automorphisms of `Π_U` over any base field (MR9 wave 10, track B)

`DecompIsoPadicAut.lean` proves, over a finite extension `K` of `ℚ_p`, that a `Δ`-preserving
automorphism of `Π_U` of `X = (E ∖ {O})_K` (`E` over a number field `K₀ ⊆ K` with rational
`E[2]`) maps the decomposition groups of the NF-points of `X` to decomposition groups of closed
points. The proof only uses the generic [AbsTopII] Cor 3.8 (existence) of curves-jacobian
(`cor38_exists_of_data`, over any field of characteristic `0` with slim `G_K`), whose only global
input is the rel-isom-DGC over the finite extensions of `K` (`RelIsomDGCFin K`), and the Galois
Belyi data of the opens defined over `K₀` (`hasGaloisBelyiData_bcExt_numberField`, any `K ⊇ K₀`).
Here the same statement over **any** field `K ⊇ K₀` of characteristic `0` with slim `G_K` on whose
open subgroups the mod-`3` cyclotomic character has no finite exponent:

* **`map_mem_ptDecomps_aut_gen`**: input `RelIsomDGCFin K`.

It is used over `K₁ = \bar{ℚ} ∩ K_v` (a sub-`p`-adic field, algebraic over `ℚ`), where every closed
point of `X_{K₁}` is an NF-point (`PrimeStrip/LocalNFDescent.lean`).
-/

universe u

open CategoryTheory AlgebraicGeometry Belyi Belyi.Anabelian CurvesJacobian.Cusp

noncomputable section

namespace Iut.Reconstruction.Thm19

variable {K : Type u} [Field K] [CharZero K] {Ω : Type u} [Field Ω] [Algebra K Ω] [IsSlimGk K Ω]
  [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] [CharZero Ω]
  [CurvesJacobian.CuspChar.CycNoExponent K Ω 3]
  {K₀ : Type u} [Field K₀] [NumberField K₀] [Algebra K₀ K]

attribute [local instance] isAlgClosure_of_isAlgebraic

/-- **NF-points go to points under `Aut(Π_X)`, over any base field** ([AbsTopIII] Thm 1.9 (a),
functoriality, for automorphisms): for `X = (E ∖ {O})_K` (`hypCurveXK K E`), `E` over a number
field `K₀ ⊆ K` with `K₀`-rational `E[2]`, `K` of characteristic `0` with slim `G_K` and
`CycNoExponent K Ω 3`, every continuous automorphism `α` of `Π_X` preserving `Δ_X = ker pr` maps
the decomposition groups of the NF-points of `X` to decomposition groups of closed points of `X`.
Input: the rel-isom-DGC over the finite extensions of `K` (`hDGC`). -/
theorem map_mem_ptDecomps_aut_gen (hDGC : RelIsomDGCFin K)
    {E : WeierstrassCurve K₀} [E.IsElliptic] (hE : E.Ψ₂Sq.Splits)
    (α : (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).Pi ≃ₜ*
      (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).Pi)
    (hα : ∀ x, (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).pr (α x) = 1 ↔
      (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).pr x = 1)
    {D : Subgroup (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).Pi}
    (hD : D ∈ ptDecompsNF Ω (compl_XEK_nonempty K E)) :
    D.map α.toMulEquiv.toMonoidHom ∈
      ptDecomps Ω (hypCurveXK K E) (compl_XEK_nonempty K E) := by
  obtain ⟨UX₀, hUX₀, hne, W, hW, hWU, g, rfl⟩ := hD
  obtain ⟨S⟩ := nonempty_galoisBelyiInput E hE
  exact map_mem_ptDecomps_of_lift (isoOfAut (compl_XEK_nonempty K E) α hα) _
    (preimage_bcπ_le_U K hUX₀) (preimage_bcπ_nonempty K hne)
    (fun α₀ => cor38_exists_of_data Ω Ω hDGC hDGC _ _ _ _
      (isoOfAut (compl_XEK_nonempty K E) α hα) _ (preimage_bcπ_le_U K hUX₀)
      (preimage_bcπ_nonempty K hne)
      (hasGaloisBelyiData_bcExt_numberField Ω (compl_XE_nonempty E) S UX₀ hUX₀ hne) α₀)
    hW hWU g

end Iut.Reconstruction.Thm19
