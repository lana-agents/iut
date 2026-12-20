/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.DecompIsoPadic
import Iut.Reconstruction.Thm19.AutConj

/-!
# [AbsTopIII] Thm 1.9 (a) at `K_v` for automorphisms of `Π_U` (MR9 wave 6, step (b))

`DecompIsoPadic.lean` states the functoriality of the decomposition groups of the NF-points over a
finite extension `K` of `ℚ_p` for *compatible* pairs `Π_U ≃ₜ* Π_{U'}`, `G_K ≃ₜ* G_{K'}`. Here the
automorphism of `G_K` is constructed from the automorphism of `Π_U` alone (`autG`, generalised in
`AutConj.lean` to any `K` of characteristic `0` with slim `G_K`):

* **`map_mem_ptDecomps_padic_aut`**: for `X = (E ∖ {O})_K`, `E` over a number field `K₀ ⊆ K` with
  `K₀`-rational `E[2]`, every continuous automorphism of `Π_X` preserving `Δ_X = ker(Π_X ↠ G_K)`
  maps the decomposition groups of the NF-points of `X` (`ptDecompsNF`) to decomposition groups of
  closed points of `X` (`ptDecomps`). Input: the rel-isom-DGC over the finite extensions of `ℚ_p`
  (MR7).

**Not proved here:** that the image is again the decomposition group of an *NF*-point
(`Φ(ptDecompsNF) ⊆ ptDecompsNF`, the remaining half of step (b)).
-/

universe u

open CategoryTheory AlgebraicGeometry Belyi Belyi.Anabelian CurvesJacobian.Cusp

noncomputable section

namespace Iut.Reconstruction.Thm19

variable (p : ℕ) [Fact p.Prime]
  {K : Type u} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [CharZero K]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [IsSlimGk K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
  [CharZero Ω] {K₀ : Type u} [Field K₀] [NumberField K₀] [Algebra K₀ K]

/-- **NF-points go to points under `Aut(Π_X)` over `K/ℚ_p`** ([AbsTopIII] Thm 1.9 (a),
functoriality, for automorphisms): for `X = (E ∖ {O})_K` (`hypCurveXK K E`), `E` over a number
field with `K₀`-rational `E[2]`, every continuous automorphism `α` of `Π_X` preserving
`Δ_X = ker pr` maps the decomposition groups of the NF-points of `X` to decomposition groups of
closed points of `X`. The automorphism of `G_K` is `autG α`. Input: the rel-isom-DGC over
the finite extensions of `ℚ_p` (MR7). -/
theorem map_mem_ptDecomps_padic_aut
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{u} p fun L _ _ ↦ RelIsomDGC.Exists L)
    {E : WeierstrassCurve K₀} [E.IsElliptic] (hE : E.Ψ₂Sq.Splits)
    (α : (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).Pi ≃ₜ*
      (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).Pi)
    (hα : ∀ x, (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).pr (α x) = 1 ↔
      (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).pr x = 1)
    {D : Subgroup (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).Pi}
    (hD : D ∈ ptDecompsNF Ω (compl_XEK_nonempty K E)) :
    D.map α.toMulEquiv.toMonoidHom ∈
      ptDecomps Ω (hypCurveXK K E) (compl_XEK_nonempty K E) :=
  map_mem_ptDecomps_padic_oncePunctured p hE
    (belyiCuspSpecPadic p Ω _ _ hDGCp) α (autG (compl_XEK_nonempty K E) α hα)
    (fun x => (autG_pr (compl_XEK_nonempty K E) α hα x).symm) hD

end Iut.Reconstruction.Thm19
