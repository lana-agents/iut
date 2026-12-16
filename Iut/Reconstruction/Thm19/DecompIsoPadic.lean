/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.DecompIso
import Iut.Reconstruction.Cusp.BelyiSpecPadic
import CurvesJacobian.CuspChar.FinalPadic

/-!
# [AbsTopIII] Thm 1.9 (a) at `K_v`: isomorphisms preserve decomposition groups of points
(MR9 R8b step 3)

The local form of `DecompIso.lean` over a finite extension `K` of `ℚ_p` (IUT's `K_v`): [AbsTopIII]
Thm 1.9 is stated over any sub-`p`-adic field (`Topics in Absolute Anabelian Geometry III.txt`
l.2109–2142), and its step (a) reconstructs the decomposition groups of the NF-points from the
Belyi cuspidalisation ([AbsTopII] Cor 3.7, 3.8), which over `K/ℚ_p` is
`BelyiCuspSpecPadic` (`Cusp/BelyiSpecPadic.lean`, from curves-jacobian's `belyiCusp_spec_padic`).

* **`map_mem_ptDecomps_padic`**: an isomorphism of cuspidal extensions `Π_U ≅ Π_{U'}` (`U`, `U'`
  over finite extensions of `ℚ_p`) maps the decomposition groups of the points with Galois Belyi
  data (`ptDecompsBelyi`) to decomposition groups of closed points of `U'` (`ptDecomps`);
* `map_mem_ptDecomps_padic'`: the same for compatible continuous isomorphisms
  `Π_U ≃ₜ* Π_{U'}`, `G_K ≃ₜ* G_{K'}` (the cusps are preserved by [AbsTopI] Lemma 4.5 (v) over
  `p`-adic fields, `arithmeticExtIso_padic`), in particular for `Aut(Π_U)` over `Aut(G_K)`;
* `map_mem_ptDecomps_completionAt`: at `K = K_w`, the completion of a number field at `w ∣ p`.

**Debts (explicit).** `hDGCp` (MR7, the rel-isom-DGC over the finite extensions of `ℚ_p`) and the
restriction to `ptDecompsBelyi` (TODO(MR9), `HasGaloisBelyiData`: once every `U_X` defined over
a number field of a base changed curve of strictly Belyi type admits Galois Belyi data, these are
the decomposition groups of all NF-points, as in [AbsTopIII] Thm 1.9 (a)).

**Not yet:** that the image is again a decomposition group of a point *with Galois Belyi data*
(so `Φ(ptDecompsBelyi U) = ptDecompsBelyi U'`), i.e. that `Φ` respects NF-points; over a number
field this is automatic (`ptDecompsBelyi_eq`). It follows from the same TODO(MR9) for `U'`
together with a group-theoretic characterisation of the NF-points (Cor 3.7 (a)), and is the
next input of the local `RecTripleIso` (MR9 R8b step 3, `Plans/MR9Plan.md`).
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale PreGaloisCategory
  Belyi Belyi.Anabelian CurvesJacobian.Cusp

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Iut.Reconstruction

section Padic

variable (p : ℕ) [Fact p.Prime]
  {K : Type u} [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K] [CharZero K]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [IsSlimGk K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω]
  [CharZero Ω] {C : HypCurve K} {hc : (C.U : Set C.Xbar)ᶜ.Nonempty}
  {K₂ : Type u} [Field K₂] [Algebra ℚ_[p] K₂] [FiniteDimensional ℚ_[p] K₂] [CharZero K₂]
  {Ω₂ : Type u} [Field Ω₂] [Algebra K₂ Ω₂] [IsSlimGk K₂ Ω₂] [IsAlgClosed Ω₂]
  [Algebra.IsAlgebraic K₂ Ω₂] [CharZero Ω₂] {C₂ : HypCurve K₂}
  {hc₂ : (C₂.U : Set C₂.Xbar)ᶜ.Nonempty}

attribute [local instance] isAlgClosure_of_isAlgebraic

/-- **Functoriality of [AbsTopIII] Thm 1.9 (a) over `K/ℚ_p`**: an isomorphism of cuspidal
extensions `Π_U ≅ Π_{U'}` maps the decomposition groups of the points of `U` with Galois Belyi
data to decomposition groups of closed points of `U'`. The input is [AbsTopII] Cor 3.8 over
`K/ℚ_p` (`BelyiCuspSpecPadic` (d)). -/
theorem map_mem_ptDecomps_padic (hS : BelyiCuspSpecPadic p Ω C hc)
    (Φ : (arithmeticExt Ω C hc).Iso (arithmeticExt Ω₂ C₂ hc₂))
    {D : Subgroup (arithmeticExt Ω C hc).Pi} (hD : D ∈ ptDecompsBelyi Ω C hc) :
    D.map Φ.pi.toMulEquiv.toMonoidHom ∈ ptDecomps Ω₂ C₂ hc₂ := by
  obtain ⟨UX, hUX, hne, W, hB, hW, hWU, g, rfl⟩ := hD
  haveI := CurvesJacobian.CuspChar.cycNoExponent_padic p (K := K) Ω
  exact map_mem_ptDecomps_of_lift Φ UX hUX hne (hS.2.2.2.1 Ω₂ C₂ hc₂ Φ UX hUX hne hB) hW hWU g

/-- **Functoriality of [AbsTopIII] Thm 1.9 (a) over `K/ℚ_p`, for compatible isomorphisms**
`Π_U ≃ₜ* Π_{U'}`, `G_K ≃ₜ* G_{K'}` (e.g. an automorphism of `Π_U` and the induced automorphism
of `G_K`). Inputs: `hDGCp` (MR7); the points are those with Galois Belyi data (TODO(MR9)). -/
theorem map_mem_ptDecomps_padic'
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{u} p fun L _ _ ↦ RelIsomDGC.Exists L)
    (Φ : (arithmeticExt Ω C hc).Pi ≃ₜ* (arithmeticExt Ω₂ C₂ hc₂).Pi)
    (ψ : (arithmeticExt Ω C hc).G ≃ₜ* (arithmeticExt Ω₂ C₂ hc₂).G)
    (hpr : ∀ x, (arithmeticExt Ω₂ C₂ hc₂).pr (Φ x) = ψ ((arithmeticExt Ω C hc).pr x))
    {D : Subgroup (arithmeticExt Ω C hc).Pi} (hD : D ∈ ptDecompsBelyi Ω C hc) :
    D.map Φ.toMulEquiv.toMonoidHom ∈ ptDecomps Ω₂ C₂ hc₂ := by
  haveI := CurvesJacobian.CuspChar.cycNoExponent_padic p (K := K) Ω
  exact map_mem_ptDecomps_padic p (belyiCuspSpecPadic p Ω C hc hDGCp)
    (CurvesJacobian.CuspChar.arithmeticExtIso' Φ ψ hpr) hD

end Padic

section CompletionAt

open IsDedekindDomain NumberField

variable {F : Type u} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] {w : FinitePlace F}
  (hw : residueChar w = p) (Ω : Type u) [Field Ω] [Algebra (completionAt F w) Ω] [IsAlgClosed Ω]
  [Algebra.IsAlgebraic (completionAt F w) Ω] [CharZero Ω] (C : HypCurve (completionAt F w))
  (hc : (C.U : Set C.Xbar)ᶜ.Nonempty)

/-- **[AbsTopIII] Thm 1.9 (a) functoriality at `K_w`** (MR9 R8b step 3): for an affine
hyperbolic curve `U` over the completion `K_w` of a number field at `w ∣ p`, every automorphism
`Φ` of `Π_U` over an automorphism `ψ` of `G_{K_w}` maps the decomposition groups of the points of
`U` with Galois Belyi data to decomposition groups of closed points of `U`. Inputs: `hDGCp`
(MR7) and the restriction to points with Galois Belyi data (TODO(MR9)). -/
theorem map_mem_ptDecomps_completionAt
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{u} p fun L _ _ ↦ RelIsomDGC.Exists L) :
    letI := LocalConstruct.padicAlgebra hw
    haveI : FiniteDimensional ℚ_[p] (completionAt F w) := LocalConstruct.finite_padicAlgebra hw
    haveI : IsSlimGk (completionAt F w) Ω := isSlimGk_padic p Ω
    ∀ (Φ : (arithmeticExt Ω C hc).Pi ≃ₜ* (arithmeticExt Ω C hc).Pi)
      (ψ : (arithmeticExt Ω C hc).G ≃ₜ* (arithmeticExt Ω C hc).G),
      (∀ x, (arithmeticExt Ω C hc).pr (Φ x) = ψ ((arithmeticExt Ω C hc).pr x)) →
      ∀ D ∈ ptDecompsBelyi Ω C hc, D.map Φ.toMulEquiv.toMonoidHom ∈ ptDecomps Ω C hc := by
  letI := LocalConstruct.padicAlgebra hw
  haveI : FiniteDimensional ℚ_[p] (completionAt F w) := LocalConstruct.finite_padicAlgebra hw
  haveI : IsSlimGk (completionAt F w) Ω := isSlimGk_padic p Ω
  exact fun Φ ψ hpr D hD => map_mem_ptDecomps_padic' p hDGCp Φ ψ hpr hD

end CompletionAt

end Iut.Reconstruction
