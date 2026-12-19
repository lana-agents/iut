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
* `map_mem_ptDecomps_completionAt`: at `K = K_w`, the completion of a number field at `w ∣ p`;
* **NF-points** (wave 3, cj fead165): for `X = (X₀)_K` the base change of a curve `X₀` over a
  number field with a Galois Belyi input (IUT's `X_v`), `ptDecompsNF` (the decomposition groups of
  the points of `X` defined over a number field, i.e. of the cusps of the opens `(U_{X₀})_K`) is
  contained in `ptDecompsBelyi` (`ptDecompsNF_subset`, from cj's
  `hasGaloisBelyiData_bcExt_numberField`), so `map_mem_ptDecomps_padic_numberField`,
  `map_mem_ptDecomps_padic_numberField'`, `map_mem_ptDecomps_padic_oncePunctured` and
  `map_mem_ptDecomps_completionAt_oncePunctured` hold without a `HasGaloisBelyiData` premise.

**Debts (explicit).** `hDGCp` (MR7, the rel-isom-DGC over the finite extensions of `ℚ_p`). The
general statements are restricted to `ptDecompsBelyi`; for the NF-points of a base changed curve
of strictly Belyi type (the case of [AbsTopIII] Thm 1.9 (a)) this restriction is discharged.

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

/-! ### Points defined over a number field (MR9 wave 3: `HasGaloisBelyiData` discharged) -/

section NumberField

variable {K₀ : Type u} [Field K₀] [NumberField K₀] [Algebra K₀ K] {CX₀ : HypCurve K₀}

variable (Ω) in
/-- **The decomposition groups of the NF-points of `X = (X₀)_K`** ([AbsTopIII] Thm 1.9 (a), over
`K/ℚ_p`): as `ptDecomps`, but the open `U_X = (U_{X₀})_K` is the base change of a nonempty open
`U_{X₀} ⊆ X₀` of the number field curve `X₀` (i.e. `U_X` is *defined over a number field*,
[AbsTopII] Cor 3.7, l.4735–4736). -/
def ptDecompsNF (hc : ((CX₀.bcExt K).U : Set (CX₀.bcExt K).Xbar)ᶜ.Nonempty) :
    Set (Subgroup (arithmeticExt Ω (CX₀.bcExt K) hc).Pi) :=
  {D | ∃ (UX₀ : CX₀.Xbar.Opens) (hUX₀ : UX₀ ≤ CX₀.U) (hne : (UX₀ : Set CX₀.Xbar).Nonempty)
      (W : ValuationSubring (FFClosure (geomCurve Ω (CX₀.bcExt K)))),
      IsCuspPlace Ω (subCurve (CX₀.bcExt K) _ (preimage_bcπ_le_U K hUX₀)
          (preimage_bcπ_nonempty K hne)) (compl_nonempty_of_le (preimage_bcπ_le_U K hUX₀) hc) W ∧
        IsCentredOnU Ω (CX₀.bcExt K) W ∧
        ∃ g, D = (arithDecomp Ω (CX₀.bcExt K) hc W).map (MulAut.conj g).toMonoidHom}

omit [CharZero K] in
/-- A cusp of `(X₀)_K` lies over a cusp of `X₀`. -/
lemma compl_U_nonempty_of_bcExt (hc : ((CX₀.bcExt K).U : Set (CX₀.bcExt K).Xbar)ᶜ.Nonempty) :
    (CX₀.U : Set CX₀.Xbar)ᶜ.Nonempty := by
  obtain ⟨y, hy⟩ := hc
  exact ⟨bcπ K₀ K CX₀.Xbar y, hy⟩

/-- **The NF-points have Galois Belyi data** (curves-jacobian's
`hasGaloisBelyiData_bcExt_numberField`, cj fead165): for `X₀` with a Galois Belyi input `S` (a
Galois cover of strictly Belyi type over a number field), `ptDecompsNF ⊆ ptDecompsBelyi`. -/
theorem ptDecompsNF_subset {M : Type u} [Field M] [NumberField M] [Algebra K₀ M]
    (S : GaloisBelyiInput CX₀ M)
    (hc : ((CX₀.bcExt K).U : Set (CX₀.bcExt K).Xbar)ᶜ.Nonempty) :
    ptDecompsNF Ω hc ⊆ ptDecompsBelyi Ω (CX₀.bcExt K) hc := by
  rintro D ⟨UX₀, hUX₀, hne, W, hW, hWU, g, rfl⟩
  exact ⟨_, preimage_bcπ_le_U K hUX₀, preimage_bcπ_nonempty K hne, W,
    hasGaloisBelyiData_bcExt_numberField Ω (compl_U_nonempty_of_bcExt hc) S UX₀ hUX₀ hne,
    hW, hWU, g, rfl⟩

/-- **Functoriality of [AbsTopIII] Thm 1.9 (a) over `K/ℚ_p` at the NF-points**: for
`X = (X₀)_K` with `X₀` over a number field with a Galois Belyi input `S`, every isomorphism of
cuspidal extensions `Π_X ≅ Π_{X₂}` (`X₂` over a finite extension of `ℚ_p`) maps the decomposition
groups of the NF-points of `X` to decomposition groups of closed points of `X₂`. The only input
is `BelyiCuspSpecPadic` (from the rel-isom-DGC over finite extensions of `ℚ_p`, MR7). -/
theorem map_mem_ptDecomps_padic_numberField
    {hc : ((CX₀.bcExt K).U : Set (CX₀.bcExt K).Xbar)ᶜ.Nonempty}
    (hS : BelyiCuspSpecPadic p Ω (CX₀.bcExt K) hc)
    {M : Type u} [Field M] [NumberField M] [Algebra K₀ M] (S : GaloisBelyiInput CX₀ M)
    (Φ : (arithmeticExt Ω (CX₀.bcExt K) hc).Iso (arithmeticExt Ω₂ C₂ hc₂))
    {D : Subgroup (arithmeticExt Ω (CX₀.bcExt K) hc).Pi} (hD : D ∈ ptDecompsNF Ω hc) :
    D.map Φ.pi.toMulEquiv.toMonoidHom ∈ ptDecomps Ω₂ C₂ hc₂ :=
  map_mem_ptDecomps_padic p hS Φ (ptDecompsNF_subset S hc hD)

/-- **[AbsTopIII] Thm 1.9 (a) functoriality over `K/ℚ_p` at the NF-points, for compatible
isomorphisms** `Π_X ≃ₜ* Π_{X₂}`, `G_K ≃ₜ* G_{K₂}` (e.g. `Aut(Π_X)` over `Aut(G_K)`). Inputs:
`BelyiCuspSpecPadic` (MR7) and a Galois Belyi input of `X₀`. -/
theorem map_mem_ptDecomps_padic_numberField'
    {hc : ((CX₀.bcExt K).U : Set (CX₀.bcExt K).Xbar)ᶜ.Nonempty}
    (hS : BelyiCuspSpecPadic p Ω (CX₀.bcExt K) hc)
    {M : Type u} [Field M] [NumberField M] [Algebra K₀ M] (S : GaloisBelyiInput CX₀ M)
    (Φ : (arithmeticExt Ω (CX₀.bcExt K) hc).Pi ≃ₜ* (arithmeticExt Ω₂ C₂ hc₂).Pi)
    (ψ : (arithmeticExt Ω (CX₀.bcExt K) hc).G ≃ₜ* (arithmeticExt Ω₂ C₂ hc₂).G)
    (hpr : ∀ x, (arithmeticExt Ω₂ C₂ hc₂).pr (Φ x) = ψ ((arithmeticExt Ω (CX₀.bcExt K) hc).pr x))
    {D : Subgroup (arithmeticExt Ω (CX₀.bcExt K) hc).Pi} (hD : D ∈ ptDecompsNF Ω hc) :
    D.map Φ.toMulEquiv.toMonoidHom ∈ ptDecomps Ω₂ C₂ hc₂ := by
  haveI := CurvesJacobian.CuspChar.cycNoExponent_padic p (K := K) Ω
  exact map_mem_ptDecomps_padic_numberField p hS S
    (CurvesJacobian.CuspChar.arithmeticExtIso' Φ ψ hpr) hD

/-- **IUT's once-punctured elliptic curve** `X = (E ∖ {O})_K`, `E` over a number field `K₀ ⊆ K`
with `K₀`-rational `E[2]` (IUT I Def 3.1 (b)): every isomorphism `Π_X ≃ₜ* Π_{X₂}` over
`G_K ≃ₜ* G_{K₂}` maps the decomposition groups of the NF-points of `X` to decomposition groups of
closed points of `X₂`. The only input is `BelyiCuspSpecPadic` (MR7). -/
theorem map_mem_ptDecomps_padic_oncePunctured
    {E : WeierstrassCurve K₀} [E.IsElliptic] (hE : E.Ψ₂Sq.Splits)
    (hS : BelyiCuspSpecPadic p Ω (hypCurveXK K E) (compl_XEK_nonempty K E))
    (Φ : (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).Pi ≃ₜ*
      (arithmeticExt Ω₂ C₂ hc₂).Pi)
    (ψ : (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).G ≃ₜ*
      (arithmeticExt Ω₂ C₂ hc₂).G)
    (hpr : ∀ x, (arithmeticExt Ω₂ C₂ hc₂).pr (Φ x) =
      ψ ((arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).pr x))
    {D : Subgroup (arithmeticExt Ω (hypCurveXK K E) (compl_XEK_nonempty K E)).Pi}
    (hD : D ∈ ptDecompsNF Ω (compl_XEK_nonempty K E)) :
    D.map Φ.toMulEquiv.toMonoidHom ∈ ptDecomps Ω₂ C₂ hc₂ := by
  obtain ⟨S⟩ := nonempty_galoisBelyiInput E hE
  exact map_mem_ptDecomps_padic_numberField' p hS S Φ ψ hpr hD

end NumberField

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

/-- **[AbsTopIII] Thm 1.9 (a) functoriality at `K_w` for IUT's once-punctured elliptic curve**
`X_w = (E ∖ {O})_{K_w}`, `E` over the number field `F` with `F`-rational `E[2]`: every
automorphism of `Π_{X_w}` over an automorphism of `G_{K_w}` maps the decomposition groups of the
NF-points of `X_w` (`ptDecompsNF`) to decomposition groups of closed points. The only global input
is the rel-isom-DGC over finite extensions of `ℚ_p` (MR7); no Galois Belyi premise (cj
`hasGaloisBelyiData_bcExt_numberField`). -/
theorem map_mem_ptDecomps_completionAt_oncePunctured
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{u} p fun L _ _ ↦ RelIsomDGC.Exists L)
    {E : WeierstrassCurve F} [E.IsElliptic] (hE : E.Ψ₂Sq.Splits) :
    letI := LocalConstruct.padicAlgebra hw
    haveI : FiniteDimensional ℚ_[p] (completionAt F w) := LocalConstruct.finite_padicAlgebra hw
    haveI : IsSlimGk (completionAt F w) Ω := isSlimGk_padic p Ω
    ∀ (Φ : (arithmeticExt Ω (hypCurveXK (completionAt F w) E)
        (compl_XEK_nonempty (completionAt F w) E)).Pi ≃ₜ*
        (arithmeticExt Ω (hypCurveXK (completionAt F w) E)
          (compl_XEK_nonempty (completionAt F w) E)).Pi)
      (ψ : (arithmeticExt Ω (hypCurveXK (completionAt F w) E)
        (compl_XEK_nonempty (completionAt F w) E)).G ≃ₜ*
        (arithmeticExt Ω (hypCurveXK (completionAt F w) E)
          (compl_XEK_nonempty (completionAt F w) E)).G),
      (∀ x, (arithmeticExt Ω (hypCurveXK (completionAt F w) E)
          (compl_XEK_nonempty (completionAt F w) E)).pr (Φ x) =
        ψ ((arithmeticExt Ω (hypCurveXK (completionAt F w) E)
          (compl_XEK_nonempty (completionAt F w) E)).pr x)) →
      ∀ D ∈ ptDecompsNF Ω (compl_XEK_nonempty (completionAt F w) E),
        D.map Φ.toMulEquiv.toMonoidHom ∈ ptDecomps Ω (hypCurveXK (completionAt F w) E)
          (compl_XEK_nonempty (completionAt F w) E) := by
  letI := LocalConstruct.padicAlgebra hw
  haveI : FiniteDimensional ℚ_[p] (completionAt F w) := LocalConstruct.finite_padicAlgebra hw
  haveI : IsSlimGk (completionAt F w) Ω := isSlimGk_padic p Ω
  exact fun Φ ψ hpr D hD => map_mem_ptDecomps_padic_oncePunctured p hE
    (belyiCuspSpecPadic p Ω _ _ hDGCp) Φ ψ hpr hD

end CompletionAt

end Iut.Reconstruction
