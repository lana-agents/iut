/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Cusp.BelyiSpec
import Iut.Concrete.LocalConstruct.LogShell
import CurvesJacobian.Cusp.BelyiCuspSpecPadic

/-!
# Belyi cuspidalisation of `Π_X` over finite extensions of `ℚ_p` (MR9 R8b step 3)

The local Belyi input of MR9 R8b step 3 (`Plans/MR9Plan.md`, session z4, "local Belyi
cuspidalization input"): [AbsTopII] Cor 3.7 (a)–(c), Cor 3.8 for an affine hyperbolic curve `X`
over a finite extension `K` of `ℚ_p` (IUT's `K_v`), from curves-jacobian's
`CurvesJacobian.Cusp.belyiCusp_spec_padic` (cj c3fe84d):

* `BelyiCuspSpecPadic p Ω C hc`: the statement. As `BelyiCuspSpec` (the number field version,
  `BelyiSpec.lean`), but completeness (b) and Cor 3.8 existence (d) are stated for the nonempty
  opens `U_X` that carry **Galois Belyi data** (`CurvesJacobian.Cusp.HasGaloisBelyiData`), and in
  (d) the second curve is over a finite extension of `ℚ_p`;
* **`belyiCuspSpecPadic`**: it holds, given the rel-isom-DGC over all finite extensions of `ℚ_p`
  (`hDGCp`);
* `belyiCuspSpecPadic_completionAt`: the case `K = K_w`, the completion of a number field at a
  finite place `w ∣ p` (`completionAt`, with its `ℚ_p`-structure `LocalConstruct.padicAlgebra`);
* `belyiCuspSpec_iff_padic_of_numberField`-style comparison is not needed: over a number field
  every nonempty open admits Galois Belyi data (`hasGaloisBelyiData`), and `BelyiCuspSpec` is
  unconditional.

**Debts (explicit).**
1. `hDGCp : LocAn.ForallMLF p (fun L _ _ ↦ RelIsomDGC.Exists L)`: the existence half of the
   rel-isom-DGC over every finite extension of `ℚ_p` ([LocAn] Thm A, [Mzk5] Thm 4.12; the same
   literature theorem as the number field debt of `BelyiSpec.lean`, milestone MR7; lead decision
   "widen the DGC debt to sub-`p`-adic fields", wave 2 T2). Recorded in `scripts/debts.txt`.
2. `HasGaloisBelyiData` (TODO(MR9)): over `K/ℚ_p`, clauses (b) and (d) are conditional on Galois
   Belyi data for `U_X`. [AbsTopII] Cor 3.7 only concerns opens `U_X` *defined over a number
   field* (l.4735–4736); for those, and `X` the base change of a number field curve of strictly
   Belyi type (IUT's `X_v`, `C_v`), Galois Belyi data should come from base change of the number
   field data (`hasGaloisBelyiData`); this is being proved in curves-jacobian. Until then every
   consumer carries `HasGaloisBelyiData` as an explicit premise. Recorded in `scripts/debts.txt`.
   **Discharged (wave 3, cj fead165):** cj's `hasGaloisBelyiData_bcExt_numberField` gives Galois
   Belyi data of `(U_{X₀})_K` for every nonempty open `U_{X₀}` of a curve `X₀` over a number field
   with a Galois Belyi input; it is consumed in `Thm19/DecompIsoPadic.lean` (`ptDecompsNF_subset`).
   `BelyiCuspSpecPadic` keeps the premise because it is stated for an arbitrary curve over `K`.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale PreGaloisCategory
  Belyi.Anabelian CurvesJacobian.Cusp

noncomputable section

namespace Iut.Reconstruction

section Padic

variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Algebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K] [CharZero K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSlimGk K Ω]
  [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] [CharZero Ω] (C : HypCurve K)
  (hc : (C.U : Set C.Xbar)ᶜ.Nonempty)

/-- **The specification of `belyiCusp (Π_X)` over a finite extension `K` of `ℚ_p`** ([AbsTopII]
Cor 3.7 (a), (b), Cor 3.8, `Topics in Absolute Anabelian Geometry II.txt` l.4698–4842), as in
`CurvesJacobian.Cusp.belyiCusp_spec_padic`:
(a) every candidate `Π_U ↠ Π_V ↪ Π_X` is geometric;
(b) for every nonempty open `U_X ⊆ X` with Galois Belyi data some candidate recovers
`Π_V ×_{Π_X} Π_{U_X} ↠ Π_V`;
(c) `belyiCusp` is functorial in isomorphisms of cuspidal extensions;
(d) for such `U_X`, every isomorphism `Π_X ≅ Π_{X₂}` (`X₂` affine hyperbolic over a finite
extension of `ℚ_p`) lifts to `Π_{U_X} ≅ Π_{U_{X₂}}` for some nonempty open `U_{X₂}` (Cor 3.8,
existence);
(e) such lifts are unique up to inner automorphisms from `ker(Π_{U_X} ↠ Π_X)` (uniqueness). -/
def BelyiCuspSpecPadic : Prop :=
  (∀ x ∈ belyiCusp (arithmeticExt Ω C hc), IsGeomCandidate₂ Ω C hc x) ∧
    (∀ (UX : C.Xbar.Opens) (hUX : UX ≤ C.U) (hne : (UX : Set C.Xbar).Nonempty),
      HasGaloisBelyiData Ω C hc UX → ∀ (α₀ : fiber (basePoint Ω C hc) ≅
        fiber (fillPoint Ω (subCurve C UX hUX hne) (compl_nonempty_of_le hUX hc) hUX)),
      ∃ x ∈ belyiCusp (arithmeticExt Ω C hc),
        x.emb.toMonoidHom.range.Normal ∧
        (∀ (B : x.PiV ≃ₜ* x.PiV) (g : (arithmeticExt Ω C hc).Pi),
          (∀ v, x.emb (B v) = g * x.emb v * g⁻¹) →
            ∃ ψ : x.PiU ≃ₜ* x.PiU, ∀ u, x.surj (ψ u) = B (x.surj u)) ∧
        ∃ (k : (arithmeticExt Ω C hc).Pi)
          (J : x.PiU ≃ₜ* x.emb.toMonoidHom.range.comap (cor38Fill Ω C hc UX hUX hne α₀)),
          ∀ u, cor38Fill Ω C hc UX hUX hne α₀ (J u) = k * x.emb (x.surj u) * k⁻¹) ∧
    (∀ {E' : CuspidalExt.{u + 1}} (Φ : (arithmeticExt Ω C hc).Iso E'),
      ∀ x ∈ belyiCusp (arithmeticExt Ω C hc), x.transport Φ ∈ belyiCusp E') ∧
    (∀ {K₂ : Type u} [Field K₂] [Algebra ℚ_[p] K₂] [FiniteDimensional ℚ_[p] K₂] [CharZero K₂]
      (Ω₂ : Type u) [Field Ω₂] [Algebra K₂ Ω₂] [IsSlimGk K₂ Ω₂] [IsAlgClosed Ω₂]
      [Algebra.IsAlgebraic K₂ Ω₂] [CharZero Ω₂] (C₂ : HypCurve K₂)
      (hc₂ : (C₂.U : Set C₂.Xbar)ᶜ.Nonempty)
      (Φ : (arithmeticExt Ω C hc).Iso (arithmeticExt Ω₂ C₂ hc₂))
      (UX : C.Xbar.Opens) (hUX : UX ≤ C.U) (hne : (UX : Set C.Xbar).Nonempty),
      HasGaloisBelyiData Ω C hc UX → ∀ (α₀ : fiber (basePoint Ω C hc) ≅
        fiber (fillPoint Ω (subCurve C UX hUX hne) (compl_nonempty_of_le hUX hc) hUX)),
      ∃ (UX₂ : C₂.Xbar.Opens) (hUX₂ : UX₂ ≤ C₂.U) (hne₂ : (UX₂ : Set C₂.Xbar).Nonempty),
        ∀ α₂ : fiber (basePoint Ω₂ C₂ hc₂) ≅
            fiber (fillPoint Ω₂ (subCurve C₂ UX₂ hUX₂ hne₂) (compl_nonempty_of_le hUX₂ hc₂)
              hUX₂),
          ∃ φU : (arithmeticExt Ω (subCurve C UX hUX hne) (compl_nonempty_of_le hUX hc)).Pi ≃ₜ*
              (arithmeticExt Ω₂ (subCurve C₂ UX₂ hUX₂ hne₂) (compl_nonempty_of_le hUX₂ hc₂)).Pi,
            ∀ e, cor38Fill Ω₂ C₂ hc₂ UX₂ hUX₂ hne₂ α₂ (φU e) =
              Φ.pi (cor38Fill Ω C hc UX hUX hne α₀ e)) ∧
    (∀ (UX : C.Xbar.Opens) (hUX : UX ≤ C.U) (hne : (UX : Set C.Xbar).Nonempty)
      (α₀ : fiber (basePoint Ω C hc) ≅
        fiber (fillPoint Ω (subCurve C UX hUX hne) (compl_nonempty_of_le hUX hc) hUX))
      {P : Type u} [Group P] [TopologicalSpace P]
      (φ₁ φ₂ : P ≃ₜ* (arithmeticExt Ω (subCurve C UX hUX hne) (compl_nonempty_of_le hUX hc)).Pi),
      (∀ p, cor38Fill Ω C hc UX hUX hne α₀ (φ₂ p) = cor38Fill Ω C hc UX hUX hne α₀ (φ₁ p)) →
      ∃ n ∈ (cor38Fill Ω C hc UX hUX hne α₀).ker, ∀ p, φ₂ p = n * φ₁ p * n⁻¹)

/-- **[AbsTopII] Cor 3.7, 3.8 for `belyiCusp (Π_X)` over a finite extension of `ℚ_p`**, from the
existence half of the rel-isom-DGC over all finite extensions of `ℚ_p` (`hDGCp`, MR7). Clauses
(b) and (d) carry the premise `HasGaloisBelyiData` (TODO(MR9), see the module docstring). -/
theorem belyiCuspSpecPadic
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{u} p fun L _ _ ↦ RelIsomDGC.Exists L) :
    BelyiCuspSpecPadic p Ω C hc :=
  belyiCusp_spec_padic p Ω C hc hDGCp

end Padic

section CompletionAt

open IsDedekindDomain NumberField

variable {F : Type u} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime] {w : FinitePlace F}
  (hw : residueChar w = p)

/-- **The local Belyi input at a place `K_w`** (MR9 R8b step 3): [AbsTopII] Cor 3.7, 3.8 for
every affine hyperbolic curve over the completion `K_w` of a number field at a finite place
`w ∣ p` (IUT's `K_v`), with its `ℚ_p`-structure `LocalConstruct.padicAlgebra`. Inputs: `hDGCp`
(MR7) and, in (b) and (d), `HasGaloisBelyiData` (TODO(MR9)). -/
theorem belyiCuspSpecPadic_completionAt
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{u} p fun L _ _ ↦ RelIsomDGC.Exists L)
    (Ω : Type u) [Field Ω] [Algebra (completionAt F w) Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic (completionAt F w) Ω] [CharZero Ω] (C : HypCurve (completionAt F w))
    (hc : (C.U : Set C.Xbar)ᶜ.Nonempty) :
    letI := LocalConstruct.padicAlgebra hw
    haveI : FiniteDimensional ℚ_[p] (completionAt F w) := LocalConstruct.finite_padicAlgebra hw
    haveI : IsSlimGk (completionAt F w) Ω := isSlimGk_padic p Ω
    BelyiCuspSpecPadic p Ω C hc :=
  letI := LocalConstruct.padicAlgebra hw
  haveI : FiniteDimensional ℚ_[p] (completionAt F w) := LocalConstruct.finite_padicAlgebra hw
  haveI : IsSlimGk (completionAt F w) Ω := isSlimGk_padic p Ω
  belyiCuspSpecPadic p Ω C hc hDGCp

end CompletionAt

end Iut.Reconstruction
