/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.ArcLattice

/-!
# Ingredients of the localisation `F^⊚|_v` at `v ∈ V^arc` (MR30 WP-ARC)

IUT I, Example 5.4 (iv) (`references/iut1.txt`, l.9077–9082): at an archimedean `δ`-valuation,
`†F^⊚|δ` is obtained "by applying the functorial algorithm for reconstructing the corresponding
Aut-holomorphic orbispace at `v` given in [AbsTopIII], Corollaries 2.8, 2.9". The
non-archimedean analogue is `Theater/FCircLoc.lean` (WP-H2f): equivariant embeddings
`ι : F̄ ↪ \bar{ℚ}_{p_v}`, the completion of `F̄` along `ι`, and `F^⊚|_v ≅ C_v`.

This file proves the archimedean analogues of the field-theoretic steps:

* **`ArcLocEmb D w`**: embeddings `ι : F̄ ↪ ℂ` restricting to `σ_v = sigmaArc D w` on `F`;
  **`nonempty_arcLocEmb`** (proved; `ℂ` is algebraically closed).
* **`arcLocEmb_curve`** (proved): the curve obtained from `E_F ⊗ F̄` along `ι` is `E_v = EvC D w`,
  whose lattice `Λ_v = lamV D w` is the `D_v`-model of the strips (`ArcLattice.lean`).
* **`dense_range_arcLocEmb`** (proved): `ι(F̄)` is dense in `ℂ`, so the completion of `F̄` along
  `ι` is `ℂ`, the field `K_v` whose `O^▷` is the monoid of the archimedean Frobenioid `C_v`
  (`Angular.orhdC`). This is the archimedean analogue of `L_v(ι(F̄)) = \bar{ℚ}_{p_v}`.

## Why `F^⊚|_v ≅ C_v` at `V^arc` is not stated here (precisely)

**Update (WP-ARC2):** route 2 below is carried out in `Theater/FCircLocArc.lean`: the space is the
set of affine points of `E_v` with the analytic structure of `ℂ²` (`ambStr`), and its isomorphism
with `E_{Λ_v}` is the named debt `WeierstrassAnalyticIso` (Silverman VI Prop 3.6 (b)), which gives
`fCircLocArc` and `fCircLocArcIso : F^⊚|_v ≅ F_v`. The text below records the situation of WP-ARC.

An `F`-constituent at `v ∈ V^arc` (`FArcComp (lamV D v)`) is a triple (Frobenioid, Aut-holomorphic
space, Kummer structure). A localisation of `F^⊚` must produce the *Aut-holomorphic space* from
`F^⊚` along `ι`. The two available routes are both missing:

1. [AbsTopIII] Cor 2.8, 2.9 (the route of the paper): reconstruct the Aut-holomorphic orbispace from
   the étale fundamental group and the place. Not formalised (and not a §3.1 input).
2. Directly: the analytic space `E_v(ℂ) ∖ {O}` of the algebraic curve `E ⊗_ι ℂ = EvC D w`. iut
   has no complex-analytic structure on the points of a Weierstrass curve. It can be transported
   from `E_{Λ_v}` along `z ↦ (℘(z), ℘'(z))` (which lands on `E_v`, `lamV_equation`) once that map is
   a bijection onto `E_v(ℂ) ∖ {O}` (Silverman AEC VI Prop 3.6 (b); not formalised, not assumed).

So putting `(C_v, E_{Λ_v}, κ_v)` (the model `fArcModel (lamV D v)`) in the place of `F^⊚|_v` would
be the model, not a localisation of `F^⊚` (a stand-in); this file does not do it. What WP-ARC
changes is that the model now has the right lattice (caveat H5): before, it was `E_{Λ₀}`
(`j = 1728`) at every `v`, so even route 2 could not end at the model unless `j(E_v) = 1728`.
-/

noncomputable section

namespace Iut.Multiradial.PrimeStrip

open NumberField

/-- **Every subfield of `ℂ` containing `i` is dense** (it contains `ℚ(i)`). -/
theorem dense_of_I_mem (K : Subfield ℂ) (hI : Complex.I ∈ K) : Dense (K : Set ℂ) := by
  let f : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + p.2 * Complex.I
  have hf : Continuous f := by fun_prop
  have hfs : Function.Surjective f := fun z => ⟨(z.re, z.im), Complex.re_add_im z⟩
  have hg : DenseRange (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) :=
    (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
  have hd : DenseRange (f ∘ fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ))) :=
    hfs.denseRange.comp hg hf
  refine hd.mono ?_
  rintro _ ⟨q, rfl⟩
  simp only [Function.comp, f, Complex.ofReal_ratCast]
  exact K.add_mem (SubfieldClass.ratCast_mem K q.1)
    (K.mul_mem (SubfieldClass.ratCast_mem K q.2) hI)

variable (D : InitialThetaData.{0})

/-- **Complex embeddings of `F̄` over `σ_v`** (the archimedean analogue of `Theater.LocEmb`):
`ι : F̄ ↪ ℂ` with `ι|_F = σ_v`. -/
def ArcLocEmb (w : InfinitePlace ↥(fieldOfModuli D.F D.E)) : Type :=
  {ι : D.Fbar →+* ℂ // ι.comp (algebraMap D.F D.Fbar) = sigmaArc D w}

/-- **Such embeddings exist** (proved: `ℂ` is algebraically closed, `F̄/F` is algebraic). -/
theorem nonempty_arcLocEmb (w : InfinitePlace ↥(fieldOfModuli D.F D.E)) :
    Nonempty (ArcLocEmb D w) := by
  letI : Algebra D.F ℂ := (sigmaArc D w).toAlgebra
  have : Algebra.IsAlgebraic D.F D.Fbar := IsAlgClosure.isAlgebraic
  let ι : D.Fbar →ₐ[D.F] ℂ := IsAlgClosed.lift
  exact ⟨⟨ι.toRingHom, RingHom.ext fun x => ι.commutes x⟩⟩

variable {D}

/-- **The curve obtained by localising along `ι` is `E_v`** (proved):
`(E_F ⊗ F̄) ⊗_ι ℂ = EvC D w`. -/
theorem arcLocEmb_curve {w : InfinitePlace ↥(fieldOfModuli D.F D.E)} (ι : ArcLocEmb D w) :
    (D.E.map (algebraMap D.F D.Fbar)).map ι.1 = EvC D w := by
  rw [WeierstrassCurve.map_map, ι.2]; rfl

/-- **`ι(F̄)` is dense in `ℂ`** (proved): it contains `ℚ` and a square root of `-1`. So the
completion of `F̄` along `ι` is `ℂ = K_v`, the field of the archimedean Frobenioid `C_v`. -/
theorem dense_range_arcLocEmb {w : InfinitePlace ↥(fieldOfModuli D.F D.E)} (ι : ArcLocEmb D w) :
    Dense (Set.range ι.1) := by
  haveI : IsAlgClosed D.Fbar := IsAlgClosure.isAlgClosed D.F
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : D.Fbar) (n := 2) two_pos
  have hsq : ι.1 x ^ 2 = -1 := by rw [← map_pow, hx, map_neg, map_one]
  have hI : Complex.I ∈ ι.1.fieldRange := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq.trans Complex.I_sq.symm) with h | h
    · exact ⟨x, h⟩
    · exact ⟨-x, by rw [map_neg, h, neg_neg]⟩
  have := dense_of_I_mem _ hI
  simpa [RingHom.coe_fieldRange] using this

end Iut.Multiradial.PrimeStrip
