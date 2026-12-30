/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.BasePoint
import Iut.Multiradial.PrimeStrip.FibreIso

/-!
# Equivalent forms of `GalFibreSurj`, and why it is false as formalised (WP-GFS, WP-GFS2)

`GalFibreSurj O R A Ω` (`PrimeStrip/BasePoint.lean`) says: at every base point `V`, every
morphism `f : G ⟶ H` between objects of tfg's class `galO = galClassO O R A Ω Unit₁` of orbifold
Galois objects is surjective on the fibres of `tempFibre O R A V hV`. Its instance
`PivGalSurjO D v` (`PrimeStrip/PivBadH3.lean`) was the conjunct `PivGalSurj` of `Phase1StripHyp`
until WP-GALOI, which replaced it by `GalFibreSurjOI` for tfg's open-immersion class `galOI`
(`PrimeStrip/GalOI.lean`; the equivalent forms below are restated there for `galOI`).

WP-GFS was asked to prove it. **It was not proved.** WP-GFS2 then proved it **false** in the
presence of a topological double cover (`not_galFibreSurj_of_cover`,
`PrimeStrip/GalFibreCounter.lean`) and `PivGalSurjO D v` false given two named inputs at `X̲_v`
(`not_pivGalSurjO`, `PrimeStrip/PivGalSurjFalse.lean`); see the end of this docstring.
This file contains what WP-GFS proved:

* `surjective_map_iff_lift` (**formal**, abstract): for a class `𝒢` with (gal) and (rig) and a
  morphism `f : G ⟶ H` between objects of `𝒢` with `Φ G` nonempty, `Φ f` is surjective iff every
  automorphism `σ` of `H` lifts along `f` on fibres: `Φ (τ ≫ f) = Φ (f ≫ σ)` for some
  automorphism `τ` of `G` (the form "`Aut G → Aut H` is onto" of the former TODO(MR13));
* `surjective_map_of_transitive` (**formal**, abstract): if `Aut Φ` acts transitively on `Φ H`
  and `Φ G` is nonempty, `Φ f` is surjective (the image of `Φ f` is `Aut Φ`-stable by
  naturality);
* the instances `galFibreSurj_iff_lift` and `galFibreSurj_iff_trans`: `GalFibreSurj O R A Ω` is
  equivalent to the lifting form, and (given the countability hypothesis `hctbl` at every base
  point, the form of `PivCountable`) to **transitivity of `temperedPi1 O R A V hV` on the fibres
  of all objects of `galO`** at every `V` (`GalFibreTrans`). The direction
  `GalFibreSurj → GalFibreTrans` is iut's `exists_fibreAut_app_eq` (`PrimeStrip/FibreIso.lean`).
  `galFibreTrans_of_galFibreSurj` and `galFibreSurj_iff_trans` also take `hp`, `hR` (a prime in
  the maximal ideal of `O`, and `ringKrullDim R = 1`).

So `GalFibreSurj` holds iff every object of `galO` is "connected" in the sense that the tempered
fundamental group acts transitively on its fibre. None of these results proves `GalFibreSurj`.

## Why `GalFibreSurj` is false as formalised

An object of `galClassO` is (isomorphic to) `OrbGal.obj D hX …`, built from a scheme level
`Lv₁ = (B, model 𝒯, j : Spec B → 𝒯)`. Among the conditions of `galClassO`, `j` is only required
to be **scheme-theoretically dominant**, not birational onto the generic fibre of `𝒯` and not an
open immersion. Its fibre is `{(t, p)}`: `t : B →ₐ[R] Ω` and `p` a point of the universal
covering `Z̃` of the special fibre `Z` of `𝒯` over `sp(j ∘ t)`, up to `H⁰`. `Aut` of the object
always acts transitively on this fibre through the deck group of `Z̃ → Z` (tfg's (gal)
`isGaloisClass_galClassO`). This does **not** make the tempered covering it presents connected.

Sketch of a counterexample in the **scheme case** `A = 1` (not formalised; WP-GFS's analysis).
Let `E = 𝔾_m / q^ℤ` be a Tate curve over `K` with `v(q) = m`, `m` even and large, let `R` be
the coordinate ring of `U = E ∖ {0}`, and take `B = R` (trivial level, `S = 1`).

* `H`: the model `𝒯_H` of `E` whose special fibre is the `m/2`-gon (vertices at the even points
  of the skeleton `ℝ/mℤ`; its nodes are `uv = ϖ²`, allowed by tfg's `IsSemistable`), and
  `j_H = [2] ∘ (U ⊆ E) : Spec R → 𝒯_H`. It is scheme-theoretically dominant, and the
  conditions `hgal`, `hsym`, `hact` of `galClassO` are trivial for `B = R`, `A = 1`.
* `G`: the regular `m`-gon model `𝒯_G` of `E` with `j_G : U ⊆ E` the inclusion.
* `f : G ⟶ H`: level part `id_R`. Model part `ψ : 𝒯_G → 𝒯_H` extends `[2]`; on skeleta it is
  `x ↦ 2x`, so each edge `[i, i+1]` goes to the edge `[2i, 2i+2]`. Covering part: a lift of
  `ψ_s ∘ p_G` through `p_H`.

Since `B = R`, both fibres are fibres of universal coverings: `Φ G ≅ π₁(Z_G) = ℤ` and
`Φ H ≅ π₁(Z_H) = ℤ`. `Φ f` is induced by `ψ_s`, which wraps the cycle of `Z_G` twice around the
cycle of `Z_H`. So `Φ f` is the inclusion of a coset of `2ℤ` and is **not surjective**. In
geometric terms, `H` presents the pullback of the universal graph covering of `E` along `[2]`,
which has two connected components.

Not checked: that `ψ` exists as a morphism of the given projective models; that tfg's universal
covering of the Zariski-topology special fibre of the `m/2`-gon (`m/2 ≥ 3`) has fibre `ℤ`; and
that the analogous construction works for the presentation `DGv D v` of `X̲_v` (the instance
`PivGalSurj D v`; the conditions `hsym`, `hact` then have to be arranged for `A`).
**WP-GFS2 (formalised, a variant of this sketch).** Instead of `[2]` on the models, the level is
enlarged: `H` is the orbifold Galois object over the level `(R', 𝒯_T, Spec(R → R') ≫ j_T)`, `R'`
a topological double cover (the `4`-gon input of tfg's `FourGon`, i.e. the `2`-isogeny
`E_{q²} → E_q`, `u ↦ u`) and `𝒯_T` the Tate model of the base. `not_galFibreSurj_of_cover`
(`PrimeStrip/GalFibreCounter.lean`, proved, standard axioms) shows `¬ GalFibreSurj` from the
hypothesis `TateLevelGal T` (side conditions of `galClassO` for the Tate model: semistable,
noetherian special fibre of dimension `≤ 1`, `j` dominant; expected true, not proved) and the
cover data;
`not_pivGalSurjO` (`PrimeStrip/PivGalSurjFalse.lean`; before WP-GALOI `not_pivGalSurj`,
`not_phase1StripHyp`) instantiates it at
`DGv D v` with the two named inputs `TateLevelGalV`, `FourGonCoverV` (expected true, not
proved). So `GalFibreSurj` and `PivGalSurjO` are marked **false as formalised (modulo these
inputs)** in `scripts/debts.txt`; before WP-GALOI this made `Phase1StripHyp D` false unless an
input fails.

**The corrected form (WP-GALOI).** tfg PR #4 (commit `1f3ea1c`) restricts `galO` to the class
`galOI = galClassOI O R A Ω Unit₁` of the objects whose `j` is an open immersion and proves (dom)
for it (`isDominating_galClassOI`, from the proved `Statement.StrongComponentASOI`: W10 with an
open-immersion `j₁`), so `galoisLimitData_galOI` holds unconditionally. iut's
`PrimeStrip/GalOI.lean` states `GalFibreSurjOI` (a named debt, not proved), the change of base
point from it, and its equivalent forms; `PivGalSurj D v` is now `GalFibreSurjOI` at `DGv D v`.
The counterexample above is not in `galOI` (`not_galOI_coverTateObj`,
`PrimeStrip/GalOICounter.lean`). The corrected surjectivity is tempered Galois theory for
**connected** tempered coverings ([Andre] = Y. André, *Period mappings and differential
equations. From ℂ to ℂ_p*, MSJ Memoirs 12 (2003), Ch. III, for André's category; not in
`references/`, not checked line by line), and it still needs tfg's category to be compared with
André's. Not done.
-/

universe u v w

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.GaloisLimit

set_option linter.unusedSectionVars false

namespace Iut

namespace Multiradial

namespace PrimeStrip

/-! ### Abstract equivalent forms -/

namespace GaloisLimit

variable {C : Type u} [Category.{v} C] {Φ : C ⥤ Type w} {𝒢 : ObjectProperty C}

/-- **Surjectivity onto a transitive fibre** (formal). If `Aut Φ` acts transitively on `Φ H` and
`Φ G` is nonempty, then `Φ f` is surjective for every `f : G ⟶ H`: the image of `Φ f` is stable
under `Aut Φ` by naturality. -/
theorem surjective_map_of_transitive {G H : C} (f : G ⟶ H) (hne : Nonempty (Φ.obj G))
    (htr : ∀ y y' : Φ.obj H, ∃ α : FibreAut Φ, α.app H y = y') :
    Function.Surjective (Φ.map f) := by
  intro y
  obtain ⟨x⟩ := hne
  obtain ⟨α, hα⟩ := htr (Φ.map f x) y
  exact ⟨α.app G x, by rw [← FibreAut.app_naturality, hα]⟩

/-- **Surjectivity on fibres as lifting of automorphisms** (formal). For `G, H ∈ 𝒢` with (gal)
and (rig) and `Φ G` nonempty, `Φ f` is surjective iff every automorphism `σ` of `H` lifts along
`f` on fibres to an automorphism `τ` of `G`. -/
theorem surjective_map_iff_lift (hgal : IsGaloisClass Φ 𝒢) (hrig : IsRigid Φ 𝒢) {G H : C}
    (hG : 𝒢 G) (hH : 𝒢 H) (hne : Nonempty (Φ.obj G)) (f : G ⟶ H) :
    Function.Surjective (Φ.map f) ↔
      ∀ σ : H ≅ H, ∃ τ : G ≅ G, Φ.map (τ.hom ≫ f) = Φ.map (f ≫ σ.hom) := by
  obtain ⟨x⟩ := hne
  constructor
  · intro hs σ
    obtain ⟨x', hx'⟩ := hs (Φ.map σ.hom (Φ.map f x))
    obtain ⟨τ, hτ⟩ := hgal G hG x x'
    refine ⟨τ, hrig G hG _ _ x ?_⟩
    rw [Functor.map_comp_apply, Functor.map_comp_apply, hτ, hx']
  · intro hl y
    obtain ⟨σ, hσ⟩ := hgal H hH (Φ.map f x) y
    obtain ⟨τ, hτ⟩ := hl σ
    refine ⟨Φ.map τ.hom x, ?_⟩
    rw [← Functor.map_comp_apply, hτ, Functor.map_comp_apply, hσ]

end GaloisLimit

/-! ### The instances for tfg's orbifold Galois objects -/

section Tfg

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [PerfectField (IsLocalRing.ResidueField O)]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra.Smooth K R] [IsDomain R]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R] [Finite A]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]

variable (O R A Ω) in
/-- **Transitivity of the tempered fundamental group on the fibres of the orbifold Galois
objects**, at every base point: for every `H ∈ galO` and `y, y' ∈ Φ_V H` some
`α ∈ temperedPi1 O R A V hV` has `α_H(y) = y'`. Equivalent to `GalFibreSurj O R A Ω` given the
countability hypothesis at every base point (`galFibreSurj_iff_trans`); like `GalFibreSurj`
it is **false as formalised** given a topological double cover (see the module docstring and
`not_galFibreSurj_of_cover`). -/
def GalFibreTrans : Prop :=
  ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O) (H : TempObj O R A),
    galO O R A Ω H → ∀ y y' : (tempFibre O R A V hV).obj H,
      ∃ α : temperedPi1 O R A V hV, α.app H y = y'

/-- **`GalFibreSurj` as lifting of automorphisms** (formal, from tfg's (gal), (rig) and the
nonempty fibres of `galO`): `GalFibreSurj O R A Ω` holds iff at every base point every
automorphism of `H ∈ galO` lifts on fibres along every morphism `f : G ⟶ H` from `G ∈ galO`. -/
theorem galFibreSurj_iff_lift :
    GalFibreSurj O R A Ω ↔
      ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O) (G H : TempObj O R A),
        galO O R A Ω G → galO O R A Ω H → ∀ (f : G ⟶ H) (σ : H ≅ H), ∃ τ : G ≅ G,
          (tempFibre O R A V hV).map (τ.hom ≫ f) = (tempFibre O R A V hV).map (f ≫ σ.hom) := by
  refine forall_congr' fun V => forall_congr' fun hV => forall_congr' fun G =>
    forall_congr' fun H => forall_congr' fun hG => forall_congr' fun hH => forall_congr' fun f =>
      ?_
  exact GaloisLimit.surjective_map_iff_lift (isGaloisClass_galClassO V hV _)
    (isRigid_galClassO V hV _) hG hH (nonempty_fibre_galClassO V hV _ G hG) f

/-- **Transitivity implies `GalFibreSurj`** (formal: `surjective_map_of_transitive` with the
nonempty fibres of `galO`). -/
theorem galFibreSurj_of_trans (h : GalFibreTrans O R A Ω) : GalFibreSurj O R A Ω :=
  fun V hV G H hG hH f =>
    GaloisLimit.surjective_map_of_transitive f (nonempty_fibre_galClassO V hV _ G hG)
      (h V hV H hH)

/-- **`GalFibreSurj` implies transitivity**, given the countability hypothesis `hctbl` at every
base point (iut's `exists_fibreAut_app_eq`, with tfg's (gal), (dom), (rig) for `galO`). -/
theorem galFibreTrans_of_galFibreSurj
    (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)
    (hctbl : ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O),
      ∃ s : ℕ → PtGal (tempFibre O R A V hV) (galO O R A Ω), ∀ q, ∃ n, Nonempty (s n ⟶ q))
    (h : GalFibreSurj O R A Ω) : GalFibreTrans O R A Ω := by
  intro V hV H hH y y'
  obtain ⟨hgal, hdom, hrig⟩ := galoisLimitData_galO (R := R) (A := A) V hV hp hR
  exact GaloisLimit.exists_fibreAut_app_eq hgal hdom hrig (nonempty_fibre_galClassO V hV _)
    (h V hV) (hctbl V hV) ⟨H, hH, y⟩ y'

/-- **`GalFibreSurj` iff transitivity of `temperedPi1` on the fibres of `galO`**, given the
countability hypothesis at every base point. -/
theorem galFibreSurj_iff_trans
    (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)
    (hctbl : ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O),
      ∃ s : ℕ → PtGal (tempFibre O R A V hV) (galO O R A Ω), ∀ q, ∃ n, Nonempty (s n ⟶ q)) :
    GalFibreSurj O R A Ω ↔ GalFibreTrans O R A Ω :=
  ⟨galFibreTrans_of_galFibreSurj hp hR hctbl, galFibreSurj_of_trans⟩

end Tfg

end PrimeStrip

end Multiradial

end Iut
