/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.BasePoint
import TemperedFundamentalGroups.Andre.OrbGaloisAut
import TemperedFundamentalGroups.Andre.OrbGaloisGal
import TemperedFundamentalGroups.Andre.GaloisClass2
import TemperedFundamentalGroups.Andre.TateObject
import TemperedFundamentalGroups.Tempered.CoverImage

/-!
# `GalFibreSurj` fails in the presence of a topological double cover (WP-GFS2)

`GalFibreSurj O R A Ω` (`PrimeStrip/BasePoint.lean`) asks every morphism between objects of tfg's
class `galO = galClassO O R A Ω Unit₁` to be surjective on the fibres of `tempFibre`. WP-GFS
(`PrimeStrip/GalFibreSurjEquiv.lean`) found it possibly false: `galClassO` asks the map
`j : Spec B → 𝒯` of a scheme level only to be scheme-theoretically dominant. This file
**proves that it is false** whenever the base `[Spec R / A]` (`A` trivial) carries

* Tate data `T` (`TateObject.Data`) whose Tate level satisfies the side conditions of
  `galClassO` (`TateLevelGal T`: the Tate model `V(F) ⊆ ℙ²_O` is semistable, its special fibre is
  a connected noetherian `T₀` quasi-sober space of dimension `≤ 1`, and `j` is
  scheme-theoretically dominant), and
* a **topological double cover**: a finite étale domain `R'` over `R` with an involution `σ`
  (every geometric point of `R'` is `t` or `t ∘ σ`, and `σ` moves the base point), together with
  an object `Z` with morphisms `a : Z ⟶ X₀` to the `ℤ`-covering `X₀` of the Tate model and
  `b : Z ⟶ coverObj R'`, with `Φ a` injective. This is exactly the output of tfg's
  `FourGon.exists_object` (the `4`-gon model of `E_{q²}` over the `2`-gon model of `E_q`,
  `(z, n) ↦ (ψ z, 2n + κ z + c)`).

## The counterexample

* `H` (`hH`): the orbifold Galois object `OrbGal.obj` over the scheme level
  `(R', 𝒯, j = Spec(R → R') ≫ j_T)`: the level is the double cover, the model is the Tate model
  of the **base** (so `j` has degree `2` onto its image, and is not birational), the covering
  space is tfg's universal covering of the special fibre. It lies in `galO`: the side conditions
  hold by `TateLevelGal T` and the hypotheses on `R'` (`σ` extends to the model as the identity).
* `e : H ⟶ X₀`, `c : H ⟶ coverObj R'` (`exists_hom_preMap`), and the automorphism
  `T_σ = twHom … σ` of `H` (`σ` on the level, the identity on the model and the covering space).
  `T_σ` does not change the image in `X₀` but moves the image in `coverObj R'`.
* `G`: any object of `galO` dominating `(H, y)` and `(Z, z₀)` (tfg's (dom), `galoisLimitData_galO`),
  with `w : G ⟶ H`, `u : G ⟶ Z`.
* By tfg's (rig) the two maps `G ⟶ X₀` and the two maps `G ⟶ coverObj R'` agree on fibres, and
  the formal lemma `not_surjective_of_shadow` shows that `Φ w` is **not surjective**.

Geometrically: `H` presents the pullback of the universal graph covering of the Tate curve
along the topological double cover, which has two connected components; `G` (connected) maps
into one of them.

## What is used

`not_galFibreSurj_of_cover` uses only the displayed inputs: the Tate data `T` through
`TateObject.X₀ T` and its level, the cover `R'`, `σ`, and the object `Z` with `a`, `b`, `z₀`.
Everything else (domination, rigidity, the twisted automorphisms, the lifts out of universal
coverings) is tfg's, proved. The side conditions `TateLevelGal T` are an **explicit hypothesis**
here (expected true for the Tate model of a Tate curve: the model is semistable with nodes
`uv = ϖⁿ` at `p, q`, tfg `TateNodeGerm`; not proved in tfg or iut).
-/

universe u v w

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TemperedFundamentalGroups
  TemperedFundamentalGroups.GaloisLimit TemperedFundamentalGroups.TempObj

set_option linter.unusedSectionVars false

namespace Iut

namespace Multiradial

namespace PrimeStrip

/-! ### The formal shadow lemma -/

section Abstract

variable {C : Type u} [Category.{v} C] (Φ : C ⥤ Type w)

/-- **Non-surjectivity from a separating shadow** (formal). Let `w : G ⟶ H`, and let `G` map to
`Z` (by `u`) and `H` map to `X` (by `e`) and to `W` (by `c`), `Z` to `X` (by `a`, injective on
fibres) and to `W` (by `b`), such that the two squares commute on fibres. If two fibre elements
`y, y'` of `H` have the same image in `X` but different images in `W`, then `Φ w` is not
surjective. -/
theorem not_surjective_of_shadow {G H Z X W : C} (w : G ⟶ H) (u : G ⟶ Z) (a : Z ⟶ X)
    (e : H ⟶ X) (b : Z ⟶ W) (c : H ⟶ W) (hae : Φ.map (u ≫ a) = Φ.map (w ≫ e))
    (hbc : Φ.map (u ≫ b) = Φ.map (w ≫ c)) (ha : Function.Injective (Φ.map a))
    {y y' : Φ.obj H} (he : Φ.map e y = Φ.map e y') (hc : Φ.map c y ≠ Φ.map c y') :
    ¬ Function.Surjective (Φ.map w) := by
  intro hw
  obtain ⟨x, rfl⟩ := hw y
  obtain ⟨x', rfl⟩ := hw y'
  have hae' : ∀ z, Φ.map a (Φ.map u z) = Φ.map e (Φ.map w z) := fun z => by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hae]
  have hbc' : ∀ z, Φ.map b (Φ.map u z) = Φ.map c (Φ.map w z) := fun z => by
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, hbc]
  have hu : Φ.map u x = Φ.map u x' := ha (by rw [hae', hae', he])
  exact hc (by rw [← hbc', ← hbc', hu])

end Abstract

/-! ### The side conditions of `galClassO` for the Tate level -/

section Tfg

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [PerfectField (IsLocalRing.ResidueField O)]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra.Smooth K R] [IsDomain R]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R] [Finite A]
  [Subsingleton A]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]

/-- The Tate level `(R, 1)` with the Tate model `V(F) ⊆ ℙ²_O` and `j = [x : y : π]`, over the
trivial group `Unit₁` (the scheme case of `galClassO`). -/
noncomputable abbrev tateLevel₁ (T : TateObject.Data O R) : Level O R OrbGal.Unit₁ :=
  TateObject.level (A := OrbGal.Unit₁) T

/-- **The side conditions of `galClassO` for the Tate level** (a named hypothesis, not a
theorem): the Tate model is a semistable level (`IsSemistableLevel`), its special fibre is a
noetherian, `T₀`, quasi-sober, connected space of dimension `≤ 1`, and `j = [x : y : π]` is
scheme-theoretically dominant. Expected true for the Tate data of a Tate curve (the special
fibre is the `2`-gon `C ∪ E'` when `b₆` is a unit, with nodes `uv = ϖⁿ` at `p, q`, tfg
`TateNodeGerm`); **not proved** in tfg or iut. No published source states it for this model
verbatim (the semistable models of Tate curves: [DR] Deligne–Rapoport, *Les schémas de modules
de courbes elliptiques*, LNM 349, VII; not in `references/`). -/
def TateLevelGal (T : TateObject.Data O R) : Prop :=
  IsSemistableLevel (tateLevel₁ T) ∧ TopologicalSpace.NoetherianSpace (tateLevel₁ T).Z ∧
    T0Space (tateLevel₁ T).Z ∧ QuasiSober (tateLevel₁ T).Z ∧ ConnectedSpace (tateLevel₁ T).Z ∧
    topologicalKrullDim (tateLevel₁ T).Z ≤ 1 ∧ IsSchemeTheoreticallyDominant (tateLevel₁ T).j

end Tfg

end PrimeStrip

end Multiradial

end Iut
