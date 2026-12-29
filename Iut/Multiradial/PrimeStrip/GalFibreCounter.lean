/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.BasePoint
import TemperedFundamentalGroups.Andre.OrbGaloisAut
import TemperedFundamentalGroups.Andre.OrbGaloisGal
import TemperedFundamentalGroups.Andre.GaloisClass2
import TemperedFundamentalGroups.Andre.TateFourGonCover
import TemperedFundamentalGroups.Andre.TateObject
import TemperedFundamentalGroups.Tempered.CoverImage

/-!
# `GalFibreSurj` fails in the presence of a topological double cover (WP-GFS2)

`GalFibreSurj O R A Ω` (`PrimeStrip/BasePoint.lean`) asks every morphism between objects of tfg's
class `galO = galClassO O R A Ω Unit₁` to be surjective on the fibres of `tempFibre`. WP-GFS
(`PrimeStrip/GalFibreSurjEquiv.lean`) found it possibly false: `galClassO` asks the map
`j : Spec B → 𝒯` of a scheme level only to be scheme-theoretically dominant. This file
**proves that it is false** whenever the base `[Spec R / A]` (`A` trivial) carries

* Tate data `T` (`TateObject.Data`) whose Tate level satisfies the remaining side conditions of
  `galClassO` (`TateLevelGal T`: the Tate model `V(F) ⊆ ℙ²_O` is semistable, its special fibre is
  noetherian of dimension `≤ 1`, and `j` is scheme-theoretically dominant; that the special
  fibre is `T₀`, quasi-sober and connected is proved here), and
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

/-- **The special fibre of the Tate model is quasi-sober** (proved: a closed subspace of a
scheme). -/
lemma quasiSober_tateLevel₁ [IsReduced R] (T : TateObject.Data O R) :
    QuasiSober (tateLevel₁ T).Z := by
  have hcl : IsClosed (specialFibre (tateLevel₁ T).c.toSpec) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _ |>.2
      (IsLocalRing.maximalIdeal.isMaximal O)).preimage (tateLevel₁ T).c.toSpec.continuous
  exact hcl.isClosedEmbedding_subtypeVal.quasiSober

/-- **The special fibre of the Tate model is connected** (proved: tfg's decomposition `C ∪ E'`
with `C`, `E'` connected meeting in `p`, `TateObject.decomp_spec`). -/
lemma connectedSpace_tateLevel₁ [IsReduced R] (T : TateObject.Data O R) :
    ConnectedSpace (tateLevel₁ T).Z := by
  obtain ⟨hp, -, -, hC, hE⟩ := TateObject.decomp_spec (A := OrbGal.Unit₁) T
  set D := TateObject.decomp (A := OrbGal.Unit₁) T
  have hpC : TateModel.pZ T.π T.b₄ T.b₆ T.π_mem ∈ D.Cp := by rw [hp]; rfl
  refine connectedSpace_iff_univ.2 ⟨⟨_, Set.mem_univ (TateModel.pZ T.π T.b₄ T.b₆ T.π_mem)⟩, ?_⟩
  rw [← D.union]
  exact hC.union _ (D.mem_C_of_mem_Cp hpC) (D.mem_E_of_mem_Cp hpC) hE

/-- **The remaining side conditions of `galClassO` for the Tate level** (a named hypothesis,
not a theorem): the Tate model is a semistable level (`IsSemistableLevel`), its special fibre is
a noetherian space of dimension `≤ 1`, and `j = [x : y : π]` is scheme-theoretically dominant.
(The other conditions on the special fibre are proved: `T₀` by instance, `quasiSober_tateLevel₁`,
`connectedSpace_tateLevel₁`.) Expected true for the Tate data of a Tate curve (the special fibre
is the `2`-gon `C ∪ E'` when `b₆` is a unit, with nodes `uv = ϖⁿ` at `p, q`, tfg
`TateNodeGerm`; `j` is dominant when `x` is transcendental, tfg `TateSurjective`); **not
proved** in tfg or iut. No published source states it for this model verbatim (the semistable
models of Tate curves: [DR] Deligne–Rapoport, *Les schémas de modules de courbes elliptiques*,
LNM 349, VII; not in `references/`). -/
def TateLevelGal (T : TateObject.Data O R) : Prop :=
  IsSemistableLevel (tateLevel₁ T) ∧ TopologicalSpace.NoetherianSpace (tateLevel₁ T).Z ∧
    topologicalKrullDim (tateLevel₁ T).Z ≤ 1 ∧ IsSchemeTheoreticallyDominant (tateLevel₁ T).j

/-! ### The level `(R', 𝒯_T, Spec(R → R') ≫ j_T)` -/

section Cover

variable (T : TateObject.Data O R) (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra.Etale R R']
  [Module.Finite R R']

variable (R) in
/-- The cover `R'` as a level of the scheme `Spec R` (trivial group). -/
noncomputable abbrev coverLevel₁ : FiniteLevel R OrbGal.Unit₁ := (coverEt R OrbGal.Unit₁ R').level

instance : Subsingleton (coverLevel₁ R R').H := ⟨fun g h => by
  obtain ⟨_, hg⟩ := g.2
  obtain ⟨_, hh⟩ := h.2
  exact Subtype.ext (hg.symm.trans hh)⟩

/-- The `R`-algebra map `(R, 1) → R'` of levels (`R[∅] ⧸ 0 ≅ R → R'`). -/
noncomputable def m₁ : (tateLevel₁ T).L.B →ₐ[R] (coverLevel₁ R R').B :=
  (Algebra.ofId R _).comp (TateObject.unitEquiv R).toAlgHom

lemma m₁_comp_levelStructureMap :
    (m₁ T R' : (tateLevel₁ T).L.B →+* (coverLevel₁ R R').B).comp
        (levelStructureMap O R OrbGal.Unit₁ (tateLevel₁ T).L) =
      levelStructureMap O R OrbGal.Unit₁ (coverLevel₁ R R') := by
  ext x
  simp only [levelStructureMap, RingHom.coe_comp, Function.comp_apply]
  exact (m₁ T R').commutes _

/-- **The level of `H`**: the double cover `R'` with the Tate model of the base and
`j = Spec(R → R') ≫ j_T` (not birational onto its image). -/
noncomputable def coverTateLevel : Level O R OrbGal.Unit₁ where
  L := coverLevel₁ R R'
  c := (tateLevel₁ T).c
  j := Spec.map (CommRingCat.ofHom (m₁ T R' : (tateLevel₁ T).L.B →+* (coverLevel₁ R R').B)) ≫
    (tateLevel₁ T).j
  j_toSpec := by
    rw [Category.assoc, (tateLevel₁ T).j_toSpec, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      m₁_comp_levelStructureMap]
  ρ := 1
  ρ_toSpec _ := Category.id_comp _
  ρ_j g := by
    rw [Subsingleton.elim g 1, map_one]
    change _ = _ ≫ 𝟙 _
    rw [Category.comp_id]
    convert Category.id_comp _
    rw [← Spec.map_id]
    rfl

lemma coverE_m₁ (z : (tateLevel₁ T).L.B) :
    coverE R OrbGal.Unit₁ R' (m₁ T R' z) = algebraMap R R' (TateObject.unitEquiv R z) :=
  (coverE R OrbGal.Unit₁ R').commutes _

lemma injective_m₁ (hinjR : Function.Injective (algebraMap R R')) :
    Function.Injective (m₁ T R') := by
  intro x y h
  apply (TateObject.unitEquiv R).injective
  apply hinjR
  rw [← coverE_m₁, ← coverE_m₁, h]

lemma isIntegral_m₁ : (m₁ T R' : (tateLevel₁ T).L.B →+* (coverLevel₁ R R').B).IsIntegral := by
  intro x
  haveI := (coverLevel₁ R R').finite
  have hx : IsIntegral R x := Algebra.IsIntegral.isIntegral x
  obtain ⟨p, hpm, hp⟩ := hx
  refine ⟨p.map (TateObject.unitEquiv R).symm.toRingEquiv.toRingHom, hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  convert hp using 2
  ext r
  change algebraMap R _ (TateObject.unitEquiv R ((TateObject.unitEquiv R).symm r)) = _
  rw [AlgEquiv.apply_symm_apply]

lemma isSchemeTheoreticallyDominant_specMap_m₁ (hinjR : Function.Injective (algebraMap R R')) :
    IsSchemeTheoreticallyDominant
      (Spec.map (CommRingCat.ofHom (m₁ T R' : (tateLevel₁ T).L.B →+* (coverLevel₁ R R').B))) := by
  haveI : Surjective
      (Spec.map (CommRingCat.ofHom (m₁ T R' : (tateLevel₁ T).L.B →+* (coverLevel₁ R R').B))) :=
    ⟨(isIntegral_m₁ T R').comap_surjective (injective_m₁ T R' hinjR)⟩
  haveI : _root_.IsReduced (tateLevel₁ T).L.B :=
    inferInstanceAs (_root_.IsReduced (TateObject.unitLevel R OrbGal.Unit₁).B)
  exact IsSchemeTheoreticallyDominant.of_isDominant _

end Cover

/-! ### The counterexample -/

section Main

variable (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

include V hV in
/-- **`GalFibreSurj` is false in the presence of a topological double cover** (WP-GFS2). Given
Tate data `T` on `R` whose Tate level satisfies the side conditions of `galClassO`
(`TateLevelGal T`, a hypothesis), a finite étale domain `R'` over `R` with an involution `σ`
(every geometric point of `R'` is `t` or `t ∘ σ`; `σ` moves the base point of `R'`), and an
object `Z` with `a : Z ⟶ X₀` injective on fibres and `b : Z ⟶ coverObj R'` through the base
points (the output of tfg's `FourGon.exists_object`), `GalFibreSurj O R A Ω` fails.

Proof: the object `H ∈ galO` over the level `coverTateLevel T R'` (the Tate model of the base,
`j = Spec(R → R') ≫ j_T`), its maps to `X₀` and `coverObj R'`, its twisted automorphism by `σ`,
an object `G ∈ galO` dominating `H` and `Z` (tfg's (dom)), tfg's (rig), and
`not_surjective_of_shadow`. Uses only the displayed hypotheses. -/
theorem not_galFibreSurj_of_cover
    (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)
    (T : TateObject.Data O R) (hT : TateLevelGal T)
    (R' : Type u) [CommRing R'] [Algebra R R'] [Algebra.Etale R R'] [Module.Finite R R']
    [IsDomain R'] [Algebra R' Ω] [IsScalarTower R R' Ω]
    (hinjR : Function.Injective (algebraMap R R'))
    (σ : R' ≃ₐ[R] R') (hσ : ∀ t t' : R' →ₐ[R] Ω, t' = t ∨ t' = t.comp σ.toAlgHom)
    (hne : ∃ b : R', algebraMap R' Ω (σ b) ≠ algebraMap R' Ω b)
    (Z : TempObj O R A) (a : Z ⟶ TateObject.X₀ (A := A) T) (b : Z ⟶ coverObj O R A R')
    (z₀ : (tempFibre O R A V hV).obj Z)
    (ha : (tempFibre O R A V hV).map a z₀ = TateObject.basePoint (A := A) T V hV)
    (hb : (tempFibre O R A V hV).map b z₀ = coverFibrePt V hV)
    (hinj : Function.Injective ((tempFibre O R A V hV).map a)) :
    ¬ GalFibreSurj O R A Ω := by
  classical
  intro hs
  obtain ⟨hss, hN, hdim, hdomT⟩ := hT
  let Lv₁ : Level O R OrbGal.Unit₁ := coverTateLevel T R'
  haveI : TopologicalSpace.NoetherianSpace Lv₁.Z := hN
  haveI : T0Space Lv₁.Z := inferInstanceAs (T0Space (tateLevel₁ T).Z)
  haveI : QuasiSober Lv₁.Z := quasiSober_tateLevel₁ T
  haveI : ConnectedSpace Lv₁.Z := connectedSpace_tateLevel₁ T
  haveI : Subsingleton Lv₁.L.H := inferInstanceAs (Subsingleton (coverLevel₁ R R').H)
  have hdim₁ : topologicalKrullDim Lv₁.Z ≤ 1 := hdim
  let z₁ : Lv₁.Z := Classical.arbitrary _
  -- the coded double cover
  let eB : Lv₁.L.B ≃ₐ[R] R' := coverE R OrbGal.Unit₁ R'
  let σB : Lv₁.L.B ≃ₐ[R] Lv₁.L.B := (eB.trans σ).trans eB.symm
  -- the base point of `H`
  let qc := Quotient.out (coverFibrePt (O := O) (R := R) (A := A) (R' := R') V hV)
  let t₀ : Lv₁.L.B →ₐ[R] Ω := qc.1.1
  haveI : Nontrivial Lv₁.L.B := t₀.domain_nontrivial
  -- the conditions of `galClassO` for `Lv₁`
  have hgal : ∀ t t' : Lv₁.L.B →ₐ[R] Ω, ∃ δ : Lv₁.L.B ≃ₐ[R] Lv₁.L.B,
      t.comp (δ : Lv₁.L.B →ₐ[R] Lv₁.L.B) = t' := by
    intro t t'
    rcases hσ (t.comp eB.symm.toAlgHom) (t'.comp eB.symm.toAlgHom) with h | h
    · refine ⟨AlgEquiv.refl, AlgHom.ext fun x => ?_⟩
      have := DFunLike.congr_fun h (eB x)
      simpa using this.symm
    · refine ⟨σB, AlgHom.ext fun x => ?_⟩
      have := DFunLike.congr_fun h (eB x)
      simp only [AlgHom.comp_apply] at this
      simpa [σB] using this.symm
  have hidem : ∀ e : Lv₁.L.B, IsIdempotentElem e → e = 0 ∨ e = 1 := by
    intro e he
    rcases (IsIdempotentElem.iff_eq_zero_or_one.1 (he.map eB)) with h | h
    · exact Or.inl (eB.injective (h.trans (map_zero eB).symm))
    · exact Or.inr (eB.injective (h.trans (map_one eB).symm))
  have hsym : ∀ a : A, ∃ γ : SemilinearAut R A Lv₁.L.B, γ.a = a :=
    fun a => ⟨1, Subsingleton.elim _ _⟩
  have hjσ : ∀ γ : SemilinearAut R A Lv₁.L.B, Lv₁.j ≫ 𝟙 _ =
      Spec.map (CommRingCat.ofHom (γ.σ : Lv₁.L.B →+* Lv₁.L.B)) ≫ Lv₁.j := by
    intro γ
    rw [Category.comp_id]
    change Spec.map (CommRingCat.ofHom (m₁ T R' : (tateLevel₁ T).L.B →+* (coverLevel₁ R R').B)) ≫
        (tateLevel₁ T).j = Spec.map (CommRingCat.ofHom (γ.σ : Lv₁.L.B →+* Lv₁.L.B)) ≫
      Spec.map (CommRingCat.ofHom (m₁ T R' : (tateLevel₁ T).L.B →+* (coverLevel₁ R R').B)) ≫
        (tateLevel₁ T).j
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    refine RingHom.ext fun x => ?_
    exact (SemilinearAut.σ_algebraMap_of_a_eq_one (g := γ) (Subsingleton.elim _ _)
      (TateObject.unitEquiv R x)).symm
  have hact : ∀ γ : SemilinearAut R A Lv₁.L.B, ∃ ψ : Lv₁.c.scheme ⟶ Lv₁.c.scheme,
      ψ ≫ Lv₁.c.toSpec = Lv₁.c.toSpec ∧
      Lv₁.j ≫ ψ = Spec.map (CommRingCat.ofHom (γ.σ : Lv₁.L.B →+* Lv₁.L.B)) ≫ Lv₁.j :=
    fun γ => ⟨𝟙 _, Category.id_comp _, hjσ γ⟩
  haveI hdom : IsSchemeTheoreticallyDominant Lv₁.j := by
    haveI := hdomT
    haveI := isSchemeTheoreticallyDominant_specMap_m₁ T R' hinjR
    change IsSchemeTheoreticallyDominant (Spec.map (CommRingCat.ofHom
      (m₁ T R' : (tateLevel₁ T).L.B →+* (coverLevel₁ R R').B)) ≫ (tateLevel₁ T).j)
    infer_instance
  -- the object `H`
  let hpU := universalCovering.isUniversalCovering.{u, u, u} hdim₁ z₁
  let hcU := hpU.countable_fibre
  let X₁ : TempObj O R OrbGal.Unit₁ := GaloisObject.universalObj Lv₁ hdim₁ z₁
  haveI : Subsingleton X₁.Lv.L.H := inferInstanceAs (Subsingleton Lv₁.L.H)
  haveI : Nontrivial X₁.Lv.L.B := inferInstanceAs (Nontrivial Lv₁.L.B)
  let D : IndData (OrbGal.μ₁ A OrbGal.Unit₁) X₁ :=
    OrbGal.data X₁ PUnit.{u + 1} 1 (fun a => ⟨1, Subsingleton.elim _ _⟩)
  have hX : IndFaithful X₁ := OrbGal.indFaithful
  let H : TempObj O R A := OrbGal.obj D hX hpU hcU
  have hH : galO O R A Ω H := ⟨Lv₁, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, hdim₁, z₁, D, hX, ⟨t₀⟩, hgal, hidem, hsym, hact, hss, hdom, ⟨Iso.refl _⟩⟩
  -- its base point
  haveI := hpU.connectedSpace
  obtain ⟨e₀, he₀⟩ := hpU.isCoveringMap.surjective_of_connectedSpace (Lv₁.sp V hV t₀)
  let q₀ : PreFibre Ω V hV H := OrbGal.basePre D hX hpU hcU V hV t₀ e₀ he₀
  let y : (tempFibre O R A V hV).obj H := Quotient.mk _ q₀
  -- the map `e : H ⟶ X₀`
  let X₀ := TateObject.X₀ (A := A) T
  haveI hsub : Subsingleton (X₀.Lv.L.B →ₐ[R] Ω) :=
    inferInstanceAs (Subsingleton ((TateObject.unitLevel R A).B →ₐ[R] Ω))
  let mX : X₀.Lv.L.B →ₐ[R] X₁.Lv.L.B := m₁ T R'
  have hθX : ∀ s : D.S, (((1 : D.S →* X₀.Lv.L.H) s : X₀.Lv.L.H) :
      SemilinearAut R A X₀.Lv.L.B).a = D.α s := fun _ => Subsingleton.elim _ _
  have hdSX : 𝟙 X₁.Lv.c.scheme ≫ X₀.Lv.c.toSpec = X₁.Lv.c.toSpec := Category.id_comp _
  have hdjX : X₁.Lv.j ≫ 𝟙 X₁.Lv.c.scheme =
      Spec.map (CommRingCat.ofHom (mX : X₀.Lv.L.B →+* X₁.Lv.L.B)) ≫ X₀.Lv.j := by
    rw [Category.comp_id]
    rfl
  obtain ⟨e, -, he⟩ := exists_hom_preMap V hV (Lv := D.lv hX)
    (hp := OrbGal.isUniversalCovering_proj D hX hpU) (hc := OrbGal.countable_proj D hX hcU)
    (OrbGal.indℓ D hX mX 1 hθX hdSX hdjX) (OrbGal.indℓ_isEquivariant D hX mX 1 hθX hdSX hdjX)
    q₀ e₀ rfl (Quotient.out (TateObject.basePoint (A := A) T V hV))
    (Subsingleton.elim _ _)
  -- the map `c : H ⟶ coverObj R'`
  let Y := coverObj O R A R'
  haveI : IsIso (TemperedFundamentalGroups.ModelCode.trivial O).toSpec :=
    TemperedFundamentalGroups.ModelCode.instIsIsoSchemeToSpecTrivial
  let mC : Y.Lv.L.B →ₐ[R] X₁.Lv.L.B := AlgHom.id R X₁.Lv.L.B
  have hθC : ∀ s : D.S, (((1 : D.S →* Y.Lv.L.H) s : Y.Lv.L.H) :
      SemilinearAut R A Y.Lv.L.B).a = D.α s := fun _ => Subsingleton.elim _ _
  let domC : X₁.Lv.c.scheme ⟶ (TemperedFundamentalGroups.ModelCode.trivial O).scheme :=
    X₁.Lv.c.toSpec ≫ inv (TemperedFundamentalGroups.ModelCode.trivial O).toSpec
  have hdSC : domC ≫ (TemperedFundamentalGroups.ModelCode.trivial O).toSpec =
      X₁.Lv.c.toSpec := by
    simp only [domC, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hdjC : X₁.Lv.j ≫ domC =
      Spec.map (CommRingCat.ofHom (mC : Y.Lv.L.B →+* X₁.Lv.L.B)) ≫
        Spec.map (CommRingCat.ofHom (levelStructureMap O R A Y.Lv.L)) ≫
          inv (TemperedFundamentalGroups.ModelCode.trivial O).toSpec := by
    simp only [domC]
    rw [← Category.assoc, X₁.Lv.j_toSpec, ← Category.assoc, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
    rfl
  obtain ⟨c, hcℓ, hc⟩ := exists_hom_preMap V hV (Lv := D.lv hX)
    (hp := OrbGal.isUniversalCovering_proj D hX hpU) (hc := OrbGal.countable_proj D hX hcU)
    (OrbGal.indℓ D hX mC 1 hθC hdSC hdjC) (OrbGal.indℓ_isEquivariant D hX mC 1 hθC hdSC hdjC)
    q₀ e₀ rfl qc (AlgHom.ext fun b => by
      change t₀ (D.ev 1 (OrbGal.indF D mC 1 hθC b)) = _
      rw [OrbGal.ev₁_indF]
      rfl)
  -- the twisted automorphism `T_σ` of `H`
  let γσ : SemilinearAut R A X₁.Lv.L.B :=
    ⟨1, σB.toRingEquiv, fun r => by
      rw [one_smul]
      exact σB.commutes r⟩
  have hγ : γσ.a = D.α 1 := Subsingleton.elim _ _
  have hψ : 𝟙 X₁.Lv.c.scheme ≫ X₁.Lv.c.toSpec = X₁.Lv.c.toSpec := Category.id_comp _
  have hjγ : X₁.Lv.j ≫ 𝟙 _ =
      Spec.map (CommRingCat.ofHom (γσ.σ : X₁.Lv.L.B →+* X₁.Lv.L.B)) ≫ X₁.Lv.j := hjσ γσ
  let Tσ : H ⟶ H := OrbGal.twHom D hX hpU hcU 1 γσ hγ hψ hjγ continuous_id (fun _ => rfl)
  have hTh : Tσ.h q₀.1.2 = q₀.1.2 := by
    have h := OrbGal.twHom_h_one D hX hpU hcU 1 γσ hγ hψ hjγ continuous_id (fun _ => rfl) e₀
    refine h.trans ?_
    have hsubH : ∀ g g' : (D.lv hX).L.H, g = g' := fun g g' => by
      obtain ⟨t, rfl⟩ := (D.equivT hX).surjective g
      obtain ⟨t', rfl⟩ := (D.equivT hX).surjective g'
      rw [Subsingleton.elim t t']
    exact congrArg (fun g => OrbGal.Θo D hX hpU hcU ⟨g, e₀⟩) (hsubH _ _)
  -- `T_σ` does not move the image in `X₀`
  have he' : (tempFibre O R A V hV).map e y =
      (tempFibre O R A V hV).map e ((tempFibre O R A V hV).map Tσ y) := by
    change Quotient.mk _ (preMap V hV e q₀) =
      Quotient.mk _ (preMap V hV e (preMap V hV Tσ q₀))
    congr 1
    apply Subtype.ext
    refine Prod.ext (Subsingleton.elim _ _) ?_
    change e.h q₀.1.2 = e.h (Tσ.h q₀.1.2)
    rw [hTh]
  -- `T_σ` moves the image in `coverObj R'`
  let cE : Y ⟶ Y := (etaleToTemp O R A).map (coverEndEt (R := R) (A := A) σ.toAlgHom)
  have h1 : (tempFibre O R A V hV).map c y = coverFibrePt V hV := by
    change Quotient.mk _ (preMap V hV c q₀) = _
    rw [hc]
    exact Quotient.out_eq _
  have h2 : (tempFibre O R A V hV).map c ((tempFibre O R A V hV).map Tσ y) =
      (tempFibre O R A V hV).map cE (coverFibrePt V hV) := by
    rw [← h1]
    change Quotient.mk _ (preMap V hV c (preMap V hV Tσ q₀)) =
      Quotient.mk _ (preMap V hV cE (preMap V hV c q₀))
    congr 1
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · have hcf : c.φ.f = OrbGal.indF D mC 1 hθC := congrArg (fun ℓ => ℓ.φ.f) hcℓ
      refine AlgHom.ext fun x => ?_
      change t₀ (D.ev 1 (Tσ.φ.f (c.φ.f x))) = t₀ (D.ev 1 (c.φ.f (cE.φ.f x)))
      rw [hcf]
      change t₀ (D.ev 1 (OrbGal.twF D 1 γσ hγ (OrbGal.indF D mC 1 hθC x))) =
        t₀ (D.ev 1 (OrbGal.indF D mC 1 hθC (cE.φ.f x)))
      rw [OrbGal.ev_twF, one_mul, OrbGal.ev₁_indF, OrbGal.ev₁_indF]
      rfl
    · change c.h (Tσ.h q₀.1.2) = c.h q₀.1.2
      rw [hTh]
  have h3 : (tempFibre O R A V hV).map cE (coverFibrePt V hV) ≠ coverFibrePt V hV := by
    intro h
    obtain ⟨b₀, hb₀⟩ := hne
    have hE := etaleToTempFibreEquiv_map (O := O) V hV
      (coverEndEt (R := R) (A := A) σ.toAlgHom) (coverFibrePt V hV)
    have hP : (etaleToTempFibreEquiv O R A V hV (coverEt R A R') (coverFibrePt V hV) :
        (coverEt R A R').B →ₐ[R] Ω) = coverPt R A R' Ω := Equiv.apply_symm_apply _ _
    have hx : (etaleToTempFibreEquiv O R A V hV (coverEt R A R')
        ((tempFibre O R A V hV).map cE (coverFibrePt V hV)) : (coverEt R A R').B →ₐ[R] Ω) =
        (etaleToTempFibreEquiv O R A V hV (coverEt R A R') (coverFibrePt V hV) :
          (coverEt R A R').B →ₐ[R] Ω) := by rw [h]
    rw [tempFibre_map_apply, hE, hP] at hx
    have hx' := congrArg (fun (f : (coverEt R A R').B →ₐ[R] Ω) => f ((coverE R A R').symm b₀)) hx
    apply hb₀
    simpa [coverPt, coverEndEt] using hx'
  have hc' : (tempFibre O R A V hV).map c y ≠
      (tempFibre O R A V hV).map c ((tempFibre O R A V hV).map Tσ y) := by
    rw [h1, h2]
    exact fun h => h3 h.symm
  -- an object of `galO` dominating `(H, y)` and `(Z, z₀)`
  obtain ⟨hgalO, hdomO, hrigO⟩ := galoisLimitData_galO (R := R) (A := A) V hV hp hR
  obtain ⟨G, hG, g, f, hf⟩ := hdomO 2 ![⟨H, y⟩, ⟨Z, z₀⟩]
  let w : G ⟶ H := f 0
  let u : G ⟶ Z := f 1
  have hw : (tempFibre O R A V hV).map w g = y := hf 0
  have hu : (tempFibre O R A V hV).map u g = z₀ := hf 1
  have hey : (tempFibre O R A V hV).map e y = TateObject.basePoint (A := A) T V hV := by
    change Quotient.mk _ (preMap V hV e q₀) = _
    rw [he]
    exact Quotient.out_eq _
  have hae : (tempFibre O R A V hV).map (u ≫ a) = (tempFibre O R A V hV).map (w ≫ e) :=
    hrigO G hG _ _ g (by rw [Functor.map_comp_apply, Functor.map_comp_apply, hu, hw, ha, hey])
  have hbc : (tempFibre O R A V hV).map (u ≫ b) = (tempFibre O R A V hV).map (w ≫ c) :=
    hrigO G hG _ _ g (by rw [Functor.map_comp_apply, Functor.map_comp_apply, hu, hw, hb, h1])
  exact not_surjective_of_shadow _ w u a e b c hae hbc hinj he' hc' (hs V hV G H hG hH w)

include V hV in
/-- **`GalFibreSurj` is false given a `4`-gon input** (WP-GFS2): the instance of
`not_galFibreSurj_of_cover` with the object `Z` of tfg's `FourGon.exists_object`. The inputs are
the Tate data `T` with `TateLevelGal T` (a hypothesis), and a finite étale domain `R'` over `R`
carrying `FourGon.Input` (the `4`-gon model of `E_{q²}` over the Tate model of `E_q`, Vélu's
formulas) with an `R`-involution `σ` swapping `(x₁, y₁) ↔ (x₂, y₂)` such that every geometric
point of `R'` is `t` or `t ∘ σ`, and `x₁ ≠ x₂` at the base point. -/
theorem not_galFibreSurj_of_fourGon
    (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)
    (T : TateObject.Data O R) (hT : TateLevelGal T)
    (R' : Type u) [CommRing R'] [Algebra K R'] [Algebra R R'] [IsScalarTower K R R']
    [Algebra.Etale R R'] [Module.Finite R R'] [IsDomain R'] [Algebra R' Ω]
    [IsScalarTower K R' Ω] [IsScalarTower R R' Ω]
    (I : FourGon.Input O R' T) (hinjR : Function.Injective (algebraMap R R'))
    (σ : R' ≃ₐ[R] R') (hσx₁ : σ I.x₁ = I.x₂) (hσy₁ : σ I.y₁ = I.y₂) (hσx₂ : σ I.x₂ = I.x₁)
    (hσy₂ : σ I.y₂ = I.y₁) (hσ : ∀ t t' : R' →ₐ[R] Ω, t' = t ∨ t' = t.comp σ.toAlgHom)
    (hsep : algebraMap R' Ω I.x₁ ≠ algebraMap R' Ω I.x₂) :
    ¬ GalFibreSurj O R A Ω := by
  obtain ⟨Z, a, b, z₀, ha, hb, hinj⟩ := FourGon.exists_object (A := A) I V hV (fun τ τ' => by
    rcases hσ τ τ' with h | h
    · exact Or.inl h
    · refine Or.inr ⟨?_, ?_, ?_, ?_⟩ <;> rw [h] <;>
        simp [hσx₁, hσy₁, hσx₂, hσy₂])
  exact not_galFibreSurj_of_cover V hV hp hR T hT R' hinjR σ hσ
    ⟨I.x₁, by rw [hσx₁]; exact hsep.symm⟩ Z a b z₀ ha hb hinj

end Main

end Tfg

end PrimeStrip

end Multiradial

end Iut
