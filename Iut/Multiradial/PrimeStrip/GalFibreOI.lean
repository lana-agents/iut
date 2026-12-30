/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.GalFibreTop
import Iut.Multiradial.PrimeStrip.GalOI
import TemperedFundamentalGroups.Andre.DualGraphMap
import TemperedFundamentalGroups.Andre.GTransitiveAux

/-!
# Surjectivity on fibres from transitivity on the fibres of the model map (WP-GFSOI)

For a morphism `f : G ⟶ H` of tfg's tempered category `TempObj O R A`, write
`g = f.ψ_s : Z_G → Z_H` for the induced map of special fibres of the models. A **model
automorphism of `G` over `f`** (`IsModelAutOver`) is a pair `(γ, e)` of an `R`-algebra
automorphism `γ` of the level algebra `B_G` with `γ ∘ f.φ = f.φ` and an automorphism `e` of the
model `𝒯_G` over `O` with `j_G ≫ e = Spec γ ≫ j_G` and `e ≫ f.ψ = f.ψ`.

* `ModelFibreTrans f` (a **statement**, not proved here): model automorphisms of `G` over `f` act
  transitively on the connected components of every fibre of `g`.
* **`exists_preMap_eq_of_trans`** (proved): given `ModelFibreTrans f`, `Z_G` locally connected,
  a pair `q' = (t', p')` of the pre-fibre of `H` (at the base point `V`), a geometric point `t₀`
  of `B_G` over `t'`, a point `p₀` of the covering space of `G` with `p'` in the
  connected component of `f.h p₀`, and the condition that the special fibre map hits the image of
  that component in `Z_H`, then `q'` is the image of a pair of the pre-fibre of `G`.

Proof: `GalFibreTop.exists_eq_of_trans` with `X = Z_G`, `Y = Z_H`, `E = P_H`, `P = P_G`, `h = f.h`
and `S` the group of homeomorphisms `σ` of `Z_G` over `Z_H` preserving the set
`SP = {sp t | t ∘ f.φ = t'}` of specializations of the lifts of `t'` (`S` contains the special
fibre maps of the model automorphisms over `f`, by `sp_modelAut`); then `σ (p_G p) = sp t₀`
gives `p_G p = sp t₁` for a lift `t₁` of `t'`.

**Uses**: of `G` and `H` only their models, levels, covering spaces and `f`; no class of Galois
objects, no hypothesis on `R`, `A`, `K`. `ModelFibreTrans` is a hypothesis.
-/

universe u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TemperedFundamentalGroups Topology Set

set_option linter.unusedSectionVars false

namespace Iut

namespace Multiradial

namespace PrimeStrip

noncomputable section

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]

section ModelAut

variable {G H : TempObj O R A}

/-- The map of special fibres of the models induced by a morphism of `TempObj`. -/
abbrev psiS (f : G ⟶ H) : G.Lv.Z → H.Lv.Z := specialFibreMap f.ψ f.ψ_toSpec

/-- **A model automorphism of `G` over `f`**: an `R`-algebra automorphism `γ` of `B_G` fixing the
image of `B_H` (`γ ∘ f.φ = f.φ`) and an automorphism `e` of the model of `G` over `O` compatible
with `γ` along `j_G` and with `f.ψ`. -/
def IsModelAutOver (f : G ⟶ H) (γ : G.Lv.L.B ≃ₐ[R] G.Lv.L.B)
    (e : G.Lv.c.scheme ≅ G.Lv.c.scheme) : Prop :=
  (γ : G.Lv.L.B →ₐ[R] G.Lv.L.B).comp f.φ.f = f.φ.f ∧ e.hom ≫ G.Lv.c.toSpec = G.Lv.c.toSpec ∧
    G.Lv.j ≫ e.hom = Spec.map (CommRingCat.ofHom (γ : G.Lv.L.B →+* G.Lv.L.B)) ≫ G.Lv.j ∧
    e.hom ≫ f.ψ = f.ψ

/-- **Transitivity on the fibres of the model map** (a statement about models only): for every
point `y` of the special fibre of the model of `H`, model automorphisms of `G` over `f` act
transitively on the connected components of the fibre of `f.ψ_s : Z_G → Z_H` over `y`. -/
def ModelFibreTrans (f : G ⟶ H) : Prop :=
  ∀ x x' : G.Lv.Z, psiS f x = psiS f x' →
    ∃ (γ : G.Lv.L.B ≃ₐ[R] G.Lv.L.B) (e : G.Lv.c.scheme ≅ G.Lv.c.scheme)
      (he : IsModelAutOver f γ e),
      specialFibreHomeomorph e he.2.1 x ∈ connectedComponentIn (psiS f ⁻¹' {psiS f x'}) x'

variable {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

/-- Specialization is equivariant for model automorphisms (as `TempObj.ψ_sp` for morphisms). -/
lemma sp_modelAut (X : TempObj O R A) (γ : X.Lv.L.B ≃ₐ[R] X.Lv.L.B) (e : X.Lv.c.scheme ⟶ X.Lv.c.scheme)
    (he : e ≫ X.Lv.c.toSpec = X.Lv.c.toSpec)
    (hj : X.Lv.j ≫ e = Spec.map (CommRingCat.ofHom (γ : X.Lv.L.B →+* X.Lv.L.B)) ≫ X.Lv.j)
    (t : X.Lv.L.B →ₐ[R] Ω) :
    e (X.Lv.sp V hV t : X.Lv.c.scheme) =
      (X.Lv.sp V hV (t.comp (γ : X.Lv.L.B →ₐ[R] X.Lv.L.B)) : X.Lv.c.scheme) := by
  unfold Level.sp
  rw [← coe_sp_comp (hV := hV) e he]
  congr 2
  rw [Level.point, Level.point, Category.assoc, hj, ← Category.assoc, ← Spec.map_comp]
  rfl

/-- The inverse of a model automorphism is compatible with `γ⁻¹`. -/
lemma j_inv_of_modelAut (X : TempObj O R A) (γ : X.Lv.L.B ≃ₐ[R] X.Lv.L.B)
    (e : X.Lv.c.scheme ≅ X.Lv.c.scheme)
    (hj : X.Lv.j ≫ e.hom = Spec.map (CommRingCat.ofHom (γ : X.Lv.L.B →+* X.Lv.L.B)) ≫ X.Lv.j) :
    X.Lv.j ≫ e.inv =
      Spec.map (CommRingCat.ofHom (γ.symm : X.Lv.L.B →+* X.Lv.L.B)) ≫ X.Lv.j := by
  rw [← cancel_mono e.hom, Category.assoc, e.inv_hom_id, Category.comp_id, Category.assoc, hj,
    ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have : (γ.symm : X.Lv.L.B →+* X.Lv.L.B).comp (γ : X.Lv.L.B →+* X.Lv.L.B) = RingHom.id _ :=
    RingHom.ext fun y => by simp
  rw [this, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- The set of specializations of the geometric points of `B_G` over `t'`. -/
def liftSp (f : G ⟶ H) (t' : H.Lv.L.B →ₐ[R] Ω) : Set G.Lv.Z :=
  {z | ∃ t : G.Lv.L.B →ₐ[R] Ω, t.comp f.φ.f = t' ∧ z = G.Lv.sp V hV t}

/-- The group of homeomorphisms of `Z_G` over `Z_H` preserving `liftSp f t'`. -/
def liftSpGroup (f : G ⟶ H) (t' : H.Lv.L.B →ₐ[R] Ω) : Subgroup (G.Lv.Z ≃ₜ G.Lv.Z) where
  carrier := {σ | (∀ x, psiS f (σ x) = psiS f x) ∧ ∀ x, σ x ∈ liftSp V hV f t' ↔ x ∈ liftSp V hV f t'}
  one_mem' := ⟨fun _ => rfl, fun _ => Iff.rfl⟩
  mul_mem' := by
    rintro σ τ ⟨hσ₁, hσ₂⟩ ⟨hτ₁, hτ₂⟩
    exact ⟨fun x => (hσ₁ (τ x)).trans (hτ₁ x), fun x => (hσ₂ (τ x)).trans (hτ₂ x)⟩
  inv_mem' := by
    rintro σ ⟨hσ₁, hσ₂⟩
    refine ⟨fun x => ?_, fun x => ?_⟩
    · have := hσ₁ (σ⁻¹ x)
      change psiS f (σ (σ.symm x)) = _ at this
      rw [Homeomorph.apply_symm_apply] at this
      exact this.symm
    · have := hσ₂ (σ⁻¹ x)
      change σ (σ.symm x) ∈ _ ↔ _ at this
      rw [Homeomorph.apply_symm_apply] at this
      exact this.symm

/-- The special fibre map of a model automorphism over `f` lies in `liftSpGroup`. -/
lemma mem_liftSpGroup (f : G ⟶ H) (t' : H.Lv.L.B →ₐ[R] Ω) {γ : G.Lv.L.B ≃ₐ[R] G.Lv.L.B}
    {e : G.Lv.c.scheme ≅ G.Lv.c.scheme} (he : IsModelAutOver f γ e) :
    specialFibreHomeomorph e he.2.1 ∈ liftSpGroup V hV f t' := by
  obtain ⟨hγ, hto, hj, hψ⟩ := he
  refine ⟨fun x => Subtype.ext ?_, fun x => ⟨?_, ?_⟩⟩
  · change f.ψ (e.hom (x : G.Lv.c.scheme)) = f.ψ (x : G.Lv.c.scheme)
    rw [← Scheme.Hom.comp_apply, hψ]
  · rintro ⟨t, ht, hxt⟩
    refine ⟨t.comp (γ.symm : G.Lv.L.B →ₐ[R] G.Lv.L.B), ?_, Subtype.ext ?_⟩
    · have hγ' : (γ.symm : G.Lv.L.B →ₐ[R] G.Lv.L.B).comp f.φ.f = f.φ.f := by
        conv_lhs => rw [← hγ]
        exact AlgHom.ext fun y => by simp
      rw [AlgHom.comp_assoc, hγ', ht]
    · have hxt' : (x : G.Lv.c.scheme) = e.inv (G.Lv.sp V hV t : G.Lv.c.scheme) := by
        rw [← hxt, coe_specialFibreHomeomorph, ← Scheme.Hom.comp_apply, e.hom_inv_id]
        rfl
      rw [hxt', sp_modelAut V hV G γ.symm e.inv
        (by rw [Iso.inv_comp_eq]; exact hto.symm) (j_inv_of_modelAut G γ e hj) t]
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t.comp (γ : G.Lv.L.B →ₐ[R] G.Lv.L.B), ?_, Subtype.ext ?_⟩
    · rw [AlgHom.comp_assoc, hγ, ht]
    · rw [coe_specialFibreHomeomorph, sp_modelAut V hV G γ e.hom hto hj t]

/-- **Lifting pairs of the pre-fibre** (proved): given `ModelFibreTrans f` and the topological
conditions below, a pair `q' = (t', p')` of the pre-fibre of `H` is the image under `preMap f` of a
pair of the pre-fibre of `G`. Inputs: `ModelFibreTrans f`; `Z_G` locally connected; a lift `t₀`
of `t'`; a preconnected set `E₀` of the covering space of `H` containing `p'` and some `f.h p₀`,
whose image in `Z_H` lies in the range of the special fibre map of `f`. -/
theorem exists_preMap_eq_of_trans (f : G ⟶ H) [LocallyConnectedSpace G.Lv.Z]
    (htr : ModelFibreTrans f) (q' : TempObj.PreFibre Ω V hV H)
    (t₀ : G.Lv.L.B →ₐ[R] Ω) (ht₀ : t₀.comp f.φ.f = q'.1.1) {E₀ : Set H.P.carrier}
    (hE₀ : _root_.IsPreconnected E₀) (p₀ : G.P.carrier) (hp₀ : f.h p₀ ∈ E₀) (hq' : q'.1.2 ∈ E₀)
    (hrange : ∀ e ∈ E₀, e.1.1 ∈ range (psiS f)) :
    ∃ q : TempObj.PreFibre Ω V hV G, TempObj.preMap V hV f q = q' := by
  have hqh : ∀ p : G.P.carrier, (f.h p).1.1 = psiS f p.1.1 := fun p =>
    Subtype.ext (f.fst_h p)
  have hx : psiS f (G.Lv.sp V hV t₀) = q'.1.2.1.1 := by
    refine Subtype.ext ?_
    change f.ψ (G.Lv.sp V hV t₀ : G.Lv.c.scheme) = _
    rw [TempObj.ψ_sp, ht₀, q'.2]
  obtain ⟨σ, hσ, p, hσp, hp⟩ := GalFibreTop.exists_eq_of_trans
    (continuous_specialFibreMap f.ψ f.ψ_toSpec) (isClosedMap_specialFibreMap' f.ψ f.ψ_toSpec)
    H.P.isCoveringMap G.P.isCoveringMap f.continuous_h hqh (liftSpGroup V hV f q'.1.1)
    (fun σ hσ => hσ.1)
    (fun x x' hxx' => by
      obtain ⟨γ, e, he, hmem⟩ := htr x x' hxx'
      exact ⟨_, mem_liftSpGroup V hV f q'.1.1 he, hmem⟩)
    hE₀ p₀ hp₀ hrange hq' hx
  have hmem : p.1.1 ∈ liftSp V hV f q'.1.1 := by
    refine (hσ.2 p.1.1).1 ?_
    rw [hσp]
    exact ⟨t₀, ht₀, rfl⟩
  obtain ⟨t₁, ht₁, hpt₁⟩ := hmem
  refine ⟨⟨(t₁, p), congrArg Subtype.val hpt₁⟩, Subtype.ext ?_⟩
  change (t₁.comp f.φ.f, f.h p) = q'.1
  rw [ht₁, hp]

/-- **The lifting condition** for `f : G ⟶ H` at the base point `V` (a statement): every pair
`q'` of the pre-fibre of `H` has an `H⁰`-translate `k • q' = (t', p')` such that `t'` lifts to a
geometric point `t₀` of `B_G` and `p'` lies in a preconnected set `E₀` of the covering space of
`H` which contains some `f.h p₀` and lies over the range of the special fibre map of `f`.
These are the inputs of `exists_preMap_eq_of_trans` other than `ModelFibreTrans`. -/
def FibreLiftCond (f : G ⟶ H) : Prop :=
  ∀ q' : TempObj.PreFibre Ω V hV H, ∃ (k : H.Lv.L.H0) (t₀ : G.Lv.L.B →ₐ[R] Ω),
    t₀.comp f.φ.f = (k • q').1.1 ∧ ∃ (E₀ : Set H.P.carrier) (p₀ : G.P.carrier),
      _root_.IsPreconnected E₀ ∧ f.h p₀ ∈ E₀ ∧ (k • q').1.2 ∈ E₀ ∧ ∀ e ∈ E₀, e.1.1 ∈ range (psiS f)

/-- **Surjectivity on fibres from transitivity on the fibres of the model map** (proved):
`ModelFibreTrans f`, `FibreLiftCond f` at `V` and `Z_G` locally connected imply that `f` is
surjective on `tempFibre`-fibres at `V`. -/
theorem surjective_fibreMap_of_trans (f : G ⟶ H) [LocallyConnectedSpace G.Lv.Z]
    (htr : ModelFibreTrans f) (hlift : FibreLiftCond V hV f) :
    Function.Surjective ((tempFibre O R A V hV).map f) := by
  intro y
  induction y using Quotient.inductionOn with
  | h q' =>
    obtain ⟨k, t₀, ht₀, E₀, p₀, hE₀, hp₀, hq', hrange⟩ := hlift q'
    obtain ⟨q, hq⟩ := exists_preMap_eq_of_trans V hV f htr (k • q') t₀ ht₀ hE₀ p₀ hp₀ hq' hrange
    refine ⟨Quotient.mk _ q, ?_⟩
    change Quotient.mk _ (TempObj.preMap V hV f q) = Quotient.mk _ q'
    rw [hq]
    exact Quotient.sound ⟨k, rfl⟩

end ModelAut

/-! ### The reduction of `GalFibreSurjOI` -/

section Reduction

/-- The special fibre of the model of any object of `TempObj` over a discrete valuation ring is
locally connected (it is noetherian, tfg's `noetherianSpace_Z`). -/
lemma locallyConnectedSpace_Z [IsDiscreteValuationRing O] (X : TempObj O R A) :
    LocallyConnectedSpace X.Lv.Z := by
  haveI := SemistableReduction.ModelCode.noetherianSpace_Z X.Lv.c
  exact GalFibreTop.locallyConnectedSpace_of_noetherianSpace _

variable [SMulCommClass A K R]

variable (O R A) in
/-- **`ModelFibreTransOI`** (named statement): `ModelFibreTrans f` for every morphism `f` between
objects of tfg's class `galOI`. -/
def ModelFibreTransOI (Ω : Type u) [Field Ω] [Algebra R Ω] : Prop :=
  ∀ (G H : TempObj O R A), galOI O R A Ω G → galOI O R A Ω H → ∀ f : G ⟶ H, ModelFibreTrans f

variable (O R A) in
/-- **`FibreLiftCondOI`** (statement): `FibreLiftCond V hV f` at every base point `V` for every
morphism `f` between objects of `galOI`. -/
def FibreLiftCondOI (Ω : Type u) [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω] :
    Prop :=
  ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O) (G H : TempObj O R A),
    galOI O R A Ω G → galOI O R A Ω H → ∀ f : G ⟶ H, FibreLiftCond V hV f

/-- **`GalFibreSurjOI` from `ModelFibreTransOI` and `FibreLiftCondOI`** (proved, by
`surjective_fibreMap_of_trans`; `Z_G` is locally connected by `locallyConnectedSpace_Z`). -/
theorem galFibreSurjOI_of_modelFibreTrans [IsDiscreteValuationRing O]
    {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
    (htr : ModelFibreTransOI O R A Ω) (hlift : FibreLiftCondOI O R A Ω) :
    GalFibreSurjOI O R A Ω := fun V hV G H hG hH f => by
  haveI := locallyConnectedSpace_Z G
  exact surjective_fibreMap_of_trans V hV f (htr G H hG hH f) (hlift V hV G H hG hH f)

end Reduction

end

end PrimeStrip

end Multiradial

end Iut
