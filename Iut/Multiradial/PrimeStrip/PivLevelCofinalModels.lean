/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.PivLevelCofinal
import Iut.Util.SkipPremiseIndex

/-!
# `PivLevelCofinal` from finiteness of covers and regular models (WP-PLC)

`PivLevelCofinal D v` (`PrimeStrip/PivLevelCofinal.lean`, WP-CTBL) is `LevelCofinal` for the
Galois presentation of `X̲_v`. This file **proves** it from four named statements about connected
finite étale covers of `X̲_v` and their regular projective models (`pivLevelCofinal_of_classical`).
Two of them (`PivEtaleCountable`, `PivModelsCountable`) are **not published in this form**; all
four are consequences of published theorems (sources below), but each assembles several of them,
and none of these combination steps is formalised here. `Phase1StripHyp` (`Input.lean`) contains
`PivRegularModel`, `PivResolveIndet`, `PivModelsCountable` instead of `PivLevelCofinal`; the fourth
statement `PivEtaleCountable` is **proved** (WP-ETC, `PrimeStrip/PivEtaleCountable.lean`,
`pivEtaleCountable_of_published`) from `PivAbsGaloisTFG` and `SmoothCurvePi1TFG`, which replace it
in `Phase1StripHyp` since WP-PMC (accessor `Phase1StripHyp.pivEtaleCountable`).

## The proved reduction

**Step 1 (generic, proved; `levelCofinal_of_dominated`).** Let `A` be trivial. Let `T` be a
countable nonempty set of levels with models with trivial `H`, noetherian `T₀` quasi-sober
connected special fibre of dimension `≤ 1` and a geometric point (`GoodLevel`). Assume
(`SchemeDominated T`) that for every *model* `(𝒯₁, j₁ : Spec B₁ → 𝒯₁)` over `O` of a connected
finite étale `R`-algebra `B₁` and every geometric point `s₁` of `B₁` there are `Lv ∈ T`, an
`R`-algebra map `f : B₁ → B_Lv`, a morphism `ψ : 𝒯_Lv → 𝒯₁` over `O` with
`j_Lv ≫ ψ = Spec f ≫ j₁` and a geometric point `t` of `B_Lv` with `t ∘ f = s₁`. Then
`LevelCofinal O R A Ω` holds. The proof unfolds tfg's `galClassOI` (`galClassO` before WP-GALOI;
`LevelCofinal` quantifies over `galOI` since WP-GALOI): an orbifold Galois object `X`
is isomorphic to `OrbGal.obj D hX hp hc`, whose level is the induced level `D.lv hX` with algebra
`Π_{x : S} B₁^{(α x)}` and model `∐_{x : S} 𝒯₁` (tfg's `IndData.lv`). A ring map from a finite
product of rings to a field factors through one factor (`exists_comp_evalRingHom`), so a geometric
point of `X.Lv` is a point `s₁` of `B₁` on some factor `x`; the morphism `Lv ⟶ D.lv hX` is
`(f ∘ ev_x, ψ ≫ inc_x)` (`levelHomInd`), composed with the inverse of `X ≅ OrbGal.obj ..`.
Of the conditions in `galClassOI` only these are used: `B₁` has no nontrivial idempotents, `j₁`
lies over `O` (a field of the level), and `X ≅ OrbGal.obj D hX hp hc`. The Galois conditions,
semistability, scheme-theoretic dominance and the open-immersion property of `j₁` and the
extension of automorphisms to the model are not used (so the same proof works for `galClassO`).

**Step 2 (proved; `exists_dominated_of_classical`).** The set `T = classicalLevels` consists of
the levels `mkLevel C c j`: an étale code `C` from the countable set of `EtaleCountable`, the
trivial group `H = ⊥`, and a *good model* `(c, j)` of `C.B` from the countable set of
`GoodModelsCountable`, such that `C.B` has a geometric point. A **good model** (`IsGoodModel`) of
`B` is a model `(c, j)` over `O` with `c` regular (every stalk is a regular local ring in Mathlib's
sense), `j` an open immersion that is scheme-theoretically dominant, and connected special fibre of
dimension `≤ 1`. Given `(𝒯₁, j₁)` and `s₁`, choose `C` with `σ : B₁ ≃ C.B`, a good model of
`C.B` (`RegularModelExists`), a good model dominating `(𝒯₁, Spec σ ≫ j₁)` (`ResolveIndeterminacy`)
and its representative in the countable set (`GoodModelsCountable`). Nonemptiness uses `B₁ = R`
with the trivial model `Spec O`. Unlike the sketch of WP-CTBL, no Galois closure is needed: the
levels of `LevelCofinal` need not be Galois, so all connected covers are used. The maps `j` of
the levels built here are open immersions, so the construction is compatible with the restriction
of `galO` to open-immersion models (`galOI`, WP-GALOI).

## The named statements (generic Props; only claimed for `R` = the ring of `X̲_v`)

Numbering of [Liu] (*Algebraic Geometry and Arithmetic Curves*, OUP 2002) and [Lang]
(*Algebraic Number Theory*) is quoted from memory and **to be checked**; neither book is in
`references/`.

* `EtaleCountable R` (**not published in this form**): a countable set of étale codes represents
  every connected finite étale `R`-algebra up to `R`-isomorphism. Sources: Galois theory of finite
  étale covers ([SGA1] Exp. V, §4–5: connected covers ↔ open subgroups of `π₁` up to
  conjugation), the exact sequence `1 → π₁(X̲_{\bar K}) → π₁(X̲) → G_K → 1` ([SGA1] Exp. IX,
  Thm. 6.1), topological finite generation of `π₁(X̲_{\bar K})` in characteristic `0` ([SGA1]
  Exp. XIII, Cor. 2.12), finitely many extensions of a `p`-adic field of each degree (Krasner;
  [Lang] Ch. II, §5, Prop. 14). Elementary combination: then `π₁(X̲)` has only
  finitely many open subgroups of each index. For the ring of `X̲_v` this is **proved** in
  `PrimeStrip/PivEtaleCountable.lean` (WP-ETC) from `PivAbsGaloisTFG` and `SmoothCurvePi1TFG`.
* `RegularModelExists O R`: a nontrivial connected finite étale `R`-algebra `B` has a good model.
  Sources: Lipman's desingularization of excellent two-dimensional schemes (J. Lipman,
  *Desingularization of two-dimensional schemes*, Ann. Math. 107 (1978); [Liu] Thm. 8.3.44,
  Prop. 10.1.8) applied to a projective model of the smooth compactification `C_B` of `Spec B`;
  projectivity of regular fibred surfaces (Lichtenbaum; [Liu] Thm. 8.3.16); connectedness of the
  special fibre (Zariski's connectedness theorem with Stein factorization, [EGA III₁] Cor. 4.3.2,
  4.3.12); the special fibre of a fibred surface has dimension `1`.
* `ResolveIndeterminacy O R`: if `B` has a good model, every model `(c₁, j₁)` of `B` over `O`
  (`c₁` any closed subscheme of a `ℙ^m_O`) is dominated by a good model `(c, j)`
  (`ψ : c → c₁` over `O`, `j ≫ ψ = j₁`). Sources: extension of `j₁` on the generic fibre to `C_B`
  ([Liu] Cor. 4.1.17), elimination of indeterminacy of a rational map from a regular fibred
  surface to a projective `O`-scheme by blowing up closed points ([Liu] Thm. 9.2.7), regularity
  of such blow-ups ([Liu] Thm. 8.1.19).
* `GoodModelsCountable O R` (**not published in this form**; expected true; **not reduced**,
  WP-ETC and WP-PMC): the good models of `B` are countably many up to isomorphism over `O`
  compatible with `j`. Published route (WP-PMC analysis; [Liu] statements quoted from memory,
  **(verify)**): fix a good model `X₀` of `B`. (1) For a good model `(c, j)` the rational map
  `X₀ ⇢ c` extending the identity of `Spec B` becomes a morphism after a finite sequence
  `X_n → ⋯ → X₀` of blow-ups at closed points ([Liu] Thm. 9.2.7, elimination of indeterminacy:
  for a regular fibred surface `X → S` and a rational map `X ⇢ Y` to a projective `S`-scheme).
  (2) The birational morphism `X_n → c` of regular fibred surfaces is a composition of blow-ups
  at closed points ([Liu] Thm. 9.2.2, factorization theorem), so `c` is obtained from `X_n` by
  contracting a set of irreducible components of the special fibre of `X_n` (finitely many), and
  is determined up to isomorphism by `X_n` and that set (uniqueness of contractions of normal
  fibred surfaces; source not checked, [Liu] §8.3 **(verify)**; existence of contractions,
  Castelnuovo's criterion [Liu] Thm. 9.3.8, is not needed). (3) The special fibre of each `X_i`
  is of finite type over the **finite** residue field, hence has countably many closed points, and
  a blow-up at a closed point is determined up to isomorphism by the point (universal property).
  So the pairs `(c, j)` are indexed, up to isomorphism, by finite sequences of closed points and
  finite sets of components: countably many. The countability comes only from (3): `O_{K_v}` is
  uncountable, so counting finitely many defining equations of `c ⊆ ℙ^m_O` does not work.
  **What a formal reduction needs** (none of it is in Mathlib or tfg): the blow-up of a scheme at a
  closed point (Mathlib has `ReesAlgebra` and `Proj` of a graded ring, but neither blow-ups of
  non-affine schemes nor their universal property), the fact that a blow-up of a `ModelCode` scheme
  is again (isomorphic to) a `ModelCode` scheme, regular fibred surfaces, exceptional curves and
  contractions; then (1), (2) and the uniqueness of contractions as named inputs, stated for those
  objects (Mathlib has `Scheme.RationalMap`); (3) is elementary and provable. [Liu] is not in
  `references/`, so the statements cannot be quoted verbatim here.

All four are expected true for `R` the ring of `X̲_v`, a hyperbolic curve over the `p`-adic field
`K_v` (for the countability statements the finiteness of the residue field and of the extensions
of `K_v` of each degree are essential). None is shown false or ill-posed as formalised.
`PivEtaleCountable D v` etc. depend on `D` only through the ring `(DGv D v).R` of the Galois
presentation of `X̲_v = (E_v, ℓ, M, false)` over `K_v` and the valuation ring `O_{K_v}`.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory AlgebraicGeometry NumberField TemperedFundamentalGroups
  TemperedFundamentalGroups.GaloisLimit TempObj GaloisObject Iut.Anabelian IsLocalRing
  Pi1.Orbifold

universe u

/-! ### Points of finite products of rings -/

/-- **A ring map from a finite product of rings to a domain factors through one projection.** -/
theorem exists_comp_evalRingHom {S : Type*} [Finite S] {B : S → Type*}
    [∀ x, CommRing (B x)] {Ω : Type*} [CommRing Ω] [IsDomain Ω] (g : (Π x, B x) →+* Ω) :
    ∃ x, ∃ g₁ : B x →+* Ω, g = g₁.comp (Pi.evalRingHom B x) := by
  classical
  haveI := Fintype.ofFinite S
  have hsum : ∑ x, (Pi.single x 1 : Π x, B x) = 1 := Finset.univ_sum_single 1
  obtain ⟨x, hx⟩ : ∃ x, g (Pi.single x 1) ≠ 0 := by
    by_contra h
    push Not at h
    have h1 := congrArg g hsum
    rw [map_sum, map_one, Finset.sum_eq_zero fun x _ => h x] at h1
    exact zero_ne_one h1
  have hidem : g (Pi.single x 1) = 1 := by
    have h2 : (Pi.single x 1 : Π x, B x) * Pi.single x 1 = Pi.single x 1 := by
      rw [← Pi.single_mul, mul_one]
    have h3 := congrArg g h2
    rw [map_mul] at h3
    exact mul_left_cancel₀ hx (h3.trans (mul_one _).symm)
  let g₁ : B x →+* Ω :=
    { toFun := fun b => g (Pi.single x b)
      map_one' := hidem
      map_mul' := fun a b => by rw [← map_mul, ← Pi.single_mul]
      map_zero' := by rw [Pi.single_zero, map_zero]
      map_add' := fun a b => by rw [Pi.single_add, map_add] }
  refine ⟨x, g₁, RingHom.ext fun φ => ?_⟩
  change g φ = g (Pi.single x (φ x))
  calc g φ = g φ * g (Pi.single x 1) := by rw [hidem, mul_one]
    _ = g (φ * Pi.single x 1) := by rw [map_mul]
    _ = g (Pi.single x (φ x)) := by
        congr 1
        funext y
        by_cases h : y = x
        · subst h
          simp
        · simp [h]

/-! ### Levels with trivial `H` from models -/

section MkLevel

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [Subsingleton A]

variable (A) in
/-- **The level `(C.B, ⊥)`** of `[Spec R / A]` for trivial `A` (by construction; `H = ⊥` surjects
onto the trivial group). -/
def trivLevel (C : EtaleCode R) : FiniteLevel R A where
  toEtaleCode := C
  H := ⊥
  surjective _ := ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩

instance (C : EtaleCode R) : Subsingleton (trivLevel A C).H :=
  inferInstanceAs (Subsingleton (⊥ : Subgroup (SemilinearAut R A (LevelRing R C.n C.I))))

variable (O R) in
/-- The structure map `O → B` of an `R`-algebra `B` (as tfg's `levelStructureMap`). -/
abbrev strMap (B : Type u) [CommRing B] [Algebra R B] : O →+* B :=
  (algebraMap R B).comp ((algebraMap K R).comp O.subtype)

variable (A) in
/-- **The level with a model `(C.B, ⊥, c, j)`** (by construction; the action of `H = ⊥` on the
model is trivial). -/
def mkLevel (C : EtaleCode R) (c : ModelCode O) (j : Spec (CommRingCat.of C.B) ⟶ c.scheme)
    (hj : j ≫ c.toSpec = Spec.map (CommRingCat.ofHom (strMap O R C.B))) : Level O R A where
  L := trivLevel A C
  c := c
  j := j
  j_toSpec := hj
  ρ := 1
  ρ_toSpec _ := by
    rw [MonoidHom.one_apply]
    exact Category.id_comp _
  ρ_j g := by
    obtain rfl := Subsingleton.elim g 1
    rw [MonoidHom.one_apply]
    change Spec.map (CommRingCat.ofHom (RingHom.id _)) ≫ j = j ≫ 𝟙 _
    rw [Category.comp_id]
    exact (congrArg (· ≫ j) (Spec.map_id _)).trans (Category.id_comp j)

end MkLevel

/-! ### Step 1: cofinality from domination of models of connected covers -/

section Defs

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  {Ω : Type u} [Field Ω] [Algebra R Ω]

variable (Ω) in
/-- **A good level**: trivial `H`, noetherian `T₀` quasi-sober connected special fibre of dimension
`≤ 1`, and a geometric point (the conditions of `LevelCofinal`). -/
def GoodLevel (Lv : Level O R A) : Prop :=
  Subsingleton Lv.L.H ∧ TopologicalSpace.NoetherianSpace Lv.Z ∧
    T0Space Lv.Z ∧ QuasiSober Lv.Z ∧ ConnectedSpace Lv.Z ∧
    topologicalKrullDim Lv.Z ≤ 1 ∧ Nonempty (Lv.L.B →ₐ[R] Ω)

variable (Ω) in
/-- **Domination of models of connected finite étale covers by a set `T` of levels**: every model
`(𝒯₁, j₁)` over `O` of a connected finite étale `R`-algebra `B₁`, at every geometric point `s₁`,
is dominated by some `Lv ∈ T` compatibly with geometric points. -/
def SchemeDominated (T : Set (Level O R A)) : Prop :=
  ∀ (B₁ : Type u) [CommRing B₁] [Algebra R B₁] [Algebra.Etale R B₁] [Module.Finite R B₁],
    (∀ e : B₁, IsIdempotentElem e → e = 0 ∨ e = 1) →
    ∀ (c₁ : ModelCode O) (j₁ : Spec (CommRingCat.of B₁) ⟶ c₁.scheme),
      j₁ ≫ c₁.toSpec = Spec.map (CommRingCat.ofHom (strMap O R B₁)) →
    ∀ s₁ : B₁ →ₐ[R] Ω, ∃ Lv ∈ T, ∃ (f : B₁ →ₐ[R] Lv.L.B) (ψ : Lv.c.scheme ⟶ c₁.scheme),
      ψ ≫ c₁.toSpec = Lv.c.toSpec ∧
      Lv.j ≫ ψ = Spec.map (CommRingCat.ofHom (f : B₁ →+* Lv.L.B)) ≫ j₁ ∧
      ∃ t : Lv.L.B →ₐ[R] Ω, t.comp f = s₁

end Defs

section Step1

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R] [Subsingleton A]
  {Ω : Type u} [Field Ω] [Algebra R Ω]

section Ind

variable {A₁ : Type u} [Group A₁] [MulSemiringAction A₁ R] {μ : OrbMap R A R A₁}
  {X' : TempObj O R A₁} (D : IndData μ X')

/-- **The evaluation of the induced algebra at `x` is `R`-linear** when `A` is trivial (by
construction; `α x = 1`). -/
def evAlg (x : D.S) : D.level.B →ₐ[R] X'.Lv.L.B where
  toRingHom := D.ev x
  commutes' r := by
    change ((D.E (algebraMap R D.level.B r) : D.Alg) x : X'.Lv.L.B) = _
    rw [AlgEquiv.commutes, indAlg_algebraMap_apply, Subsingleton.elim (D.α x) 1, inv_one,
      one_smul]

/-- **Every geometric point of the induced level is a point of `B'` on one factor.** -/
theorem exists_evAlg_comp (s : D.level.B →ₐ[R] Ω) :
    ∃ (x : D.S) (s₁ : X'.Lv.L.B →ₐ[R] Ω), s₁.comp (evAlg D x) = s := by
  obtain ⟨x, g₁, hg⟩ := exists_comp_evalRingHom
    ((s : D.level.B →+* Ω).comp (D.E.symm : D.Alg →+* D.level.B))
  have key : ∀ y : D.level.B, s y = g₁ (D.ev x y) := fun y => by
    have := DFunLike.congr_fun hg (D.E y)
    rw [IndData.ev_apply]
    simpa using this
  refine ⟨x, { toRingHom := g₁, commutes' := fun r => ?_ }, ?_⟩
  · change g₁ (algebraMap R X'.Lv.L.B r) = algebraMap R Ω r
    rw [← (evAlg D x).commutes r]
    change g₁ (D.ev x _) = _
    rw [← key, AlgHom.commutes]
  · ext y
    exact (key y).symm

/-- **A morphism of levels with models into the induced level** from a level with trivial `H`
dominating the copy `x` of the model (by construction: `(f ∘ ev_x, ψ ≫ inc_x)`). -/
def levelHomInd (hX : IndFaithful X') (Lv : Level O R A) [Subsingleton Lv.L.H] (x : D.S)
    (f : X'.Lv.L.B →ₐ[R] Lv.L.B) (ψ : Lv.c.scheme ⟶ X'.Lv.c.scheme)
    (hψ : ψ ≫ X'.Lv.c.toSpec = Lv.c.toSpec)
    (hj : Lv.j ≫ ψ = Spec.map (CommRingCat.ofHom (f : X'.Lv.L.B →+* Lv.L.B)) ≫ X'.Lv.j) :
    LevelHom O R A Lv (D.lv hX) where
  φ :=
    { f := f.comp (evAlg D x)
      r := 1
      r_a := fun _ => Subsingleton.elim _ _
      f_σ := fun g y => by
        obtain rfl := Subsingleton.elim g 1
        rfl }
  ψ := ψ ≫ D.inc x
  ψ_toSpec := by
    change ψ ≫ D.inc x ≫ D.c.toSpec = _
    rw [D.inc_toSpec, hψ]
  j_ψ := by
    change Lv.j ≫ ψ ≫ D.inc x = Spec.map (CommRingCat.ofHom
      ((f.comp (evAlg D x) : D.level.B →ₐ[R] Lv.L.B) : D.level.B →+* Lv.L.B)) ≫ D.j
    have h : Spec.map (CommRingCat.ofHom
        ((f.comp (evAlg D x) : D.level.B →ₐ[R] Lv.L.B) : D.level.B →+* Lv.L.B)) =
        Spec.map (CommRingCat.ofHom (f : X'.Lv.L.B →+* Lv.L.B)) ≫
          Spec.map (CommRingCat.ofHom (D.ev x)) := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      rfl
    rw [h, Category.assoc, D.specMap_ev_j, ← Category.assoc, hj, Category.assoc]

end Ind

/-- **Step 1: `LevelCofinal` from domination of models of connected covers** (proved). -/
theorem levelCofinal_of_dominated (T : Set (Level O R A)) (hT : T.Countable) (hne : T.Nonempty)
    (hgood : ∀ Lv ∈ T, GoodLevel Ω Lv) (hdom : SchemeDominated Ω T) :
    LevelCofinal O R A Ω := by
  obtain ⟨Lv, hLv⟩ := hT.exists_eq_range hne
  refine ⟨Lv, fun n => hgood _ (hLv ▸ Set.mem_range_self n), ?_⟩
  rintro X ⟨Lv₁, _, _, _, _, _, hdim, z₀, D, hX, -, -, hidem, -, -, -, -, -, ⟨e⟩⟩ s
  -- the point of the induced level
  obtain ⟨x, s₁, hs₁⟩ := exists_evAlg_comp D (s.comp e.hom.φ.f)
  obtain ⟨L, hL, f, ψ, hψ, hj, t, ht⟩ := hdom Lv₁.L.B hidem Lv₁.c Lv₁.j Lv₁.j_toSpec s₁
  rw [hLv] at hL
  obtain ⟨n, rfl⟩ := hL
  haveI : Subsingleton (Lv n).L.H := (hgood _ (hLv ▸ Set.mem_range_self n)).1
  refine ⟨n, (levelHomInd D hX (Lv n) x f ψ hψ hj).comp (LevelHom.ofTempHom e.inv), t, ?_⟩
  have he : (e.hom ≫ e.inv).φ.f = AlgHom.id R X.Lv.L.B := by
    rw [Iso.hom_inv_id]
    rfl
  have h1 : ∀ z, t (f z) = s₁ z := fun z => DFunLike.congr_fun ht z
  have h2 : ∀ w, s₁ (evAlg D x w) = s (e.hom.φ.f w) := fun w => DFunLike.congr_fun hs₁ w
  ext y
  change t (f (evAlg D x (e.inv.φ.f y))) = s y
  rw [h1, h2]
  change s ((e.hom ≫ e.inv).φ.f y) = s y
  rw [he]
  rfl

end Step1

/-! ### Step 2: the set of levels from the named classical statements -/

section Step2

variable {K : Type u} [Field K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  {R : Type u} [CommRing R] [Algebra K R]

variable (O R) in
/-- **A good model** of an `R`-algebra `B`: a model `(c, j : Spec B → c)` over `O` (`c` a closed
subscheme of some `ℙ^m_O`) with `c` regular (every stalk is a regular local ring), `j` an open
immersion that is scheme-theoretically dominant, and special fibre connected of dimension `≤ 1`.
(For `B` a connected finite étale algebra over the ring of a curve over `K`, these are the regular
projective models of the smooth compactification of `Spec B` with a connected special fibre.) -/
def IsGoodModel {B : Type u} [CommRing B] [Algebra R B] (c : ModelCode O)
    (j : Spec (CommRingCat.of B) ⟶ c.scheme) : Prop :=
  j ≫ c.toSpec = Spec.map (CommRingCat.ofHom (strMap O R B)) ∧
    (∀ x : c.scheme, IsRegularLocalRing (c.scheme.presheaf.stalk x)) ∧
    IsOpenImmersion j ∧ IsSchemeTheoreticallyDominant j ∧
    ConnectedSpace (specialFibre c.toSpec) ∧ topologicalKrullDim (specialFibre c.toSpec) ≤ 1

variable (R) in
/-- **Named statement (not published in this form): countably many connected finite étale
covers.** There is a countable set of étale codes representing every connected finite étale
`R`-algebra up to `R`-isomorphism. For `R` the ring of a hyperbolic curve over a `p`-adic field
it follows from [SGA1] Exp. V §4–5, Exp. IX Thm. 6.1, Exp. XIII Cor. 2.12 and Krasner's lemma
(finitely many extensions of each degree; [Lang, *Algebraic Number Theory*] Ch. II §5 Prop. 14,
numbering to be checked) by an elementary argument on profinite groups that is not formalised
(module docstring). -/
def EtaleCountable : Prop :=
  ∃ S : Set (EtaleCode R), S.Countable ∧
    ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B],
      (∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) → ∃ C ∈ S, Nonempty (B ≃ₐ[R] C.B)

variable (O R) in
/-- **Named statement: existence of a good model** (Lipman's desingularization, Lichtenbaum's
projectivity, Zariski's connectedness; sources in the module docstring). Every nontrivial
connected finite étale `R`-algebra has a good model. -/
def RegularModelExists : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B] [Nontrivial B],
    (∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) →
    ∃ (c : ModelCode O) (j : Spec (CommRingCat.of B) ⟶ c.scheme), IsGoodModel O R c j

variable (O R) in
/-- **Named statement: resolution of indeterminacy** ([Liu] Cor. 4.1.17, Thm. 9.2.7,
Thm. 8.1.19; sources in the module docstring). If a finite étale `R`-algebra `B` has a good model,
then every model `(c₁, j₁)` of `B` over `O` is dominated by a good model `(c, j)`: there is
`ψ : c → c₁` over `O` with `j ≫ ψ = j₁`. -/
def ResolveIndeterminacy : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B],
    (∃ (c : ModelCode O) (j : Spec (CommRingCat.of B) ⟶ c.scheme), IsGoodModel O R c j) →
    ∀ (c₁ : ModelCode O) (j₁ : Spec (CommRingCat.of B) ⟶ c₁.scheme),
      j₁ ≫ c₁.toSpec = Spec.map (CommRingCat.ofHom (strMap O R B)) →
      ∃ (c : ModelCode O) (j : Spec (CommRingCat.of B) ⟶ c.scheme), IsGoodModel O R c j ∧
        ∃ ψ : c.scheme ⟶ c₁.scheme, ψ ≫ c₁.toSpec = c.toSpec ∧ j ≫ ψ = j₁

variable (O R) in
/-- **Named statement (not published in this form): countably many good models.** For every
finite étale `R`-algebra `B` there is a countable set of good models of `B` such that every good
model is isomorphic to one of them, compatibly with the maps from `Spec B` and over `O`
([Liu] Thm. 9.2.7, Thm. 9.2.2 and finiteness of the residue field; module docstring). -/
def GoodModelsCountable : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra R B] [Algebra.Etale R B] [Module.Finite R B],
    ∃ M : Set (Σ c : ModelCode O, Spec (CommRingCat.of B) ⟶ c.scheme), M.Countable ∧
      (∀ p ∈ M, IsGoodModel O R p.1 p.2) ∧
      ∀ (c : ModelCode O) (j : Spec (CommRingCat.of B) ⟶ c.scheme), IsGoodModel O R c j →
        ∃ p ∈ M, ∃ e : p.1.scheme ≅ c.scheme, e.hom ≫ c.toSpec = p.1.toSpec ∧ p.2 ≫ e.hom = j

variable {A : Type u} [Group A] [MulSemiringAction A R] [Subsingleton A]
  {Ω : Type u} [Field Ω] [Algebra R Ω]

omit [IsDiscreteValuationRing O] in
lemma isIdempotentElem_of_algEquiv {B B' : Type u} [CommRing B] [CommRing B'] [Algebra R B]
    [Algebra R B'] (σ : B ≃ₐ[R] B') (h : ∀ e : B, IsIdempotentElem e → e = 0 ∨ e = 1) :
    ∀ e : B', IsIdempotentElem e → e = 0 ∨ e = 1 := by
  intro e he
  rcases h (σ.symm e) (he.map σ.symm) with h0 | h1
  · exact Or.inl (by simpa using congrArg σ h0)
  · exact Or.inr (by simpa using congrArg σ h1)

lemma goodLevel_mkLevel (C : EtaleCode R) (c : ModelCode O)
    (j : Spec (CommRingCat.of C.B) ⟶ c.scheme) (hg : IsGoodModel O R c j)
    (t : C.B →ₐ[R] Ω) : GoodLevel Ω (mkLevel A C c j hg.1) := by
  obtain ⟨-, -, -, -, hc, hdim⟩ := hg
  exact ⟨inferInstanceAs (Subsingleton (trivLevel A C).H),
    ModelCode.noetherianSpace_specialFibre c, inferInstance,
    ModelCode.quasiSober_specialFibre c, hc, hdim, ⟨t⟩⟩

variable (A Ω) in
/-- **The set of levels of Step 2** (by construction): the levels `mkLevel C p` with `C` in the
countable set of étale codes of `EtaleCountable`, `p` in the countable set of good models of
`C.B` of `GoodModelsCountable` (chosen), and `C.B` having a geometric point. -/
def classicalLevels (S : Set (EtaleCode R))
    (M : ∀ C : EtaleCode R, Set (Σ c : ModelCode O, Spec (CommRingCat.of C.B) ⟶ c.scheme)) :
    Set (Level O R A) :=
  {Lv | ∃ C ∈ S, ∃ p ∈ M C, ∃ h : IsGoodModel O R p.1 p.2,
    Lv = mkLevel A C p.1 p.2 h.1 ∧ Nonempty (C.B →ₐ[R] Ω)}

omit [IsDiscreteValuationRing O] in
lemma countable_classicalLevels (S : Set (EtaleCode R)) (hS : S.Countable)
    (M : ∀ C : EtaleCode R, Set (Σ c : ModelCode O, Spec (CommRingCat.of C.B) ⟶ c.scheme))
    (hM : ∀ C, (M C).Countable) : (classicalLevels A Ω S M).Countable := by
  refine ((hS.biUnion fun C _ => (hM C).biUnion fun p _ =>
    Set.countable_range (fun h : IsGoodModel O R p.1 p.2 => mkLevel A C p.1 p.2 h.1))).mono ?_
  rintro Lv ⟨C, hC, p, hp, h, rfl, -⟩
  exact Set.mem_biUnion hC (Set.mem_biUnion hp ⟨h, rfl⟩)

variable [IsDomain R]

/-- **Step 2: the four named statements give a countable nonempty set of good levels dominating
every model of every connected finite étale cover** (proved). -/
theorem exists_dominated_of_classical (hE : EtaleCountable R) (hL : RegularModelExists O R)
    (hres : ResolveIndeterminacy O R) (hC : GoodModelsCountable O R) :
    ∃ T : Set (Level O R A), T.Countable ∧ T.Nonempty ∧ (∀ Lv ∈ T, GoodLevel Ω Lv) ∧
      SchemeDominated Ω T := by
  obtain ⟨S, hS, hSall⟩ := hE
  have hM : ∀ C : EtaleCode R, ∃ M : Set (Σ c : ModelCode O, Spec (CommRingCat.of C.B) ⟶ c.scheme),
      M.Countable ∧ (∀ p ∈ M, IsGoodModel O R p.1 p.2) ∧
      ∀ (c : ModelCode O) (j : Spec (CommRingCat.of C.B) ⟶ c.scheme), IsGoodModel O R c j →
        ∃ p ∈ M, ∃ e : p.1.scheme ≅ c.scheme, e.hom ≫ c.toSpec = p.1.toSpec ∧ p.2 ≫ e.hom = j :=
    fun C => by
      haveI := C.etale
      haveI := C.finite
      exact hC C.B
  choose M hMc hMg hMall using hM
  -- dominating a model of a connected cover `B₁` with a geometric point
  have key : ∀ (B₁ : Type u) [CommRing B₁] [Algebra R B₁] [Algebra.Etale R B₁]
      [Module.Finite R B₁], (∀ e : B₁, IsIdempotentElem e → e = 0 ∨ e = 1) →
      ∀ (c₁ : ModelCode O) (j₁ : Spec (CommRingCat.of B₁) ⟶ c₁.scheme),
        j₁ ≫ c₁.toSpec = Spec.map (CommRingCat.ofHom (strMap O R B₁)) →
      ∀ s₁ : B₁ →ₐ[R] Ω, ∃ Lv ∈ classicalLevels A Ω S M,
        ∃ (f : B₁ →ₐ[R] Lv.L.B) (ψ : Lv.c.scheme ⟶ c₁.scheme),
        ψ ≫ c₁.toSpec = Lv.c.toSpec ∧
        Lv.j ≫ ψ = Spec.map (CommRingCat.ofHom (f : B₁ →+* Lv.L.B)) ≫ j₁ ∧
        ∃ t : Lv.L.B →ₐ[R] Ω, t.comp f = s₁ := by
    intro B₁ _ _ _ _ hidem c₁ j₁ hj₁ s₁
    obtain ⟨C, hCS, ⟨σ⟩⟩ := hSall B₁ hidem
    haveI := C.etale
    haveI := C.finite
    haveI : Nontrivial C.B := (s₁.comp (σ.symm : C.B →ₐ[R] B₁)).toRingHom.domain_nontrivial
    obtain ⟨c₀, j₀, h₀⟩ := hL C.B (isIdempotentElem_of_algEquiv σ hidem)
    have hj₁' : (Spec.map (CommRingCat.ofHom (σ : B₁ →+* C.B)) ≫ j₁) ≫ c₁.toSpec =
        Spec.map (CommRingCat.ofHom (strMap O R C.B)) := by
      rw [Category.assoc, hj₁, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      ext o
      exact σ.commutes _
    obtain ⟨c, j, hg, ψ₀, hψ₀, hjψ₀⟩ := hres C.B ⟨c₀, j₀, h₀⟩ c₁ _ hj₁'
    obtain ⟨p, hp, e, he, hpe⟩ := hMall C c j hg
    refine ⟨mkLevel A C p.1 p.2 (hMg C p hp).1,
      ⟨C, hCS, p, hp, hMg C p hp, rfl, ⟨s₁.comp (σ.symm : C.B →ₐ[R] B₁)⟩⟩,
      (σ : B₁ →ₐ[R] C.B), e.hom ≫ ψ₀, ?_, ?_, s₁.comp (σ.symm : C.B →ₐ[R] B₁), ?_⟩
    · change e.hom ≫ ψ₀ ≫ c₁.toSpec = p.1.toSpec
      rw [hψ₀, he]
    · change p.2 ≫ e.hom ≫ ψ₀ = _
      rw [← Category.assoc, hpe, hjψ₀]
      rfl
    · ext b
      change s₁ (σ.symm (σ b)) = s₁ b
      rw [AlgEquiv.symm_apply_apply]
  refine ⟨classicalLevels A Ω S M, countable_classicalLevels S hS M hMc, ?_, ?_, key⟩
  · obtain ⟨Lv, hLv, -⟩ := key R (fun _ he => IsIdempotentElem.iff_eq_zero_or_one.1 he)
      (ModelCode.trivial O) (Spec.map (CommRingCat.ofHom (strMap O R R)) ≫
        inv (ModelCode.trivial O).toSpec) (by rw [Category.assoc, IsIso.inv_hom_id,
          Category.comp_id]) (Algebra.ofId R Ω)
    exact ⟨Lv, hLv⟩
  · rintro Lv ⟨C, -, p, -, h, rfl, ⟨t⟩⟩
    exact goodLevel_mkLevel C p.1 p.2 h t

end Step2

/-! ### `LevelCofinal` from the four named statements -/

section Generic

variable {K : Type u} [Field K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  {R : Type u} [CommRing R] [Algebra K R] [IsDomain R]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R] [Subsingleton A]
  {Ω : Type u} [Field Ω] [Algebra R Ω]

/-- **`LevelCofinal` from the four named statements** (proved; Steps 1 and 2). -/
theorem levelCofinal_of_classical (hE : EtaleCountable R) (hL : RegularModelExists O R)
    (hres : ResolveIndeterminacy O R) (hC : GoodModelsCountable O R) :
    LevelCofinal O R A Ω := by
  obtain ⟨T, hT, hne, hgood, hdom⟩ :=
    exists_dominated_of_classical (A := A) (Ω := Ω) hE hL hres hC
  exact levelCofinal_of_dominated T hT hne hgood hdom

end Generic

/-! ### At `X̲_v` -/

section Theta

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **`PivEtaleCountable`** (WP-PLC; **not published in this form**, a consequence of
[SGA1] Exp. V, IX Thm. 6.1, XIII Cor. 2.12 and Krasner's lemma, module docstring):
`EtaleCountable` for the ring of `X̲_v` (its Galois presentation `DGv D v`). **Proved** (WP-ETC,
`pivEtaleCountable_of_published`) from `PivAbsGaloisTFG D v` and `SmoothCurvePi1TFG`, which
replace it in `Phase1StripHyp` since WP-PMC; no longer a named debt. -/
def PivEtaleCountable : Prop := EtaleCountable (DGv D v).R

/-- **Named debt `PivRegularModel`** (WP-PLC; assembled from published theorems of Lipman,
Lichtenbaum and Zariski, not verbatim; module docstring): `RegularModelExists` over `O_{K_v}` for
the ring of `X̲_v`. -/
def PivRegularModel : Prop :=
  RegularModelExists (canonicalValuationSubring (Kv D v)) (DGv D v).R

/-- **Named debt `PivResolveIndet`** (WP-PLC; assembled from [Liu] Cor. 4.1.17, Thm. 9.2.7,
Thm. 8.1.19, not verbatim; module docstring): `ResolveIndeterminacy` over `O_{K_v}` for the ring
of `X̲_v`. -/
def PivResolveIndet : Prop :=
  ResolveIndeterminacy (canonicalValuationSubring (Kv D v)) (DGv D v).R

/-- **Named debt `PivModelsCountable`** (WP-PLC; **not published in this form**; expected true, an
expected consequence of [Liu] Thm. 9.2.7, Thm. 9.2.2, the uniqueness of contractions and the
finiteness of the residue field, [Liu] numbering **(verify)**; not reduced (WP-ETC, WP-PMC): the
reduction needs blow-ups of schemes, which are not in Mathlib or tfg; module docstring):
`GoodModelsCountable` over `O_{K_v}` for the ring of `X̲_v`. A conjunct of `Phase1StripHyp`. -/
def PivModelsCountable : Prop :=
  GoodModelsCountable (canonicalValuationSubring (Kv D v)) (DGv D v).R

/-- **`PivLevelCofinal D v` from the four named statements** (proved;
`levelCofinal_of_classical` with `subsingleton_DGv_A`). -/
theorem pivLevelCofinal_of_classical (hE : PivEtaleCountable D v) (hL : PivRegularModel D v)
    (hres : PivResolveIndet D v) (hC : PivModelsCountable D v) : PivLevelCofinal D v := by
  haveI : IsDomain (DGv D v).R := inferInstanceAs (IsDomain (Genuine.galoisData _ _ _ false).R)
  haveI := subsingleton_DGv_A D v
  exact levelCofinal_of_classical hE hL hres hC

end Theta

end PrimeStrip

end Multiradial

end Iut

skip_premise_index
