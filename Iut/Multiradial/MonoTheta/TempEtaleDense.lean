/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.TempDenseKer
import Iut.Multiradial.PrimeStrip.PivTateLoop
import Iut.Util.SkipPremiseIndex

/-!
# Density of tfg's comparison map `Π^tp → π₁ᵉᵗ` (MR30 Phase I, WP-TED)

WP-TDV (PR #135, `MonoTheta/TempDenseKer.lean`) reduced `TempDenseV` to the named statement
`TempEtaleDenseV D v`: tfg's comparison homomorphism `temperedToEtale : Π_v → π₁ᵉᵗ(X̲_v)` has dense
range at the base point `Vv D v`. This file proves `TempEtaleDenseV D v` from **transitivity of
`Π_v` on the fibres of a dominating subclass of tfg's orbifold Galois objects `galO`** (intended:
`galOI`) at `Vv D v`
(`tempEtaleDenseV_of_trans`), hence from the Phase I debts `PivCountable`, `PivGalSurj`
(`tempEtaleDenseV_of_piv`, `tempDenseV_of_piv`). `TempEtaleDenseV` is therefore **no longer a
named debt**.

## Proved

* `denseRange_restrict_of_lift` (generic, any functors `Φ : C ⥤ Type`, `Ψ : C' ⥤ Type`,
  `G : C' ⥤ C`, `e : G ⋙ Φ ≅ Ψ`, a class `𝒢` of objects of `C`; formal): if `𝒢` is dominating
  for `Φ`, `FibreAut Φ` is transitive on `Φ X` for `X ∈ 𝒢`, and every `τ ∈ FibreAut Ψ` has a
  joint lift to `Φ X` (a point whose images under all maps `X ⟶ G Y` are the `τ`-translates of
  those of a given point), then `FibreAut.restrict G e` has dense range. The open neighbourhoods
  of `τ` are the cosets of stabilizers of finite sets (`FibreAut.nhds_one_hasBasis`); (dom)
  dominates the finitely many points by one pointed object of `𝒢`. This is the argument of
  Mathlib's `PreGaloisCategory.toAut_surjective_isGalois_finite_family`, without a Galois
  category.
* `CoverSurj X` (definition, a property of one tempered object): the covering `X.P` of the special
  fibre of the model is surjective. `coverSurj_of_iso` (invariance under isomorphism);
  `coverSurj_orbGal` (tfg's normal form `OrbGal.obj D hX hp hc`, the induced covering
  `Ind_1^H Z̃ → ∐_S Z` of a universal covering of a connected `Z`: a point on the copy `x` is hit
  from `((x, 1), e)`, `e` over its fold); **`coverSurj_galClassO`**: every object of `galClassO`
  (so of `galO` and of `galOI ⊆ galO`) has a surjective covering. Uses of the `galClassO`
  conditions: connectedness of the special fibre, the universal covering and the isomorphism to
  the normal form only.
* `exists_etale_lift` (generic Galois data, scheme case `H_L = H`): for `X` with `CoverSurj X`
  every `τ ∈ π₁ᵉᵗ` has a joint lift to the tempered fibre of `X`. By pi1's comparison theorem
  (`GaloisData.equivPi1`) `τ` acts on étale fibres by `f ↦ σ ∘ f` for some `σ ∈ H = H_L`
  (`fibreSmul_of_mem`); if `x = [(s, p)]`, then `y = [(σ ∘ s, p')]` with `p'` over the
  specialization of `σ ∘ s` (`CoverSurj`); the images of `x`, `y` under `f : X ⟶ etaleToTemp Y`
  are `s ∘ f`, `σ ∘ s ∘ f` (`etaleToTempFibreIso`).
* At the genuine `Π_v`: **`tempEtaleDenseV_of_trans`** (no named debt): `TempEtaleDenseV D v` from
  transitivity of `Π_v` on the fibres at `Vv D v` of the objects of a class `𝒢 ⊆ galO` with
  (dom); **`tempEtaleDenseV_of_piv`**, `tempDenseV_of_piv`: from `PivCountable`, `PivGalSurj`
  (`𝒢 = galOI`, `galClassOI_le`, (dom) `galoisLimitData_galOI_V`, transitivity
  `exists_fibreAut_app_eq_V`).

## Inputs actually used

`tempEtaleDenseV_of_trans` uses of `Π_v` only its action on the fibres of the objects of `𝒢`
and on the tempered coverings `etaleToTemp Y`; of `π₁ᵉᵗ` only pi1's comparison theorem
`equivPi1` (every element acts by a Galois element `σ ∈ H`); of the objects of `𝒢` only (dom),
the transitivity hypothesis and their membership in `galO` (through `coverSurj_galClassO`). The
named debts `PivCountable`, `PivGalSurj` enter `tempEtaleDenseV_of_piv` only through
`exists_fibreAut_app_eq_V` (transitivity on the fibres of `galOI`).

## Caveats

* This is a statement about **tfg's model** (`temperedPi1`, `temperedToEtale`); it is not a proof
  of [SemiAnbd] §6 (`references/semianbd.txt` l.3436–3446) or of [André] §4.5, which concern
  André's tempered group and its profinite completion.
* **Vacuity.** `PivGalSurj` is `GalFibreSurjOI` (PR #130); since WP-GFSOI it is proved from
  `PivModelFibreTrans` (itself proved, WP-MFT, from `SteinGaloisFibreTrans`,
  `SemistableNormal`; `SemistableNormal` proved, #146).
  Its `galO` form `PivGalSurjO` is refuted (WP-GFS2, unless `TateLevelGalV` or `FourGonCoverV`
  fails) and has no consumer here; transitivity on the fibres of `galO` at `Vv D v` would imply
  surjectivity of the fibre maps (`surjective_map_of_transitive`), so the `galO` instance of
  `tempEtaleDenseV_of_trans` is not used. No published source verbatim for tfg's category.
-/

open AffOrbicurve AlgebraicGeometry CategoryTheory TemperedFundamentalGroups Pi1.Orbifold
  GaloisLimit

noncomputable section

universe u v w u' v'

namespace Iut.Multiradial.MonoTheta

/-! ### Generic: density of a restriction map from transitivity on a dominating class -/

section Generic

variable {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {Φ : C ⥤ Type w} {Ψ : C' ⥤ Type w} (G : C' ⥤ C) (e : G ⋙ Φ ≅ Ψ) {𝒢 : ObjectProperty C}

/-- **Density of a restriction map** (proved; formal). Let `𝒢` be a class of objects of `C`
that is dominating for `Φ` (every finite family of pointed objects is dominated by a pointed
object of `𝒢`), such that `FibreAut Φ` acts transitively on `Φ X` for `X ∈ 𝒢`, and such that for
every `X ∈ 𝒢`, `x ∈ Φ X` and `τ ∈ FibreAut Ψ` there is `y ∈ Φ X` whose images under all maps
`X ⟶ G Y` are the `τ`-translates of the images of `x` (`hlift`, a joint lift of `τ`). Then
`FibreAut.restrict G e : FibreAut Φ → FibreAut Ψ` has dense range. -/
theorem denseRange_restrict_of_lift (hdom : IsDominating Φ 𝒢)
    (htrans : ∀ X, 𝒢 X → ∀ x y : Φ.obj X, ∃ α : FibreAut Φ, α.app X x = y)
    (hlift : ∀ X, 𝒢 X → ∀ (x : Φ.obj X) (τ : FibreAut Ψ), ∃ y : Φ.obj X,
      ∀ (Y : C') (f : X ⟶ G.obj Y),
        e.hom.app Y (Φ.map f y) = τ.app Y (e.hom.app Y (Φ.map f x))) :
    DenseRange (FibreAut.restrict G e) := by
  classical
  intro τ
  rw [mem_closure_iff_nhds]
  intro U hU
  have hU' : (fun σ => τ * σ) ⁻¹' U ∈ nhds (1 : FibreAut Ψ) := by
    refine (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds ?_
    change U ∈ nhds (τ * 1)
    rwa [mul_one]
  obtain ⟨S, -, hS⟩ := (FibreAut.nhds_one_hasBasis Ψ).mem_iff.mp hU'
  set n := S.card
  let s : Fin n ≃ S := S.equivFin.symm
  let P : Fin n → Σ X : C, Φ.obj X := fun k => ⟨G.obj (s k).1.1, e.inv.app _ (s k).1.2⟩
  obtain ⟨X, hX, g, f, hf⟩ := hdom n P
  obtain ⟨y, hy⟩ := hlift X hX g τ
  obtain ⟨α, hα⟩ := htrans X hX g y
  refine ⟨FibreAut.restrict G e α, ?_, α, rfl⟩
  have hmem : τ⁻¹ * FibreAut.restrict G e α ∈ FibreAut.stabilizer Ψ S := by
    rw [FibreAut.mem_stabilizer]
    intro p hp
    obtain ⟨k, hk⟩ := s.surjective ⟨p, hp⟩
    have hk' : p = (s k).1 := congrArg Subtype.val hk.symm
    subst hk'
    have h1 : e.inv.app _ (s k).1.2 = Φ.map (f k) g := (hf k).symm
    have h2 : α.app (G.obj (s k).1.1) (e.inv.app _ (s k).1.2) = Φ.map (f k) y := by
      rw [h1, FibreAut.app_naturality, hα]
    have h3 : e.hom.app (s k).1.1 (Φ.map (f k) y) = τ.app _ (s k).1.2 := by
      rw [hy, ← h1]
      exact congrArg (τ.app _) (Iso.inv_hom_id_app_apply e _ _)
    have key : (FibreAut.restrict G e α).app (s k).1.1 (s k).1.2 = τ.app _ (s k).1.2 :=
      (congrArg (fun z => e.hom.app (s k).1.1 z) h2).trans h3
    rw [FibreAut.mul_app, key]
    simp
  have := hS hmem
  simpa using this

end Generic


/-! ### Surjectivity of the covering of the special fibre for tfg's Galois objects -/

section Cover

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]

/-- **The covering of the special fibre is surjective** (a property of one tempered object `X`):
every point of the special fibre `Z` of the model of `X` lies under a point of the covering space
`X.P`. With it, every geometric point `t` of the level of `X` is the first coordinate of a pair
`(t, p)` of the tempered fibre (`TempObj.PreFibre`), at every base point. -/
def CoverSurj (X : TempObj O R A) : Prop :=
  Function.Surjective fun q : X.P.carrier => q.1.1

omit [SMulCommClass A K R] in
/-- `CoverSurj` is invariant under isomorphism (proved): the special fibre maps of the model
maps of an isomorphism are inverse, and the maps of covering spaces lie over them. -/
theorem coverSurj_of_iso {X Y : TempObj O R A} (e : X ≅ Y) (h : CoverSurj Y) : CoverSurj X := by
  intro z
  obtain ⟨q, hq⟩ := h (specialFibreMap e.hom.ψ e.hom.ψ_toSpec z)
  refine ⟨e.inv.h q, Subtype.ext ?_⟩
  change ((e.inv.h q).1.1 : X.Lv.c.scheme) = z.1
  rw [e.inv.fst_h, congrArg Subtype.val hq, coe_specialFibreMap]
  change (e.hom ≫ e.inv).ψ z.1 = z.1
  rw [e.hom_inv_id]
  rfl

variable {A₁ : Type u} [Group A₁] [Subsingleton A₁] [MulSemiringAction A₁ R]
  {X' : TempObj O R A₁} [Subsingleton X'.Lv.L.H] [Finite X'.Lv.L.H]
  (D : IndData (OrbGal.μ₁ A A₁) X') (hX : IndFaithful X') {E : Type u} [TopologicalSpace E]
  {p : E → X'.Lv.Z} (hp : IsUniversalCovering.{u, u, u, u} p) (hc : ∀ z, (p ⁻¹' {z}).Countable)

omit [Subsingleton X'.Lv.L.H] in
/-- **The covering of tfg's orbifold Galois object `OrbGal.obj` is surjective** (proved), if the
special fibre `Z` of the scheme level is connected: the covering space is `Ind_1^H Z̃` over
`∐_S Z`; a point `z` on the copy `x` is the image of `(k, e)` with `k ∈ H` the element `(x, 1)` of
`S × H'` (which maps the copy `1` to the copy `x`) and `e ∈ Z̃` over the fold of `z` (the
universal covering `Z̃ → Z` is surjective, `Z` being connected). -/
theorem coverSurj_orbGal [ConnectedSpace X'.Lv.Z] : CoverSurj (OrbGal.obj D hX hp hc) := by
  intro z
  haveI := hp.connectedSpace
  obtain ⟨e, he⟩ := hp.isCoveringMap.surjective_of_connectedSpace (D.foldS hX z)
  obtain ⟨w, hw⟩ := D.exists_inc_copy z.1
  have hfold : (D.foldS hX z).1 = w := by
    rw [IndData.coe_foldS, ← hw, ← Scheme.Hom.comp_apply, D.inc_fold]
    try rfl
  refine ⟨GaloisObject.Θ (D.lv hX) (OrbGal.isUniversalCovering_proj D hX hp)
    (OrbGal.countable_proj D hX hc) ⟨D.equivT hX (D.copy z.1, 1), e⟩, Subtype.ext ?_⟩
  change ((D.lv hX).ρs (D.equivT hX (D.copy z.1, 1)) (D.inc₁S hX (p e))).1 = z.1
  rw [Level.ρs_apply, IndData.inc₁S_coe]
  change D.actHom ((D.equivT hX).symm (D.equivT hX (D.copy z.1, 1))) (D.inc 1 (p e).1) = z.1
  rw [MulEquiv.symm_apply_apply, ← Scheme.Hom.comp_apply, D.inc_actHom, Scheme.Hom.comp_apply,
    he, hfold]
  simp only [map_one, inv_one, mul_one]
  exact hw

/-- **The orbifold Galois objects `galClassO` have surjective coverings** (proved): an object of
`galClassO` is isomorphic to `OrbGal.obj D hX …` over the universal covering of the connected
special fibre of a scheme level (`coverSurj_orbGal`, `coverSurj_of_iso`). Uses of the
`galClassO` conditions only: connectedness of the special fibre, triviality of `H` of the scheme
level, and the isomorphism to the normal form. -/
theorem coverSurj_galClassO (Ω : Type u) [Field Ω] [Algebra R Ω] (X : TempObj O R A)
    (hX : galClassO O R A Ω OrbGal.Unit₁.{u} X) : CoverSurj X := by
  rintro z
  obtain ⟨Lv₁, _, _, _, _, hconn, hdim, z₀, D, hX, -, -, -, -, -, -, -, ⟨e⟩⟩ := hX
  haveI : ConnectedSpace (GaloisObject.universalObj Lv₁ hdim z₀).Lv.Z := hconn
  exact coverSurj_of_iso e (coverSurj_orbGal D hX _ _) z

end Cover

/-! ### Generic Galois data: the joint lift from geometric points on the covering -/

section Lift

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (DG : Pi1.Orbifold.GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  (O : ValuationSubring k) {V : ValuationSubring Ω} (hV : V.comap (algebraMap k Ω) = O)

/-- An element of `H_L` as an `R`-algebra automorphism of `Ω` (it fixes `L ⊇ R`). -/
def galRAut (σ : Ω ≃ₐ[K₀ k t] Ω) (hσ : σ ∈ DG.HL) : Ω ≃ₐ[DG.R] Ω :=
  AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun r => by
    have h := Pi1.Orbifold.CoordRing.algebraMap_mem r
    change algebraMap DG.R Ω r ∈ IntermediateField.fixedField DG.HL at h
    exact h ⟨σ, hσ⟩

omit [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω] in
@[simp] lemma galRAut_apply (σ : Ω ≃ₐ[K₀ k t] Ω) (hσ : σ ∈ DG.HL) (x : Ω) :
    galRAut DG σ hσ x = σ x := rfl

omit [IsAlgClosed Ω] in
/-- **The joint lift of an element of `π₁ᵉᵗ`** (proved; generic, scheme case `H_L = H`). If `X`
satisfies `CoverSurj`, then for every `x` in the tempered fibre of `X` and every
`τ ∈ π₁ᵉᵗ` there is `y` in the tempered fibre of `X` whose image under every morphism
`f : X ⟶ etaleToTemp Y` is the `τ`-translate of the image of `x` (under tfg's identification
`etaleToTempFibreIso` of the fibres of `etaleToTemp Y` with the étale fibres). Proof: `τ` is the
action `f ↦ σ ∘ f` of some `σ ∈ H = H_L` (pi1's comparison theorem `GaloisData.equivPi1`); if
`x` is the class of `(s, p)`, then `y` is the class of `(σ ∘ s, p')` for a point `p'` of the
covering over the specialization of `σ ∘ s` (`CoverSurj`). -/
theorem exists_etale_lift (hHL : DG.HL = DG.H) (X : TempObj O DG.R DG.A)
    (hX : CoverSurj X) (x : (tempFibre O DG.R DG.A V hV).obj X)
    (τ : etalePi1 DG.R DG.A Ω) :
    ∃ y : (tempFibre O DG.R DG.A V hV).obj X, ∀ (Y : EquivEtale DG.R DG.A)
      (f : X ⟶ (etaleToTemp O DG.R DG.A).obj Y),
      (etaleToTempFibreIso O DG.R DG.A V hV).hom.app Y ((tempFibre O DG.R DG.A V hV).map f y) =
        τ.app Y ((etaleToTempFibreIso O DG.R DG.A V hV).hom.app Y
          ((tempFibre O DG.R DG.A V hV).map f x)) := by
  obtain ⟨π, rfl⟩ := DG.equivPi1.symm.surjective τ
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective π
  have hσ : (σ : Ω ≃ₐ[K₀ k t] Ω) ∈ DG.HL := by rw [hHL]; exact σ.2
  induction x using Quotient.inductionOn with
  | h q =>
    set s' : X.Lv.L.B →ₐ[DG.R] Ω :=
      (galRAut DG (σ : Ω ≃ₐ[K₀ k t] Ω) hσ : Ω →ₐ[DG.R] Ω).comp q.1.1
    obtain ⟨p', hp'⟩ := hX (X.Lv.sp V hV s')
    refine ⟨Quotient.mk _ ⟨(s', p'), congrArg Subtype.val hp'⟩, fun Y f => ?_⟩
    change _ = DG.fibreSmul σ Y (q.1.1.comp f.φ.f)
    exact AlgHom.ext fun b => (DG.fibreSmul_of_mem hσ Y (q.1.1.comp f.φ.f) b).symm

end Lift

/-! ### At the genuine `Π_v` -/

section Genuine

open NumberField Anabelian Iut.Multiradial.PrimeStrip

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-- **`TempEtaleDenseV` from transitivity on a dominating subclass of `galO`** (proved; no named
debt). Let `𝒢 ⊆ galO` be a class of tempered objects of `X̲_v` that is dominating for the fibre
functor `PhiV D v` at `Vv D v`, and assume that `Π_v` acts transitively on the fibres of the
objects of `𝒢` (at the base point `Vv D v` only). Then tfg's comparison map has dense range:
`denseRange_restrict_of_lift` with the joint lift `exists_etale_lift` (scheme case `H_L = H`,
`DGv_HL`; the coverings of the objects of `galO` are surjective, `coverSurj_galClassO`).
Uses of `𝒢`: only (dom), transitivity and `𝒢 ⊆ galO`. Intended instance: tfg's
open-immersion class `galOI ⊆ galO` (`galClassOI_le`, PR #130); the `galO` instance is refuted.
A statement about tfg's model; not a proof of [SemiAnbd] §6 or [André] §4. -/
theorem tempEtaleDenseV_of_trans
    (𝒢 : ObjectProperty (TempObj (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A))
    (hle : ∀ X, 𝒢 X → galO (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
      (Genuine.Ω (Xv D v).E) X)
    (hdom : IsDominating (PhiV D v) 𝒢)
    (htr : ∀ X, 𝒢 X → ∀ x y : (PhiV D v).obj X, ∃ α : FibreAut (PhiV D v), α.app X x = y) :
    TempEtaleDenseV D v :=
  denseRange_restrict_of_lift (etaleToTemp _ _ _)
    (etaleToTempFibreIso _ (DGv D v).R (DGv D v).A (Vv D v) (Vv_comap D v)) hdom htr
    (fun X hX x τ => exists_etale_lift (DGv D v) _ (Vv_comap D v) (DGv_HL D v) X
      (coverSurj_galClassO _ X (hle X hX)) x τ)

/-- **`TempEtaleDenseV` from `PivCountable`, `PivGalSurj`** (proved from the named debts
`PivCountable`, `PivGalSurj`): `tempEtaleDenseV_of_trans` for `𝒢 = galOI` (`galClassOI_le`), with
(dom) from `galoisLimitData_galOI_V` (unconditional) and transitivity from
`exists_fibreAut_app_eq_V` (the only place where the debts enter). **Caveat:** `PivGalSurj` is
`GalFibreSurjOI`, proved (WP-GFSOI) from `PivModelFibreTrans` (proved, WP-MFT, from
`SteinGaloisFibreTrans`); its
`galO` form is refuted (WP-GFS2) and not used here. -/
theorem tempEtaleDenseV_of_piv (hc : PivCountable D v) (hs : PivGalSurj D v) :
    TempEtaleDenseV D v :=
  tempEtaleDenseV_of_trans _ (fun _ h => galClassOI_le _ _ _ _ _ h) galoisLimitData_galOI_V.2.1
    (fun X hX x y => exists_fibreAut_app_eq_V hc hs ⟨X, hX, x⟩ y)

/-- **`TempDenseV` from `PivCountable`, `PivGalSurj`** (proved from the named debts
`PivCountable`, `PivGalSurj`): `tempDenseV_of_tempEtaleDenseV` (WP-TDV) with
`tempEtaleDenseV_of_piv`. Same caveat as `tempEtaleDenseV_of_piv`. -/
theorem tempDenseV_of_piv (hc : PivCountable D v) (hs : PivGalSurj D v) : TempDenseV D v :=
  tempDenseV_of_tempEtaleDenseV (tempEtaleDenseV_of_piv hc hs) hc hs

end Genuine

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
