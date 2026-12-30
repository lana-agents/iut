/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.TempDenseKer
import Iut.Util.SkipPremiseIndex

/-!
# Density of tfg's comparison map `Π^tp → π₁ᵉᵗ` (MR30 Phase I, WP-TED)

WIP.
-/

open CategoryTheory TemperedFundamentalGroups Pi1.Orbifold GaloisLimit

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
    rw [FibreAut.mul_app, FibreAut.restrict_app]
    have h1 : e.inv.app _ (s k).1.2 = Φ.map (f k) g := (hf k).symm
    rw [h1, ← FibreAut.app_naturality, hα, hy, ← h1, Iso.inv_hom_id_app_apply]
    simp
  have := hS hmem
  simpa using this

end Generic

/-! ### Generic Galois data: the joint lift from geometric points on the covering -/

section Lift

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (DG : Pi1.Orbifold.GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  (O : ValuationSubring k) {V : ValuationSubring Ω} (hV : V.comap (algebraMap k Ω) = O)

/-- **Every geometric point of the level carries a point of the covering** (a property of one
tempered object `X`, at the base point `V`): for every `R`-algebra map `t : B_X → Ω` there is a
point of the covering space `X.P` over the specialization of `t` in the special fibre of the
model. Then the pairs `(t, p)` of the tempered fibre (`TempObj.PreFibre`) have every geometric
point of `B_X` as first coordinate. -/
def CoverPointSurj (X : TempObj O DG.R DG.A) : Prop :=
  ∀ s : X.Lv.L.B →ₐ[DG.R] Ω, ∃ p : X.P.carrier, (p.1.1 : X.Lv.c.scheme) = X.Lv.sp V hV s

/-- An element of `H_L` as an `R`-algebra automorphism of `Ω` (it fixes `L ⊇ R`). -/
def galRAut (σ : Ω ≃ₐ[K₀ k t] Ω) (hσ : σ ∈ DG.HL) : Ω ≃ₐ[DG.R] Ω :=
  AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) fun r => by
    have h := Pi1.Orbifold.CoordRing.algebraMap_mem r
    change algebraMap DG.R Ω r ∈ IntermediateField.fixedField DG.HL at h
    exact h ⟨σ, hσ⟩

omit [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω] in
@[simp] lemma galRAut_apply (σ : Ω ≃ₐ[K₀ k t] Ω) (hσ : σ ∈ DG.HL) (x : Ω) :
    galRAut DG σ hσ x = σ x := rfl

include hV in
/-- **The joint lift of an element of `π₁ᵉᵗ`** (proved; generic, scheme case `H_L = H`). If `X`
satisfies `CoverPointSurj`, then for every `x` in the tempered fibre of `X` and every
`τ ∈ π₁ᵉᵗ` there is `y` in the tempered fibre of `X` whose image under every morphism
`f : X ⟶ etaleToTemp Y` is the `τ`-translate of the image of `x` (under tfg's identification
`etaleToTempFibreIso` of the fibres of `etaleToTemp Y` with the étale fibres). Proof: `τ` is the
action `f ↦ σ ∘ f` of some `σ ∈ H = H_L` (pi1's comparison theorem `GaloisData.equivPi1`); if
`x` is the class of `(s, p)`, then `y` is the class of `(σ ∘ s, p')` for a point `p'` of the
covering over the specialization of `σ ∘ s` (`CoverPointSurj`). -/
theorem exists_etale_lift (hHL : DG.HL = DG.H) (X : TempObj O DG.R DG.A)
    (hX : CoverPointSurj DG O hV X) (x : (tempFibre O DG.R DG.A V hV).obj X)
    (τ : etalePi1 DG.R DG.A Ω) :
    ∃ y : (tempFibre O DG.R DG.A V hV).obj X, ∀ (Y : EquivEtale DG.R DG.A)
      (f : X ⟶ (etaleToTemp O DG.R DG.A).obj Y),
      (etaleToTempFibreIso O DG.R DG.A V hV).hom.app Y ((tempFibre O DG.R DG.A V hV).map f y) =
        τ.app Y ((etaleToTempFibreIso O DG.R DG.A V hV).hom.app Y
          ((tempFibre O DG.R DG.A V hV).map f x)) := by
  obtain ⟨π, rfl⟩ := DG.equivPi1.symm.surjective τ
  obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective π
  have hσ : (σ : Ω ≃ₐ[K₀ k t] Ω) ∈ DG.HL := hHL ▸ σ.2
  induction x using Quotient.inductionOn with
  | h q =>
    set s' : X.Lv.L.B →ₐ[DG.R] Ω :=
      (galRAut DG (σ : Ω ≃ₐ[K₀ k t] Ω) hσ : Ω →ₐ[DG.R] Ω).comp q.1.1
    obtain ⟨p', hp'⟩ := hX s'
    refine ⟨Quotient.mk _ ⟨(s', p'), hp'⟩, fun Y f => ?_⟩
    rw [DG.equivPi1_symm_mk_app]
    refine AlgHom.ext fun b => ?_
    rw [DG.fibreSmul_of_mem hσ]
    rfl

end Lift

end Iut.Multiradial.MonoTheta
