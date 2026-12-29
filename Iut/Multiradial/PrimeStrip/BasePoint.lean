/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.Andre.OrbStageLimit
import TemperedFundamentalGroups.Tempered.Comparison
import Iut.Multiradial.PrimeStrip.FibreIso

/-!
# Change of base point for tfg's tempered fibre functors

tfg's tempered fundamental group `temperedPi1 O R A V hV` of `[Spec R / A]` is the automorphism
group of the fibre functor `tempFibre O R A V hV`, which depends on a valuation subring `V` of
`Ω` over `O` (the base point; iut's `Π_v` uses `AffineOrbifold.V`, an arbitrary choice). This file
compares the fibre functors at two base points `V`, `V'` through the formal criterion of
`PrimeStrip/FibreIso.lean`:

* `fibreMap_eq_of_preMap_eq₂`, `fibreMap_eq_of_eq₂`: tfg's rigidity of the orbifold Galois
  objects `OrbGal.obj` holds **across base points**: two morphisms out of `OrbGal.obj` which induce
  the same map at one fibre element at `V` induce the same map of fibres at `V'`. The proof is
  tfg's (`OrbGal.fibreMap_eq_of_preMap_eq`): agreement at the base pair at `V` forces agreement
  of the level maps after `ev₁`, of the model maps on the copy `1`, and of the covering maps on the
  sheet `(1, Z̃)`, none of which depends on the base point;
* **`isRigidTo_galClassO`** (cross-rigidity for `galClassO`) and `nonempty_fibre_galClassO`;
* **`GalFibreSurj O R A Ω`**: morphisms between orbifold Galois objects are surjective on fibres
  (at every base point). This is an unproved input, and it is **possibly false as formalised**
  (WP-GFS, `PrimeStrip/GalFibreSurjEquiv.lean`). Tempered Galois theory gives surjectivity for
  morphisms between **connected** coverings. But tfg's `galClassO` only asks the model map `j` to
  be scheme-theoretically dominant, so it also contains objects presenting disconnected
  coverings;
* **`exists_tempFibre_iso`**: with `GalFibreSurj` and a sequence of pointed Galois objects at `V`
  dominating all of them (tfg's `hctbl`), `tempFibre V ≅ tempFibre V'`;
* `temperedToEtale_conjEquiv`: conjugation by such an isomorphism commutes with the comparison
  `temperedToEtale` up to an inner automorphism of the étale fundamental group.
-/

universe u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TemperedFundamentalGroups

set_option linter.unusedSectionVars false

namespace Iut

namespace Multiradial

namespace PrimeStrip

noncomputable section

open TempObj GaloisObject OrbGal TemperedFundamentalGroups.GaloisLimit

/-! ### Rigidity of `OrbGal.obj` across base points -/

section Rigid

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]
  {A₁ : Type u} [Group A₁] [Subsingleton A₁] [MulSemiringAction A₁ R]
  {X₁ : TempObj O R A₁} (D : IndData (μ₁ A A₁) X₁) [Subsingleton X₁.Lv.L.H]
  (hX : IndFaithful X₁) {E : Type u} [TopologicalSpace E] {p : E → X₁.Lv.Z}
  (hp : IsUniversalCovering.{u, u, u, u} p) (hc : ∀ z, (p ⁻¹' {z}).Countable)
  {Y : TempObj O R A} [IsSchemeTheoreticallyDominant X₁.Lv.j]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (V' : ValuationSubring Ω) (hV' : V'.comap (algebraMap K Ω) = O)
  (hidem : ∀ e : X₁.Lv.L.B, IsIdempotentElem e → e = 0 ∨ e = 1)
  (t₀ : X₁.Lv.L.B →ₐ[R] Ω) (e₀ : E) (he₀ : p e₀ = X₁.Lv.sp V hV t₀)
  (t₁ : X₁.Lv.L.B →ₐ[R] Ω) (e₁ : E) (he₁ : p e₁ = X₁.Lv.sp V' hV' t₁)
  (f g : obj D hX hp hc ⟶ Y)
  (hgal : ∀ t t' : X₁.Lv.L.B →ₐ[R] Ω, ∃ σ : X₁.Lv.L.B ≃ₐ[R] X₁.Lv.L.B,
      t.comp (σ : X₁.Lv.L.B →ₐ[R] X₁.Lv.L.B) = t')
  (hsym : ∀ a : A, ∃ γ : SemilinearAut R A X₁.Lv.L.B, γ.a = a)
  (hact : ∀ γ : SemilinearAut R A X₁.Lv.L.B, ∃ ψ : X₁.Lv.c.scheme ⟶ X₁.Lv.c.scheme,
      ψ ≫ X₁.Lv.c.toSpec = X₁.Lv.c.toSpec ∧
      X₁.Lv.j ≫ ψ = Spec.map (CommRingCat.ofHom (γ.σ : X₁.Lv.L.B →+* X₁.Lv.L.B)) ≫ X₁.Lv.j)

include hidem hgal hsym hact he₁ in
/-- **Rigidity across base points at the base pair**: two morphisms out of `OrbGal.obj` agreeing
on the base pair at `V` induce the same map of fibres at `V'`. -/
theorem fibreMap_eq_of_preMap_eq₂
    (h : preMap V hV f (basePre D hX hp hc V hV t₀ e₀ he₀) =
      preMap V hV g (basePre D hX hp hc V hV t₀ e₀ he₀)) :
    fibreMap V' hV' f = fibreMap V' hV' g := by
  have hf := ev₁_comp_eq_of_preMap_eq D hX hp hc V hV hidem t₀ e₀ he₀ f g h
  have hψ := inc_ψ_eq D hX hp hc f g hf
  have h0 : f.h (Θo D hX hp hc ⟨1, e₀⟩) = g.h (Θo D hX hp hc ⟨1, e₀⟩) :=
    congrArg (fun q => q.1.2) h
  have hsheet := h_eq_of_inc_ψ_eq D hX hp hc e₀ f g hψ h0
  funext w
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective w
  obtain ⟨x, γ, hγ, eψ, heψ, hj, hj', τ, hτ, rfl⟩ :=
    exists_iso_preMap D hX hp hc V' hV' hgal hsym hact t₁ e₁ he₁ q
  exact mk_preMap_eq D hX hp hc V' hV' f g hf hsheet x γ hγ t₁ (τ e₁) _ rfl
    (twHom_h_one D hX hp hc x γ hγ heψ hj τ.continuous hτ e₁)

include hidem hgal hsym hact he₀ he₁ in
/-- **Rigidity across base points**: two morphisms out of `OrbGal.obj` agreeing at one fibre
element at `V` induce the same map of fibres at `V'`. -/
theorem fibreMap_eq_of_eq₂ (u : Fibre Ω V hV (obj D hX hp hc))
    (h : fibreMap V hV f u = fibreMap V hV g u) : fibreMap V' hV' f = fibreMap V' hV' g := by
  obtain ⟨q, rfl⟩ := Quotient.mk_surjective u
  obtain ⟨x, γ, hγ, eψ, heψ, hj, hj', τ, hτ, rfl⟩ :=
    exists_iso_preMap D hX hp hc V hV hgal hsym hact t₀ e₀ he₀ q
  set F := twIso D hX hp hc x γ hγ eψ heψ hj hj' τ hτ
  obtain ⟨k, hk⟩ := Quotient.exact h
  have key := fibreMap_eq_of_preMap_eq₂ D hX hp hc V hV V' hV' hidem t₀ e₀ he₀ t₁ e₁ he₁
    (F.hom ≫ f) (F.hom ≫ g ≫ conjHom Y k) hgal hsym hact (by
      rw [preMap_comp, preMap_comp, preMap_comp, preMap_conjHom]
      exact hk.symm)
  rw [fibreMap_comp, fibreMap_comp, fibreMap_comp, fibreMap_conjHom] at key
  funext w
  obtain ⟨w', rfl⟩ := fibreMap_surjective_of_iso V' hV' F w
  exact congrFun key w'

end Rigid

/-! ### Cross-rigidity and nonempty fibres for `galClassO` -/

section Class

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (V' : ValuationSubring Ω) (hV' : V'.comap (algebraMap K Ω) = O)
  (A₁ : Type u) [Group A₁] [Subsingleton A₁] [MulSemiringAction A₁ R]

/-- **Cross-rigidity for the orbifold Galois objects**: morphisms out of an object of
`galClassO` agreeing at one fibre element at `V` agree on the fibres at `V'`. -/
theorem isRigidTo_galClassO :
    GaloisLimit.IsRigidTo (tempFibre O R A V hV) (tempFibre O R A V' hV')
      (galClassO O R A Ω A₁) := by
  rintro X ⟨Lv₁, _, _, _, _, _, hdim, z₀, D, hX, hne, hgal, hidem, hsym, hact, -, hdom, ⟨e⟩⟩
    Y f f' g hg
  haveI : IsSchemeTheoreticallyDominant (universalObj Lv₁ hdim z₀).Lv.j := hdom
  obtain ⟨t₀, e₀, he₀⟩ := exists_base V hV A₁
    (universalCovering.isUniversalCovering.{u, u, u} hdim z₀) hne
  obtain ⟨t₁, e₁, he₁⟩ := exists_base V' hV' A₁
    (universalCovering.isUniversalCovering.{u, u, u} hdim z₀) hne
  have key := fibreMap_eq_of_eq₂ (X₁ := universalObj Lv₁ hdim z₀) D hX
    (universalCovering.isUniversalCovering.{u, u, u} hdim z₀)
    (universalCovering.isUniversalCovering.{u, u, u} hdim z₀).countable_fibre V hV V' hV' hidem
    t₀ e₀ he₀ t₁ e₁ he₁ (e.inv ≫ f) (e.inv ≫ f') hgal hsym hact (fibreMap V hV e.hom g)
    (by
      simp only [← tempFibre_map_apply, ← Functor.map_comp_apply, Iso.hom_inv_id_assoc]
      exact hg)
  have h₁ : (tempFibre O R A V' hV').map (e.inv ≫ f) =
      (tempFibre O R A V' hV').map (e.inv ≫ f') :=
    congrArg TypeCat.ofHom key
  rw [← e.hom_inv_id_assoc f, ← e.hom_inv_id_assoc f', Functor.map_comp _ e.hom (e.inv ≫ f),
    Functor.map_comp _ e.hom (e.inv ≫ f'), h₁]

/-- **The fibres of the orbifold Galois objects are nonempty** (at every base point). -/
theorem nonempty_fibre_galClassO :
    ∀ G, galClassO O R A Ω A₁ G → Nonempty ((tempFibre O R A V hV).obj G) := by
  rintro X ⟨Lv₁, _, _, _, _, _, hdim, z₀, D, hX, hne, -, -, -, -, -, hdom, ⟨e⟩⟩
  haveI : IsSchemeTheoreticallyDominant (universalObj Lv₁ hdim z₀).Lv.j := hdom
  obtain ⟨t₀, e₀, he₀⟩ := exists_base V hV A₁
    (universalCovering.isUniversalCovering.{u, u, u} hdim z₀) hne
  exact ⟨fibreMap V hV e.inv (Quotient.mk _ (basePre D hX
    (universalCovering.isUniversalCovering.{u, u, u} hdim z₀)
    (universalCovering.isUniversalCovering.{u, u, u} hdim z₀).countable_fibre V hV t₀ e₀ he₀))⟩

end Class

/-! ### The change of base point -/

section Change

variable {K : Type u} [Field K] [CharZero K] {O : ValuationSubring K} [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [PerfectField (IsLocalRing.ResidueField O)]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra.Smooth K R] [IsDomain R]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R] [Finite A]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (V' : ValuationSubring Ω) (hV' : V'.comap (algebraMap K Ω) = O)
  (hp : ∃ p : ℕ, p.Prime ∧ (p : O) ∈ IsLocalRing.maximalIdeal O) (hR : ringKrullDim R = 1)

variable (O R A Ω) in
/-- **Surjectivity on fibres of morphisms between orbifold Galois objects**, at every base point
(an input of the change of base point `exists_tempFibre_iso`). This is a named unproved input
(`scripts/debts.txt`). It has **no verbatim published source** for tfg's `galO`: [Andre] Ch. III
treats connected tempered coverings (not in `references/`). It is **false as formalised** whenever
the base carries a topological double cover with a `4`-gon input and Tate data satisfying
`TateLevelGal` (WP-GFS2, proved: `not_galFibreSurj_of_cover`, `not_galFibreSurj_of_fourGon`,
`PrimeStrip/GalFibreCounter.lean`): `galClassO` only asks `j` to be scheme-theoretically
dominant, so `galO` contains objects presenting disconnected tempered coverings.
`PrimeStrip/GalFibreSurjEquiv.lean` proves the equivalent forms `galFibreSurj_iff_lift`
(lifting of automorphisms) and `galFibreSurj_iff_trans` (transitivity of `temperedPi1`). -/
def GalFibreSurj : Prop :=
  ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O) (G H : TempObj O R A),
    galO O R A Ω G → galO O R A Ω H → ∀ f : G ⟶ H,
      Function.Surjective ((tempFibre O R A V hV).map f)

include hp hR in
/-- **Change of base point**: given `GalFibreSurj` and a sequence of pointed orbifold Galois
objects at `V` dominating all of them (the hypothesis `hctbl` of tfg's
`temperedPi1_hasONSChainO`), the tempered fibre functors at `V` and `V'` are isomorphic. -/
theorem exists_tempFibre_iso
    (hctbl : ∃ s : ℕ → PtGal (tempFibre O R A V hV) (galO O R A Ω), ∀ q, ∃ n, Nonempty (s n ⟶ q))
    (hsurj : GalFibreSurj O R A Ω) :
    Nonempty (tempFibre O R A V hV ≅ tempFibre O R A V' hV') :=
  GaloisLimit.exists_natIso (galoisLimitData_galO V hV hp hR).2.1
    (galoisLimitData_galO V' hV' hp hR).1 (galoisLimitData_galO V' hV' hp hR).2.1
    (isRigidTo_galClassO V hV V' hV' _) (isRigidTo_galClassO V' hV' V hV _)
    (nonempty_fibre_galClassO V hV _) (nonempty_fibre_galClassO V' hV' _) (hsurj V' hV') hctbl

end Change

/-! ### Compatibility with the comparison to the étale fundamental group -/

section Etale

variable {K : Type u} [Field K] (O : ValuationSubring K)
  (R : Type u) [CommRing R] [Algebra K R] (A : Type u) [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)
  (V' : ValuationSubring Ω) (hV' : V'.comap (algebraMap K Ω) = O)

/-- The element of the étale fundamental group by which an isomorphism of tempered fibre
functors conjugates the comparison `temperedToEtale`. -/
def etaleTransport (η : tempFibre O R A V hV ≅ tempFibre O R A V' hV') : etalePi1 R A Ω :=
  FibreIso.transport (etaleToTemp O R A) (etaleToTempFibreIso O R A V hV)
    (etaleToTempFibreIso O R A V' hV') η

/-- **`temperedToEtale` after a change of base point**: conjugation by `η` on the tempered side
is conjugation by `etaleTransport η` on the étale side. -/
theorem temperedToEtale_conjEquiv (η : tempFibre O R A V hV ≅ tempFibre O R A V' hV')
    (σ : temperedPi1 O R A V hV) :
    temperedToEtale O R A V' hV' (FibreIso.conjEquiv η σ) =
      etaleTransport O R A V hV V' hV' η * temperedToEtale O R A V hV σ *
        (etaleTransport O R A V hV V' hV' η)⁻¹ :=
  FibreIso.restrict_conjEquiv (etaleToTemp O R A) (etaleToTempFibreIso O R A V hV)
    (etaleToTempFibreIso O R A V' hV') η σ

end Etale

end

end PrimeStrip

end Multiradial

end Iut
