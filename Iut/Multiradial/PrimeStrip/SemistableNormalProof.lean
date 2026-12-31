/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.ModelFibreStein
import TemperedFundamentalGroups.SemistableReduction.FaithfullyFlatNormal
import TemperedFundamentalGroups.SemistableReduction.NodeLocalRing
import TemperedFundamentalGroups.SemistableReduction.NodeNormal

/-!
# Semistable models are normal (WP-SSN)

**`semistableNormal`** (proved, standard axioms): the named statement `SemistableNormal` of WP-MFT
(`PrimeStrip/ModelFibreStein.lean`): every local ring of a semistable projective model over a
discrete valuation ring (tfg's `ModelCode.IsSemistable`) is an integrally closed domain.

## Proof

Let `x` be a point of the model, `U ∋ x` an affine open with `A = Γ(U)` and `𝔭` the prime of `x`,
such that `A` is étale-locally at `𝔭` the `O`-algebra `M`, `M` the node `O[u,v] ⧸ (u v − ϖⁿ)` or
`O[X]` (tfg's `IsSemistableAt`): there are a ring `C`, étale maps `g : A → C`, `f : M → C` and a
prime `𝔮` of `C` over `𝔭`.

* `M` is an integrally closed domain: for the node with `ϖⁿ ≠ 0` this is tfg's
  `Node.isDomain`, `Node.isIntegrallyClosed` (`O[u, v] ⧸ (u v − c) ≅ O[T, c T⁻¹] ⊆ K[T, T⁻¹]`);
  for `O[X]` it is Mathlib's instance (`Polynomial` over an integrally closed domain,
  [Stacks, Tag 030A]).
* `C_𝔮` is an integrally closed domain, `C` being étale over the integrally closed domain `M`
  (tfg's `isDomain_localization_of_etale`, `isIntegrallyClosed_localization_of_etale`; this is
  the ascent of normality along étale maps, [Stacks, Tag 033C], in the case of a normal domain).
* `A_𝔭 → C_𝔮` is flat (localisation of the étale, hence flat, `g`; Mathlib
  `RingHom.Flat.localRingHom`) and local, hence faithfully flat
  (`Module.FaithfullyFlat.of_flat_of_isLocalHom`), hence injective, so `A_𝔭` is a domain, and
  integrally closed by faithfully flat descent (tfg's `isIntegrallyClosed_of_faithfullyFlat`:
  if `a/s` is integral over `A_𝔭` then `a ∈ s C_𝔮 ∩ A_𝔭 = s A_𝔭`; Matsumura, *Commutative Ring
  Theory*, Cor. to Thm. 23.9, numbering **to verify**).
* The stalk at `x` is the localisation `A_𝔭` (Mathlib `IsAffineOpen.isLocalization_stalk`).

**Uses**: of the model only the semistability clause at `x` (no projectivity, properness or
flatness); of `O` only that it is an integrally closed domain and `ϖ ≠ 0` (true for an
irreducible element of a DVR). The compatibility of `f`, `g` on `O` is not used.
-/

universe u

open CategoryTheory AlgebraicGeometry

set_option linter.unusedSectionVars false

namespace Iut

namespace Multiradial

namespace PrimeStrip

noncomputable section

/-- **Local rings étale-locally isomorphic to a normal domain are normal domains** (proved): if
the ring `A` is étale-locally at `𝔭` (tfg's `IsEtaleLocallyAt`) an integrally closed domain `M`,
then `A_𝔭` is an integrally closed domain. -/
theorem localization_normal_of_isEtaleLocallyAt {O : Type u} [CommRing O] {M : Type u}
    [CommRing M] [Algebra O M] [IsDomain M] [IsIntegrallyClosed M] {A : Type u} [CommRing A]
    [Algebra O A] (𝔭 : Ideal A) [𝔭.IsPrime]
    (h : _root_.SemistableReduction.IsEtaleLocallyAt O M 𝔭) :
    IsDomain (Localization.AtPrime 𝔭) ∧ IsIntegrallyClosed (Localization.AtPrime 𝔭) := by
  obtain ⟨C, _, g, f, 𝔮, hg, hf, h𝔮, hcomap, -⟩ := h
  letI : Algebra M C := f.toAlgebra
  haveI : Algebra.Etale M C := hf
  haveI : IsDomain (Localization.AtPrime 𝔮) :=
    _root_.SemistableReduction.isDomain_localization_of_etale M 𝔮
  haveI : IsIntegrallyClosed (Localization.AtPrime 𝔮) :=
    _root_.SemistableReduction.isIntegrallyClosed_localization_of_etale M 𝔮
  letI : Algebra (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔮) :=
    (Localization.localRingHom 𝔭 𝔮 g hcomap.symm).toAlgebra
  haveI : Module.Flat (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔮) := by
    rw [← RingHom.flat_algebraMap_iff]
    letI : Algebra A C := g.toAlgebra
    haveI : Algebra.Etale A C := hg
    exact RingHom.Flat.localRingHom (RingHom.flat_algebraMap_iff.mpr inferInstance) 𝔮 𝔭
      hcomap.symm
  haveI : IsLocalHom (algebraMap (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔮)) :=
    Localization.isLocalHom_localRingHom _ _ _ _
  haveI : Module.FaithfullyFlat (Localization.AtPrime 𝔭) (Localization.AtPrime 𝔮) :=
    .of_flat_of_isLocalHom
  haveI : IsDomain (Localization.AtPrime 𝔭) :=
    (FaithfulSMul.algebraMap_injective (Localization.AtPrime 𝔭)
      (Localization.AtPrime 𝔮)).isDomain _
  exact ⟨inferInstance, _root_.SemistableReduction.isIntegrallyClosed_of_faithfullyFlat
    (E := Localization.AtPrime 𝔮)⟩

/-- **Semistable local rings are normal domains** (proved): over an integrally closed domain `O`
and for `ϖ ≠ 0`, if `A` is semistable at `𝔭` (tfg's `IsSemistableAt`: étale-locally the node
`O[u,v] ⧸ (u v − ϖⁿ)` or `O[X]`), then `A_𝔭` is an integrally closed domain. -/
theorem localization_normal_of_isSemistableAt {O : Type u} [CommRing O] [IsDomain O]
    [IsIntegrallyClosed O] {ϖ : O} (hϖ : ϖ ≠ 0) {A : Type u} [CommRing A] [Algebra O A]
    (𝔭 : Ideal A) [𝔭.IsPrime] (h : _root_.SemistableReduction.IsSemistableAt ϖ 𝔭) :
    IsDomain (Localization.AtPrime 𝔭) ∧ IsIntegrallyClosed (Localization.AtPrime 𝔭) := by
  rcases h with ⟨n, h⟩ | h
  · have hn : ϖ ^ n ≠ 0 := pow_ne_zero n hϖ
    haveI := _root_.SemistableReduction.Node.isDomain hn
    haveI := _root_.SemistableReduction.Node.isIntegrallyClosed hn
    exact localization_normal_of_isEtaleLocallyAt 𝔭 h
  · exact localization_normal_of_isEtaleLocallyAt 𝔭 h

/-- **`SemistableNormal` holds** (proved; WP-SSN): every local ring of a semistable projective
model over a discrete valuation ring is an integrally closed domain. The stalk at `x` is the
localisation of the sections over the affine neighbourhood `U` of the semistability clause at the
prime of `x` (`IsAffineOpen.isLocalization_stalk`), then `localization_normal_of_isSemistableAt`. -/
theorem semistableNormal : SemistableNormal.{u} := by
  intro O _ _ _ ϖ hϖ c hc x
  obtain ⟨U, hU, hx, hsx⟩ := hc x
  letI := TemperedFundamentalGroups.SemistableReduction.ModelCode.sectionsAlgebra c U
  obtain ⟨hD, hI⟩ := localization_normal_of_isSemistableAt hϖ.ne_zero _ hsx
  letI := TopCat.Presheaf.algebra_section_stalk c.scheme.presheaf ⟨x, hx⟩
  haveI := hU.isLocalization_stalk ⟨x, hx⟩
  let e : Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal ≃+*
      c.scheme.presheaf.stalk x :=
    (IsLocalization.algEquiv (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl _
      (c.scheme.presheaf.stalk x)).toRingEquiv
  exact ⟨e.symm.injective.isDomain e.symm.toRingHom, IsIntegrallyClosed.of_equiv e⟩

end

end PrimeStrip

end Multiradial

end Iut
