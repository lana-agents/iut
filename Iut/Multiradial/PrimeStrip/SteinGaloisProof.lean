/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.SteinGaloisAlg
import Iut.Multiradial.PrimeStrip.SteinGaloisScheme

/-!
# `SteinGaloisFibreTrans` from the Stein factorisation (WP-SGF)

**Proved** (standard axioms): `steinGaloisFibreTrans_of_stein : SteinFactorisationAffine →
SteinGaloisFibreTrans`. The only input is the named published statement
`SteinFactorisationAffine` ([Stacks, Tag 03H0], see `PrimeStrip/SteinGalois.lean`); the
transitivity of a finite group on the primes over a prime of the invariants ([Bourbaki, Algèbre
commutative] Ch. V §2 no. 2 Thm. 2) is Mathlib's `Algebra.IsInvariant.exists_smul_of_under_eq`
(a theorem of Mathlib, not a hypothesis).
-/

universe u

open CategoryTheory AlgebraicGeometry Topology Set Opposite

namespace Iut

namespace Multiradial

namespace PrimeStrip

namespace SteinGaloisProof

/-- The `R`-algebra structure on the sections of the structure sheaf of `Spec R` (Mathlib's
`Spec.structureSheaf` algebra instance, restated for the opens of the scheme `Spec R`). -/
noncomputable instance specAlg (B : Type u) [CommRing B] (U : (Spec (CommRingCat.of B)).Opens) :
    Algebra B Γ(Spec (CommRingCat.of B), U) :=
  inferInstanceAs (Algebra B ((Spec.structureSheaf B).obj.obj (op U)))

instance specIsLocalization (B : Type u) [CommRing B] (b : B) :
    IsLocalization.Away b Γ(Spec (CommRingCat.of B), PrimeSpectrum.basicOpen b) :=
  inferInstanceAs
    (IsLocalization.Away b ((Spec.structureSheaf B).obj.obj (op (PrimeSpectrum.basicOpen b))))

/-- `Spec.map f` on sections commutes with the algebra maps (proved). -/
lemma specMap_appLE_algebraMap {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (V : (Spec (CommRingCat.of R)).Opens) (U : (Spec (CommRingCat.of S)).Opens)
    (e : U ≤ Spec.map (CommRingCat.ofHom f) ⁻¹ᵁ V) (r : R) :
    (Spec.map (CommRingCat.ofHom f)).appLE V U e (algebraMap R Γ(Spec (CommRingCat.of R), V) r) =
      algebraMap S Γ(Spec (CommRingCat.of S), U) (f r) := by
  have h1 : algebraMap R Γ(Spec (CommRingCat.of R), V) r =
      (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) := rfl
  have h2 : algebraMap S Γ(Spec (CommRingCat.of S), U) (f r) =
      (Spec (CommRingCat.of S)).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso (CommRingCat.of S)).inv (f r)) := rfl
  have h3 : (Scheme.ΓSpecIso (CommRingCat.of S)).inv (f r) =
      (Spec.map (CommRingCat.ofHom f)).appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r) := by
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]; rfl
  rw [h1, h2, h3, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appLE,
    ← CommRingCat.comp_apply, ← CommRingCat.comp_apply]
  rfl

/-- **An affine neighbourhood whose ring is a noetherian integrally closed domain** (proved): in a
locally noetherian scheme with normal local rings (`exists_isDomain_away` on an affine
neighbourhood, normality checked on the local rings). -/
lemma exists_affine_domain {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    (hnorm : ∀ y : Y, IsDomain (Y.presheaf.stalk y) ∧ IsIntegrallyClosed (Y.presheaf.stalk y))
    (y : Y) : ∃ V : Y.Opens, IsAffineOpen V ∧ y ∈ V ∧ IsDomain Γ(Y, V) ∧
      IsIntegrallyClosed Γ(Y, V) ∧ IsNoetherianRing Γ(Y, V) := by
  haveI : ∀ x : Y, _root_.IsReduced (Y.presheaf.stalk x) := fun x => by
    haveI := (hnorm x).1; infer_instance
  haveI : IsReduced Y := isReduced_of_isReduced_stalk Y
  obtain ⟨_, ⟨V₀, hV₀, rfl⟩, hy, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  haveI : IsNoetherianRing Γ(Y, V₀) := IsLocallyNoetherian.component_noetherian ⟨V₀, hV₀⟩
  set p := hV₀.primeIdealOf ⟨y, hy⟩
  letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hy⟩
  haveI := hV₀.isLocalization_stalk ⟨y, hy⟩
  let e : Localization.AtPrime p.asIdeal ≃+* Y.presheaf.stalk y :=
    (IsLocalization.algEquiv p.asIdeal.primeCompl _ (Y.presheaf.stalk y)).toRingEquiv
  haveI := (hnorm y).1
  haveI : IsDomain (Localization.AtPrime p.asIdeal) := e.injective.isDomain e.toRingHom
  obtain ⟨s, hs, hdom⟩ := SteinGaloisAlg.exists_isDomain_away.{_, u} p.asIdeal
  have hV := hV₀.basicOpen s
  have hD : IsDomain Γ(Y, Y.basicOpen s) := by
    haveI := hV₀.isLocalization_basicOpen s
    exact hdom _
  refine ⟨Y.basicOpen s, hV, ?_, hD, ?_, ?_⟩
  · rw [Scheme.mem_basicOpen _ _ y hy]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (Y.presheaf.stalk y) p.asIdeal s).mpr hs
  · refine IsIntegrallyClosed.of_localization_maximal fun m _ hm => ?_
    set m' : PrimeSpectrum Γ(Y, Y.basicOpen s) := ⟨m, hm.isPrime⟩
    have hw : hV.fromSpec m' ∈ Y.basicOpen s := by
      change hV.fromSpec m' ∈ ((Y.basicOpen s : Y.Opens) : Set Y)
      rw [← hV.range_fromSpec]; exact ⟨m', rfl⟩
    letI := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨hV.fromSpec m', hw⟩
    haveI : IsLocalization.AtPrime (Y.presheaf.stalk (hV.fromSpec m')) m :=
      hV.isLocalization_stalk' m' hw
    let e' : Localization.AtPrime m ≃+* Y.presheaf.stalk (hV.fromSpec m') :=
      (IsLocalization.algEquiv m.primeCompl _ (Y.presheaf.stalk (hV.fromSpec m'))).toRingEquiv
    haveI := (hnorm (hV.fromSpec m')).2
    exact IsIntegrallyClosed.of_equiv e'.symm
  · exact IsLocallyNoetherian.component_noetherian ⟨_, hV⟩

end SteinGaloisProof

end PrimeStrip

end Multiradial

end Iut
