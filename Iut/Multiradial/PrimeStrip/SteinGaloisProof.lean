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

/-- **A common basic open** (proved): around a point of `V ∩ j_Y(Spec B')` there is a basic open of
`V` whose preimage in `Spec B'` is a basic open `D(b')`. -/
lemma exists_common_basicOpen {Y : Scheme.{u}} {B' : Type u} [CommRing B']
    (jY : Spec (CommRingCat.of B') ⟶ Y) [IsOpenImmersion jY] {V : Y.Opens} (hV : IsAffineOpen V)
    (z : Y) (hzV : z ∈ V) (hz : z ∈ jY.opensRange) :
    ∃ (c : Γ(Y, V)) (b' : B'), jY ⁻¹ᵁ Y.basicOpen c = PrimeSpectrum.basicOpen b' ∧
      Y.basicOpen c ≤ jY.opensRange ∧ z ∈ Y.basicOpen c := by
  obtain ⟨c, g, hcg, hzc⟩ :=
    exists_basicOpen_le_affine_inter hV (isAffineOpen_opensRange jY) z ⟨hzV, hz⟩
  have htop : (⊤ : (Spec (CommRingCat.of B')).Opens) ≤ jY ⁻¹ᵁ jY.opensRange := by
    intro p _; exact ⟨p, rfl⟩
  refine ⟨c, (Scheme.ΓSpecIso (CommRingCat.of B')).hom (jY.appLE jY.opensRange ⊤ htop g), ?_,
    ?_, hzc⟩
  · rw [← basicOpen_eq_of_affine', Scheme.basicOpen_appLE, hcg, top_inf_eq]
  · rw [hcg]; exact Y.basicOpen_le g


/-- **Restriction to the generic part is injective** (proved): a section `a` of `f⁻¹V` whose
restriction to `D(φ b') ⊆ Spec B` vanishes is `0`. If `X.basicOpen a ≠ ∅`, it meets the dense
`Spec B` in a point specialising from a minimal prime `ξ₀` of `B`; `ξ₀` lies over a minimal prime
of `B'` (`hgen`), whose image in `V` has no proper generisation, hence is the generic point of the
integral `V`, which lies in `D(c)` (`c ≠ 0`); so `ξ₀ ∈ D(φ b') ∩ j_X⁻¹(X.basicOpen a)`, the
non-vanishing locus of the restriction of `a` (`X` reduced). -/
lemma appLE_injective {X Y : Scheme.{u}} (f : X ⟶ Y) {B B' : Type u} [CommRing B] [CommRing B']
    (φ : B' →+* B) (jX : Spec (CommRingCat.of B) ⟶ X) (jY : Spec (CommRingCat.of B') ⟶ Y)
    [IsOpenImmersion jY] [IsReduced X] [IsDominant jX]
    (hcomm : jX ≫ f = Spec.map (CommRingCat.ofHom φ) ≫ jY)
    (hgen : ∀ P : Ideal B, IsMinimalPrime P → IsMinimalPrime (P.comap φ))
    {V : Y.Opens} (hV : IsAffineOpen V) [IsDomain Γ(Y, V)] (c : Γ(Y, V)) (hc : c ≠ 0) (b' : B')
    (hD : jY ⁻¹ᵁ Y.basicOpen c = PrimeSpectrum.basicOpen b')
    (hle : (PrimeSpectrum.basicOpen (φ b') : (Spec (CommRingCat.of B)).Opens) ≤
      jX ⁻¹ᵁ (f ⁻¹ᵁ V))
    (a : Γ(X, f ⁻¹ᵁ V)) (ha : jX.appLE (f ⁻¹ᵁ V) (PrimeSpectrum.basicOpen (φ b')) hle a = 0) :
    a = 0 := by
  by_contra hne
  have hO : (X.basicOpen a : Set X).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h
    exact hne ((AlgebraicGeometry.basicOpen_eq_bot_iff a).mp (TopologicalSpace.Opens.ext (by simpa using h)))
  obtain ⟨ξ, hξ⟩ := jX.denseRange.exists_mem_open (X.basicOpen a).isOpen hO
  obtain ⟨P₀, hP₀, hle'⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal B))
    (J := ξ.asIdeal) bot_le
  haveI := hP₀.isPrime
  let ξ₀ : Spec (CommRingCat.of B) := (⟨P₀, inferInstance⟩ : PrimeSpectrum B)
  have hspec : ξ₀ ⤳ ξ := (PrimeSpectrum.le_iff_specializes (⟨P₀, inferInstance⟩ :
    PrimeSpectrum B) ξ).mp hle'
  have hξ₀ : jX ξ₀ ∈ X.basicOpen a :=
    (hspec.map jX.continuous).mem_open (X.basicOpen a).isOpen hξ
  set w := jY (Spec.map (CommRingCat.ofHom φ) ξ₀) with hw
  have hfw : f (jX ξ₀) = w := by
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
  have hwV : w ∈ V := by
    rw [← hfw]; exact X.basicOpen_le a hξ₀
  have hgen' := hgen P₀ hP₀
  have hwc : w ∈ Y.basicOpen c := by
    set pw := hV.primeIdealOf ⟨w, hwV⟩
    have hpw : hV.fromSpec pw = w := hV.fromSpec_primeIdealOf ⟨w, hwV⟩
    let η' : PrimeSpectrum Γ(Y, V) := ⟨⊥, Ideal.isPrime_bot⟩
    have hη'w : η' ⤳ pw := (PrimeSpectrum.le_iff_specializes η' pw).mp bot_le
    have hηw : hV.fromSpec η' ⤳ w := hpw ▸ hη'w.map hV.fromSpec.continuous
    have hηc : hV.fromSpec η' ∈ Y.basicOpen c := by
      change η' ∈ hV.fromSpec ⁻¹ᵁ Y.basicOpen c
      rw [hV.fromSpec_preimage_basicOpen]
      exact fun h => hc ((Submodule.mem_bot _).mp h)
    have hηr : hV.fromSpec η' ∈ jY.opensRange :=
      hηw.mem_open jY.opensRange.isOpen ⟨_, hw.symm⟩
    obtain ⟨q, hq⟩ := hηr
    have hqs : q ⤳ Spec.map (CommRingCat.ofHom φ) ξ₀ := by
      rw [← jY.isOpenEmbedding.isInducing.specializes_iff, hq, ← hw]; exact hηw
    have hqle : q.asIdeal ≤ P₀.comap φ :=
      (PrimeSpectrum.le_iff_specializes q _).mpr hqs
    have hqeq : q.asIdeal = P₀.comap φ := le_antisymm hqle (hgen'.2 ⟨q.2, bot_le⟩ hqle)
    have : hV.fromSpec η' = w := by
      rw [← hq, hw]; congr 1; exact PrimeSpectrum.ext hqeq
    rw [← this]; exact hηc
  have hmem : ξ₀ ∈ (Spec (CommRingCat.of B)).basicOpen
      (jX.appLE (f ⁻¹ᵁ V) (PrimeSpectrum.basicOpen (φ b')) hle a) := by
    rw [Scheme.basicOpen_appLE]
    refine ⟨?_, hξ₀⟩
    have : Spec.map (CommRingCat.ofHom φ) ξ₀ ∈ jY ⁻¹ᵁ Y.basicOpen c := hwc
    rw [hD] at this
    exact this
  rw [ha, Scheme.basicOpen_zero] at hmem
  exact hmem

/-- **The ring of `D(b') ⊆ Spec B'` is the localisation `Γ(Y, V)_c`** (proved): when
`j_Y⁻¹(D(c)) = D(b')`, restriction along `j_Y` identifies `Γ(Y, D(c))` with `Γ(Spec B', D(b'))`. -/
lemma isLocalization_appLE {Y : Scheme.{u}} {B' : Type u} [CommRing B']
    (jY : Spec (CommRingCat.of B') ⟶ Y) [IsOpenImmersion jY] {V : Y.Opens} (hV : IsAffineOpen V)
    (c : Γ(Y, V)) (b' : B') (hD : jY ⁻¹ᵁ Y.basicOpen c = PrimeSpectrum.basicOpen b')
    (hR : Y.basicOpen c ≤ jY.opensRange)
    (hlam : (PrimeSpectrum.basicOpen b' : (Spec (CommRingCat.of B')).Opens) ≤ jY ⁻¹ᵁ V) :
    letI := (jY.appLE V (PrimeSpectrum.basicOpen b') hlam).hom.toAlgebra
    IsLocalization.Away c Γ(Spec (CommRingCat.of B'), PrimeSpectrum.basicOpen b') := by
  letI := (jY.appLE V (PrimeSpectrum.basicOpen b') hlam).hom.toAlgebra
  haveI := hV.isLocalization_basicOpen c
  have hι : (PrimeSpectrum.basicOpen b' : (Spec (CommRingCat.of B')).Opens) ≤
      jY ⁻¹ᵁ Y.basicOpen c := hD.ge
  set ι := jY.appLE (Y.basicOpen c) (PrimeSpectrum.basicOpen b') hι
  have hbij : Function.Bijective ι.hom := by
    have himg : jY ''ᵁ (PrimeSpectrum.basicOpen b' : (Spec (CommRingCat.of B')).Opens) =
        Y.basicOpen c := by
      rw [← hD, Scheme.Hom.image_preimage_eq_opensRange_inf, inf_eq_right.mpr hR]
    have := ConcreteCategory.bijective_of_isIso (jY.appIso
      (PrimeSpectrum.basicOpen b' : (Spec (CommRingCat.of B')).Opens)).hom
    rw [Scheme.Hom.appIso_hom'] at this
    exact (Scheme.Hom.appLE_congr _ _ himg rfl (fun φ => Function.Bijective φ.hom)).mp this
  let e : Γ(Y, Y.basicOpen c) ≃ₐ[Γ(Y, V)]
      Γ(Spec (CommRingCat.of B'), PrimeSpectrum.basicOpen b') :=
    AlgEquiv.ofBijective
      { ι.hom with
        commutes' := fun x => by
          change ι (Y.presheaf.map (homOfLE (Y.basicOpen_le c)).op x) =
            jY.appLE V (PrimeSpectrum.basicOpen b') hlam x
          rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE] } hbij
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers c) e

/-- **Integral elements of a localisation of a normal domain** (proved): an element of a
localisation of an integrally closed domain (at non-zero-divisors) which is integral over it comes
from it. -/
lemma exists_eq_of_isIntegral_of_isLocalization {C C₁ : Type*} [CommRing C] [CommRing C₁]
    [IsDomain C] [IsIntegrallyClosed C] [Algebra C C₁] (M : Submonoid C)
    (hM : M ≤ nonZeroDivisors C) [IsLocalization M C₁] (x : C₁) (hx : IsIntegral C x) :
    ∃ y, algebraMap C C₁ y = x := by
  let K := FractionRing C
  let g : C₁ →+* K := IsLocalization.map _ (T := nonZeroDivisors C) (RingHom.id C) hM
  letI := g.toAlgebra
  have : IsScalarTower C C₁ K := IsScalarTower.of_algebraMap_eq'
    (by rw [RingHom.algebraMap_toAlgebra, IsLocalization.map_comp, RingHomCompTriple.comp_eq])
  have := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization M C₁ K
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (hx.map (IsScalarTower.toAlgHom C C₁ K))
  refine ⟨y, IsFractionRing.injective C₁ K ?_⟩
  rw [← IsScalarTower.algebraMap_apply, hy]
  rfl

end SteinGaloisProof

end PrimeStrip

end Multiradial

end Iut
