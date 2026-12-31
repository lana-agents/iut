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
    exact hne ((AlgebraicGeometry.basicOpen_eq_bot_iff a).mp
      (TopologicalSpace.Opens.ext (by simpa using h)))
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

open SteinGaloisScheme

section AutOver

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {R₀ B B' : Type u} [CommRing R₀] [CommRing B]
  [CommRing B'] [Algebra R₀ B] [Algebra R₀ B'] (φ : B' →ₐ[R₀] B)
  (jX : Spec (CommRingCat.of B) ⟶ X)

/-- The identity is an automorphism over `f` and `φ` (proved). -/
lemma isAutOverMap_refl : IsAutOverMap f φ jX AlgEquiv.refl (Iso.refl X) := by
  refine ⟨by ext; rfl, ?_, by simp⟩
  have : CommRingCat.ofHom ((AlgEquiv.refl : B ≃ₐ[R₀] B) : B →+* B) = 𝟙 _ := rfl
  rw [this, Spec.map_id]
  simp

/-- Automorphisms over `f` and `φ` compose (proved). -/
lemma isAutOverMap_trans {γ₁ γ₂ : B ≃ₐ[R₀] B} {e₁ e₂ : X ≅ X}
    (h₁ : IsAutOverMap f φ jX γ₁ e₁) (h₂ : IsAutOverMap f φ jX γ₂ e₂) :
    IsAutOverMap f φ jX (γ₂.trans γ₁) (e₁ ≪≫ e₂) := by
  obtain ⟨a₁, b₁, c₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂⟩ := h₂
  refine ⟨?_, ?_, ?_⟩
  · ext x
    have h1 := congrArg (fun g : B' →ₐ[R₀] B => g x) a₁
    have h2 := congrArg (fun g : B' →ₐ[R₀] B => g x) a₂
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1 h2 ⊢
    rw [AlgEquiv.trans_apply, h2, h1]
  · have : CommRingCat.ofHom ((γ₂.trans γ₁ : B ≃ₐ[R₀] B) : B →+* B) =
        CommRingCat.ofHom (γ₂ : B →+* B) ≫ CommRingCat.ofHom (γ₁ : B →+* B) := rfl
    rw [this, Spec.map_comp, Iso.trans_hom, ← Category.assoc, b₁, Category.assoc, b₂,
      Category.assoc]
  · rw [Iso.trans_hom, Category.assoc, c₂, c₁]

/-- The inverse of an automorphism over `f` and `φ` is one (proved). -/
lemma isAutOverMap_symm {γ : B ≃ₐ[R₀] B} {e : X ≅ X} (h : IsAutOverMap f φ jX γ e) :
    IsAutOverMap f φ jX γ.symm e.symm := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · ext x
    have h1 := congrArg (fun g : B' →ₐ[R₀] B => g x) a
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at h1 ⊢
    conv_lhs => rw [← h1]
    exact γ.symm_apply_apply _
  · have hS : Spec.map (CommRingCat.ofHom ((γ.symm : B ≃ₐ[R₀] B) : B →+* B)) ≫
        Spec.map (CommRingCat.ofHom (γ : B →+* B)) = 𝟙 _ := by
      rw [← Spec.map_comp]
      have : CommRingCat.ofHom (γ : B →+* B) ≫ CommRingCat.ofHom ((γ.symm : B ≃ₐ[R₀] B) :
          B →+* B) = 𝟙 _ := by
        ext x; exact γ.symm_apply_apply x
      rw [this, Spec.map_id]
    calc jX ≫ e.symm.hom = (Spec.map (CommRingCat.ofHom ((γ.symm : B ≃ₐ[R₀] B) : B →+* B)) ≫
          Spec.map (CommRingCat.ofHom (γ : B →+* B))) ≫ jX ≫ e.inv := by
            rw [hS, Category.id_comp]; rfl
      _ = Spec.map (CommRingCat.ofHom ((γ.symm : B ≃ₐ[R₀] B) : B →+* B)) ≫ jX := by
            rw [Category.assoc, ← Category.assoc _ jX, ← b, Category.assoc, e.hom_inv_id,
              Category.comp_id]
  · change e.inv ≫ f = f
    conv_lhs => rw [← c]
    rw [← Category.assoc, e.inv_hom_id, Category.id_comp]

end AutOver

/-- `appLE` only depends on the morphism (transport along an equality of morphisms). -/
lemma appLE_eq_of_eq {S T : Scheme.{u}} {g g' : S ⟶ T} (h : g = g') (U : T.Opens) (W : S.Opens)
    (e : W ≤ g ⁻¹ᵁ U) (e' : W ≤ g' ⁻¹ᵁ U) : g.appLE U W e = g'.appLE U W e' := by
  subst h; rfl

/-- A localisation `B_b` is nonzero if `b` avoids some prime. -/
lemma nontrivial_of_not_mem {B : Type u} [CommRing B] (b : B) (ξ : PrimeSpectrum B)
    (hb : b ∉ ξ.asIdeal) (A : Type u) [CommRing A] [Algebra B A] [IsLocalization.Away b A] :
    Nontrivial A := by
  refine ⟨⟨0, 1, fun h => ?_⟩⟩
  have h1 : algebraMap B A 1 = 0 := by rw [map_one]; exact h.symm
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers b) A 1).mp h1
  simp only [mul_one] at hn
  exact hb (ξ.2.mem_of_pow_mem n (hn ▸ ξ.asIdeal.zero_mem))

/-- **`SteinGaloisFibreTrans` holds, given the Stein factorisation** (proved, standard axioms; the
only hypothesis is the named published statement `SteinFactorisationAffine`, [Stacks, Tag 03H0]).

Proof: for `x, x'` in one fibre over `y`, choose an affine `V ∋ y` with `C = Γ(Y, V)` a noetherian
normal domain (`exists_affine_domain`), and a basic open `D(c) ⊆ V` meeting `f(Spec B)` with
`j_Y⁻¹ D(c) = D(b')` (`exists_common_basicOpen`). Put `A = Γ(X, f⁻¹V)`, `C₁ = Γ(Spec B', D(b')) =
C_c` and `A₁ = Γ(Spec B, D(φ b')) = B_{φ b'}`. The algebraic bridge (`SteinGaloisAlg.bridge`)
gives on `C₁ → A₁`: injectivity, invariants and jointly injective geometric points; the
restriction `ρ : A → A₁` is injective (`appLE_injective`), so `A` (finite over `C` by the Stein
factorisation) has a finite group `G` of `C`-automorphisms induced by the automorphisms `(γ, e)`
over `f`, with `A^G = C` (normality of `C`). Bourbaki's theorem (Mathlib's
`Algebra.IsInvariant.exists_smul_of_under_eq`) moves the prime of `x` to that of `x'`, i.e. some
`e` maps `x` to a point with the same image as `x'` in `Spec A`, and the Stein factorisation puts
these in one connected component of the fibre (`stein_affine`). -/
theorem steinGaloisFibreTrans_of_stein (hS : SteinFactorisationAffine.{u}) :
    SteinGaloisFibreTrans.{u} := by
  intro X Y f R₀ B B' _ _ _ _ _ φ jX jY Ω _ _ _ _ hprop hred hnoeth hnorm hjX hdom hjY hcomm
    hint hker hcov htr x x' hxx'
  -- Step 1: an affine neighbourhood `V` of `f x'` with normal noetherian domain ring
  obtain ⟨V, hV, hyV, hCdom, hCnorm, hCnoeth⟩ := exists_affine_domain hnorm (f x')
  set U := f ⁻¹ᵁ V with hU
  have hxU : x ∈ U := show f x ∈ V from hxx' ▸ hyV
  have hx'U : x' ∈ U := hyV
  -- Step 2: a point of `Spec B` over `V`, and a common basic open
  obtain ⟨ξ, hξ⟩ := jX.denseRange.exists_mem_open U.isOpen ⟨x', hx'U⟩
  have hzR : f (jX ξ) ∈ jY.opensRange :=
    ⟨Spec.map (CommRingCat.ofHom (φ : B' →+* B)) ξ, by
      rw [← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply]⟩
  obtain ⟨c, b', hD, hR, hzc⟩ := exists_common_basicOpen jY hV (f (jX ξ)) hξ hzR
  have hc0 : c ≠ 0 := by
    rintro rfl; simp at hzc
  set O' : (Spec (CommRingCat.of B')).Opens := PrimeSpectrum.basicOpen b' with hO'
  set O : (Spec (CommRingCat.of B)).Opens := PrimeSpectrum.basicOpen (φ b') with hO
  have hlam : O' ≤ jY ⁻¹ᵁ V := by
    intro p hp
    have hp' : p ∈ jY ⁻¹ᵁ Y.basicOpen c := by rw [hD]; exact hp
    exact Y.basicOpen_le c hp'
  have hrho : O ≤ jX ⁻¹ᵁ U := by
    intro p hp
    change f (jX p) ∈ V
    rw [← Scheme.Hom.comp_apply, hcomm, Scheme.Hom.comp_apply]
    exact hlam hp
  have hOO : O ≤ Spec.map (CommRingCat.ofHom (φ : B' →+* B)) ⁻¹ᵁ O' := le_rfl
  -- the rings
  set ψ : Γ(Spec (CommRingCat.of B'), O') →+* Γ(Spec (CommRingCat.of B), O) :=
    ((Spec.map (CommRingCat.ofHom (φ : B' →+* B))).appLE O' O hOO).hom
  set lam : Γ(Y, V) →+* Γ(Spec (CommRingCat.of B'), O') := (jY.appLE V O' hlam).hom
  set ρ : Γ(X, U) →+* Γ(Spec (CommRingCat.of B), O) := (jX.appLE U O hrho).hom
  have hψ : ψ.comp (algebraMap B' Γ(Spec (CommRingCat.of B'), O')) =
      (algebraMap B Γ(Spec (CommRingCat.of B), O)).comp (φ : B' →+* B) :=
    RingHom.ext fun r => specMap_appLE_algebraMap (φ : B' →+* B) O' O hOO r
  have hsq : ρ.comp (f.app V).hom = ψ.comp lam := by
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    congr 1
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_eq_of_eq hcomm _ _ _ _
  -- properties of `C₁ = Γ(Spec B', D(b')) = Γ(Y, V)_c`
  letI : Algebra Γ(Y, V) Γ(Spec (CommRingCat.of B'), O') := lam.toAlgebra
  haveI : IsLocalization.Away c Γ(Spec (CommRingCat.of B'), O') :=
    isLocalization_appLE jY hV c b' hD hR hlam
  have hpow : Submonoid.powers c ≤ nonZeroDivisors Γ(Y, V) :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hc0
  haveI : IsDomain Γ(Spec (CommRingCat.of B'), O') :=
    IsLocalization.isDomain_of_le_nonZeroDivisors Γ(Spec (CommRingCat.of B'), O') hpow
  haveI : IsIntegrallyClosed Γ(Spec (CommRingCat.of B'), O') :=
    isIntegrallyClosed_of_isLocalization Γ(Spec (CommRingCat.of B'), O') _ hpow
  -- properties of `A₁ = Γ(Spec B, D(φ b')) = B_{φ b'}`
  haveI : IsReduced (Spec (CommRingCat.of B)) := isReduced_of_isOpenImmersion jX
  haveI : _root_.IsReduced Γ(Spec (CommRingCat.of B), O) := inferInstance
  have hξO : ξ ∈ O := by
    have : Spec.map (CommRingCat.ofHom (φ : B' →+* B)) ξ ∈ jY ⁻¹ᵁ Y.basicOpen c := by
      change jY (Spec.map (CommRingCat.ofHom (φ : B' →+* B)) ξ) ∈ Y.basicOpen c
      rw [← Scheme.Hom.comp_apply, ← hcomm, Scheme.Hom.comp_apply]; exact hzc
    rw [hD] at this
    exact this
  haveI : Nontrivial Γ(Spec (CommRingCat.of B), O) :=
    nontrivial_of_not_mem (φ b') ξ hξO Γ(Spec (CommRingCat.of B), O)
  -- the bridge
  set Γs : Set (B ≃ₐ[R₀] B) := {γ | ∃ e, IsAutOverMap f φ jX γ e}
  have hΓ : ∀ γ ∈ Γs, (γ : B →ₐ[R₀] B).comp φ = φ := fun γ ⟨e, he⟩ => he.1
  have htrB : ∀ t₁ t₂ : B →ₐ[R₀] Ω, t₁.comp φ = t₂.comp φ →
      ∃ γ ∈ Γs, t₁.comp (γ : B →ₐ[R₀] B) = t₂ := by
    intro t₁ t₂ h
    obtain ⟨γ, e, he, ht⟩ := htr t₁ t₂ h
    exact ⟨γ, ⟨e, he⟩, ht⟩
  obtain ⟨hψinj, hinv₁, s₀, hs₀, hjk₁⟩ :=
    SteinGaloisAlg.bridge φ b' ψ hψ Γs hΓ hint hker hcov htrB
  -- generic points of `Spec B` lie over generic points of `Spec B'`
  have hgen : ∀ P : Ideal B, IsMinimalPrime P → IsMinimalPrime (P.comap (φ : B' →+* B)) := by
    letI : Algebra B' B := (φ : B' →+* B).toAlgebra
    haveI : IsScalarTower R₀ B' B := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
    intro P hP
    refine SteinGaloisAlg.isMinimalPrime_comap (Ω := Ω)
      {g : B →+* B | ∃ γ ∈ Γs, g = (γ : B →+* B)} ⟨fun b => hint b⟩ ?_ hcov ?_ hker P hP
    · rintro g ⟨γ, hγ, rfl⟩
      exact congrArg AlgHom.toRingHom (hΓ γ hγ)
    · intro t₁ t₂ h
      obtain ⟨γ, hγ, ht⟩ := htrB t₁ t₂ (AlgHom.ext fun b => congrArg (fun g => g b) h)
      exact ⟨γ, ⟨γ, hγ, rfl⟩, congrArg AlgHom.toRingHom ht⟩
  -- restriction to `D(φ b')` is injective
  have hρinj : Function.Injective ρ := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact appLE_injective f (φ : B' →+* B) jX jY hcomm hgen hV c hc0 b' hD hrho a ha
  -- the Stein factorisation: finiteness and connected fibres
  haveI := hprop
  obtain ⟨hfin, hstein⟩ := stein_affine f hS hV
  letI : Algebra Γ(Y, V) Γ(X, U) := (f.app V).hom.toAlgebra
  haveI : Module.Finite Γ(Y, V) Γ(X, U) := hfin
  haveI : Finite (Γ(X, U) ≃ₐ[Γ(Y, V)] Γ(X, U)) := by
    refine SteinGaloisAlg.finite_algEquiv_of_forall_eq_zero (s₀.comp lam) fun a ha => ?_
    refine hρinj ?_
    rw [map_zero]
    refine hjk₁ (ρ a) fun t ht => ha (t.comp ρ) ?_
    change t.comp (ρ.comp (f.app V).hom) = _
    rw [hsq, ← RingHom.comp_assoc, ht]
  -- the group of automorphisms over `f`
  let secAlg : ∀ (e : X ≅ X) (he : e.hom ≫ f = f), Γ(X, U) ≃ₐ[Γ(Y, V)] Γ(X, U) :=
    fun e he => { secAut f V e he with commutes' := secAut_app f V e he }
  let G : Subgroup (Γ(X, U) ≃ₐ[Γ(Y, V)] Γ(X, U)) :=
    { carrier := {σ | ∃ (γ : B ≃ₐ[R₀] B) (e : X ≅ X) (h : IsAutOverMap f φ jX γ e),
        ∀ a, σ a = secAut f V e h.2.2 a}
      one_mem' := ⟨AlgEquiv.refl, Iso.refl X, isAutOverMap_refl f φ jX, fun a => by
        rw [secAut_apply, appLE_eq_id_of_eq (f ⁻¹ᵁ V) (Iso.refl X).hom rfl]; rfl⟩
      mul_mem' := by
        rintro σ₁ σ₂ ⟨γ₁, e₁, h₁, hσ₁⟩ ⟨γ₂, e₂, h₂, hσ₂⟩
        refine ⟨γ₂.trans γ₁, e₁ ≪≫ e₂, isAutOverMap_trans f φ jX h₁ h₂, fun a => ?_⟩
        rw [AlgEquiv.mul_apply, hσ₂, hσ₁, secAut_trans f V e₁ e₂ h₁.2.2 h₂.2.2]
      inv_mem' := by
        rintro σ ⟨γ, e, h, hσ⟩
        refine ⟨γ.symm, e.symm, isAutOverMap_symm f φ jX h, fun a => ?_⟩
        rw [secAut_symm f V e h.2.2]
        change σ.symm a = _
        rw [AlgEquiv.symm_apply_eq, hσ, RingEquiv.apply_symm_apply] }
  -- invariants
  have hfixρ : ∀ a : Γ(X, U), (∀ g : G, g • a = a) →
      ∀ g ∈ SteinGaloisAlg.locAuts (A₁ := Γ(Spec (CommRingCat.of B), O)) Γs, g (ρ a) = ρ a := by
    rintro a ha g ⟨γ, ⟨e, he⟩, hg⟩
    have hγφ : (γ : B →+* B) (φ b') = φ b' := congrArg (fun h : B' →ₐ[R₀] B => h b') he.1
    have hOγ : O ≤ Spec.map (CommRingCat.ofHom (γ : B →+* B)) ⁻¹ᵁ O := by
      intro p hp
      change p ∈ PrimeSpectrum.basicOpen ((γ : B →+* B) (φ b'))
      rw [hγφ]; exact hp
    have hg' : g = ((Spec.map (CommRingCat.ofHom (γ : B →+* B))).appLE O O hOγ).hom :=
      IsLocalization.ringHom_ext (Submonoid.powers (φ b')) (hg.trans (RingHom.ext fun r =>
        (specMap_appLE_algebraMap (γ : B →+* B) O O hOγ r).symm))
    have hcompat : ρ (secAut f V e he.2.2 a) =
        ((Spec.map (CommRingCat.ofHom (γ : B →+* B))).appLE O O hOγ).hom (ρ a) := by
      rw [secAut_apply]
      change (e.hom.appLE U U _ ≫ jX.appLE U O hrho) a =
        (jX.appLE U O hrho ≫ (Spec.map (CommRingCat.ofHom (γ : B →+* B))).appLE O O hOγ) a
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE,
        appLE_eq_of_eq he.2.1 _ _ _ _]
    have hfix : secAut f V e he.2.2 a = a := by
      have := ha ⟨secAlg e he.2.2, γ, e, he, fun _ => rfl⟩
      exact this
    rw [hg', ← hcompat, hfix]
  haveI : Algebra.IsInvariant Γ(Y, V) Γ(X, U) G := ⟨fun a ha => by
    obtain ⟨c₁, hc₁⟩ := hinv₁ (ρ a) (hfixρ a ha)
    obtain ⟨p, hpm, hp⟩ := (Algebra.IsIntegral.isIntegral a : IsIntegral Γ(Y, V) a)
    have hint₁ : IsIntegral Γ(Y, V) c₁ := by
      refine ⟨p, hpm, hψinj ?_⟩
      have h1 : ψ.comp (algebraMap Γ(Y, V) Γ(Spec (CommRingCat.of B'), O')) =
          ρ.comp (f.app V).hom := hsq.symm
      rw [map_zero, Polynomial.hom_eval₂, h1, hc₁, ← Polynomial.hom_eval₂]
      exact (congrArg ρ hp).trans (map_zero ρ)
    obtain ⟨y, hy⟩ := exists_eq_of_isIntegral_of_isLocalization (Submonoid.powers c) hpow c₁ hint₁
    refine ⟨y, hρinj ?_⟩
    change (ρ.comp (f.app V).hom) y = ρ a
    rw [hsq, RingHom.comp_apply]
    change ψ (algebraMap Γ(Y, V) _ y) = ρ a
    rw [hy, hc₁]⟩
  -- the primes of the two points lie over the same prime of `Γ(Y, V)`
  have hres : (f ∣_ V) ⟨x, hxU⟩ = (f ∣_ V) ⟨x', hx'U⟩ :=
    Subtype.ext (by rw [morphismRestrict_base_coe, morphismRestrict_base_coe]; exact hxx')
  have hunder : (U.toSpecΓ ⟨x, hxU⟩).asIdeal.under Γ(Y, V) =
      (U.toSpecΓ ⟨x', hx'U⟩).asIdeal.under Γ(Y, V) := by
    have h1 := comap_toSpecΓ f V ⟨x, hxU⟩
    have h2 := comap_toSpecΓ f V ⟨x', hx'U⟩
    rw [hres, ← h2] at h1
    exact congrArg PrimeSpectrum.asIdeal h1
  -- Bourbaki: transitivity of the finite group `G` on the primes over a prime of the invariants
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq Γ(Y, V) Γ(X, U) G
    (U.toSpecΓ ⟨x, hxU⟩).asIdeal (U.toSpecΓ ⟨x', hx'U⟩).asIdeal hunder
  obtain ⟨γ, e, he, hσ⟩ := g.2
  have he' := isAutOverMap_symm f φ jX he
  have hpt : U.toSpecΓ (e.symm.hom.resLE U U (preimage_eq_of_comp_eq f V e.symm.hom he'.2.2).ge
      ⟨x, hxU⟩) = U.toSpecΓ ⟨x', hx'U⟩ := by
    rw [toSpecΓ_secAut f V e.symm he'.2.2]
    refine PrimeSpectrum.ext (Ideal.ext fun r => ?_)
    change secAut f V e.symm he'.2.2 r ∈ (U.toSpecΓ ⟨x, hxU⟩).asIdeal ↔ _
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    change secAut f V e.symm he'.2.2 r ∈ _ ↔ (g⁻¹ : Γ(X, U) ≃ₐ[Γ(Y, V)] Γ(X, U)) r ∈ _
    rw [secAut_symm f V e he.2.2]
    have : (g⁻¹ : Γ(X, U) ≃ₐ[Γ(Y, V)] Γ(X, U)) r = (secAut f V e he.2.2).symm r := by
      change (g : Γ(X, U) ≃ₐ[Γ(Y, V)] Γ(X, U)).symm r = _
      rw [AlgEquiv.symm_apply_eq, hσ, RingEquiv.apply_symm_apply]
    rw [this]
  have hcc := hstein _ ⟨x', hx'U⟩ hpt
  refine ⟨γ.symm, e.symm, he', ?_⟩
  rw [Scheme.Hom.coe_resLE_apply] at hcc
  exact hcc

end SteinGaloisProof

end PrimeStrip

end Multiradial

end Iut
