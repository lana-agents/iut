/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Cusp.HemiArithGen
import Iut.Reconstruction.Cusp.CoverIsoDGCGen
import Iut.Reconstruction.Cusp.HemiSelfComm
import Iut.HodgeTheater.ExtendAut

/-!
# `Π_C` is self-commensurating over any `K` with slim `G_K` ([AbsTopII] Cor. 3.3 (i))

`Cusp/HemiSelfComm.lean` (`hemi_selfComm`) proves that `Π_C`, `C = [(E ∖ {O}) / ±1]` the
hemi-elliptic orbicurve of an elliptic curve `E` with `j(E) ∉ excJ`, is self-commensurating over
`G_K`, for `K` a **number field**, from the existence half of the rel-isom-DGC over number fields.
Here the same is proved over any field `K` of characteristic `0` with slim `G_K` (e.g. a finite
extension of `ℚ_p`), with the existence half of the rel-isom-DGC over the finite extensions of `K`
as input, along the same proof (`HemiArithGen`, `CoverIsoDGCGen` supply the generic forms of the
number-field statements it uses):

* `hemiPrK : Π_C →ₜ* Gal(k̄ / K)` (`k̄ ⊆ K(Ē)^alg`; `piConstC` of `hemiData E`), with
  `hemiPrK ∘ hemiPiXEmbG = hemiGkEquivG ∘ pr` (`hemiPrK_hemiPiXEmbG`);
* **`isSlim_hemiPiC`**: `Π_C` is slim (`Δ_C` is slim, `isSlim_ker_hemiPrCG`, and `G_K` is slim);
* `hemi_selfCommG_one`: two open injections `P ↪ Π_C` with images in `Π_X` and the same composite
  to `G_K` differ by an inner automorphism of `Π_C` (Lemma G over `K`,
  `exists_ringIso_of_openSubgroup_iso_gen`; the core property `hemiCore_eq_or_eq_neg_sections`,
  [CanLift] Prop. 2.7, which needs `j(E) ∉ excJ`; and `hemiInvG_conj`);
* **`hemi_selfCommG`**: `HodgeTheater.ExtendAut.SelfComm (hemiPrK E)`: two open injections
  `P ↪ Π_C` lying over `Gal(k̄ / K)` up to conjugation by some `g` differ by an inner automorphism
  of `Π_C` (the reduction to images in `Π_X` uses the slimness of `Π_C`).

**Input:** `hDGC : ∀ M / K finite, RelIsomDGC.Exists M` and `j(E) ∉ excJ`. For `K / ℚ_p` finite,
`hDGC` follows from MR7's `hDGCp` (`PrimeStrip/LocalCoreSelfComm.lean`).
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale Pi1.Orbifold AffOrbicurve
  PreGaloisCategory Topology Belyi Belyi.Anabelian CurvesJacobian CurvesJacobian.Cusp
  WeierstrassCurve.Affine.CoordinateRing Iut.Reconstruction.HemiCore Pi1.Profinite

noncomputable section

namespace Iut.Reconstruction.HemiGen

/-- The Krull topology on `Gal(k̄ / K)` is Hausdorff. -/
instance t2Space_constGal {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] :
    T2Space (ConstField₂ K Ω ≃ₐ[K] ConstField₂ K Ω) := krullTopology_t2

/-- `[−1]` on `Γ(E ∖ {O})` from `HemiCoreRing` is `hemiNegSections` (as `negSections_eq`, for any
`K` of characteristic `0`). -/
theorem negSections_eqG {K : Type} [Field K] [CharZero K] (E : WeierstrassCurve K)
    [E.IsElliptic] :
    ((sectionsXEAlgEquiv E).trans ((negCoordAlgEquiv E).trans (sectionsXEAlgEquiv E).symm)) =
      hemiNegSections E := by
  rw [negCoordAlgEquiv_eq_negY]
  rfl

section Proj

variable {K : Type} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]

/-- **`Π_C → Gal(k̄ / K)`**, `k̄ ⊆ K(Ē)^alg` the algebraic closure of `K`: `piConstC` on
`Π_C ≃ₜ* H ⧸ ⟨⟨S⟩⟩`. -/
def hemiPrK : etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E)) →ₜ*
    (ConstField₂ K (FFClosure (curveE E)) ≃ₐ[K] ConstField₂ K (FFClosure (curveE E))) where
  toMonoidHom := (piConstC (hemiData E)).comp (hemiData E).equivPi1.toMulEquiv.toMonoidHom
  continuous_toFun := (continuous_piConst (hemiData E).H (hemiData E).S (hemiData E).isClosed_H
      fun _ hs => galResConst_S (hemiData E) hs).comp (hemiData E).equivPi1.continuous

lemma hemiPrK_apply (τ : etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E))) :
    hemiPrK E τ = piConstC (hemiData E) ((hemiData E).equivPi1 τ) := rfl

end Proj

section Main

variable {K : Type} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]
  (Ω' : Type) [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] [Algebra.IsAlgebraic K Ω']
  [CharZero Ω'] [IsSlimGk K Ω']

/-- `hemiPrK` is `hemiPrCG` followed by `hemiGkEquivG : G_K ≃ₜ* Gal(k̄ / K)`. -/
lemma hemiPrK_eq (τ : etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E))) :
    hemiPrK E τ = hemiGkEquivG E Ω' (hemiPrCG E Ω' τ) :=
  (hemiGkEquivG_hemiPrCG E Ω' τ).symm

/-- `hemiPrK ∘ hemiPiXEmbG = hemiGkEquivG ∘ pr`. -/
lemma hemiPrK_hemiPiXEmbG (γ : (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).Pi) :
    hemiPrK E (hemiPiXEmbG E Ω' γ) =
      hemiGkEquivG E Ω' ((arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).pr γ) := by
  rw [hemiPrK_eq E Ω', hemiPrCG_hemiPiXEmbG]

/-- `hemiPrCG : Π_C → G_K` is surjective. -/
lemma hemiPrCG_surjective : Function.Surjective (hemiPrCG E Ω') := fun g => by
  obtain ⟨γ, hγ⟩ := (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).pr_surjective g
  exact ⟨hemiPiXEmbG E Ω' γ, (hemiPrCG_hemiPiXEmbG E Ω' γ).trans hγ⟩

include Ω' in
/-- **`Π_C` is slim**: `Δ_C = ker hemiPrCG` is slim (`isSlim_ker_hemiPrCG`) and so is `G_K`. -/
theorem isSlim_hemiPiC :
    IsSlim (etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E))) := by
  intro U z hz
  have hG := (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).slim_G
  have hp : IsOpen (Set.range (hemiPrCG E Ω')) := by
    rw [(hemiPrCG_surjective E Ω').range_eq]
    exact isOpen_univ
  have h1 : hemiPrCG E Ω' z = 1 := eq_one_of_commute_open₄ hG (hemiPrCG E Ω') hp U.isOpen
    (fun u hu => by rw [← map_mul, ← map_mul, hz u hu])
  have hΔU : IsOpen (((U : Subgroup _).subgroupOf (hemiPrCG E Ω').toMonoidHom.ker :
      Subgroup (hemiPrCG E Ω').toMonoidHom.ker) : Set (hemiPrCG E Ω').toMonoidHom.ker) :=
    U.isOpen.preimage continuous_subtype_val
  have := isSlim_ker_hemiPrCG E Ω' ⟨_, hΔU⟩ ⟨z, h1⟩ (by
    rintro ⟨u, hu⟩ hu'
    exact Subtype.ext (hz u hu'))
  exact congrArg Subtype.val this

set_option maxHeartbeats 1600000 in
-- the subgroups `Q_i` of `Π_X = (arithmeticExt …).Pi` are unified with subgroups of `π₁ᵉᵗ(…)`
/-- **`hemi_selfComm_one` over `K`**: two open injections `P ↪ Π_C` with images in `Π_X` and the
same composite to `G_K` differ by an inner automorphism of `Π_C`. -/
theorem hemi_selfCommG_one
    (hDGC : ∀ (M : Type) [Field M] [CharZero M] [Algebra K M] [FiniteDimensional K M],
      RelIsomDGC.Exists M)
    (hj : ∀ c ∈ AffOrbicurve.excJ, E.j ≠ (c : K))
    (P : Type) [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P]
    (f₁ f₂ : P →ₜ* etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E)))
    (hi₁ : Function.Injective f₁) (ho₁ : IsOpen (Set.range f₁))
    (hi₂ : Function.Injective f₂) (ho₂ : IsOpen (Set.range f₂))
    (hr₁ : Set.range f₁ ⊆ Set.range (hemiPiXEmbG E Ω'))
    (hr₂ : Set.range f₂ ⊆ Set.range (hemiPiXEmbG E Ω'))
    (hg : ∀ x, hemiPrCG E Ω' (f₂ x) = hemiPrCG E Ω' (f₁ x)) :
    ∃ γ : etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E)),
      ∀ x, f₂ x = γ * f₁ x * γ⁻¹ := by
  have he := (hemi_arith_orbiEmbG E Ω').1
  obtain ⟨θ₁, hθ₁⟩ := exists_equiv_comap (hemiPiXEmbG E Ω') he f₁ hi₁ hr₁
  obtain ⟨θ₂, hθ₂⟩ := exists_equiv_comap (hemiPiXEmbG E Ω') he f₂ hi₂ hr₂
  let Q₁ : OpenSubgroup (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).Pi :=
    ⟨f₁.toMonoidHom.range.comap (hemiPiXEmbG E Ω').toMonoidHom,
      ho₁.preimage (hemiPiXEmbG E Ω').continuous⟩
  let Q₂ : OpenSubgroup (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).Pi :=
    ⟨f₂.toMonoidHom.range.comap (hemiPiXEmbG E Ω').toMonoidHom,
      ho₂.preimage (hemiPiXEmbG E Ω').continuous⟩
  let ψ : (Q₁ : Subgroup (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).Pi) ≃ₜ*
      (Q₂ : Subgroup (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).Pi) :=
    θ₁.symm.trans θ₂
  have hψe : ∀ p, (ψ (θ₁ p) : (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).Pi) =
      θ₂ p := fun p => by
    change ((θ₂ (θ₁.symm (θ₁ p)) : _) : (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).Pi) =
      θ₂ p
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hψ : ∀ q, projGk Ω' (hypCurveX E) (compl_XE_nonempty E) (ψ q).1 =
      projGk Ω' (hypCurveX E) (compl_XE_nonempty E) q.1 := fun q => by
    obtain ⟨p, rfl⟩ := θ₁.surjective q
    rw [hψe]
    have h₁ := hemiPrCG_hemiPiXEmbG E Ω' (θ₁ p : _)
    have h₂ := hemiPrCG_hemiPiXEmbG E Ω' (θ₂ p : _)
    rw [hθ₁] at h₁
    rw [hθ₂] at h₂
    exact h₂.symm.trans ((hg p).trans h₁)
  obtain ⟨B₁, B₂, r₁, r₂, Eiso, hd₁, hd₂, hfe₁, hfe₂, hK, H⟩ :=
    exists_ringIso_of_openSubgroup_iso_gen (C := hypCurveX E) (hc := compl_XE_nonempty E)
      (Ω := Ω') hDGC Q₁ Q₂ ψ hψ
  -- the two maps `Γ(E ∖ {O}) → B₁`
  letI : Algebra K B₁ :=
    ((r₁.hom).comp (algebraMap K Γ((hypCurveX E).Xbar, (hypCurveX E).U))).toAlgebra
  have hK' : ∀ c : K, (r₂ ≫ Eiso.hom).hom (algebraMap K Γ((hypCurveX E).Xbar, (hypCurveX E).U) c) =
      algebraMap K B₁ c := fun c => by
    have h := congrArg (fun φ : CommRingCat.of K ⟶ B₁ => φ.hom c) hK
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h
    exact h
  let a : Γ((hypCurveX E).Xbar, (hypCurveX E).U) →ₐ[K] B₁ :=
    { r₁.hom with commutes' := fun _ => rfl }
  let b : Γ((hypCurveX E).Xbar, (hypCurveX E).U) →ₐ[K] B₁ :=
    { (r₂ ≫ Eiso.hom).hom with commutes' := hK' }
  have ha : IsFiniteEtale (Spec.map (CommRingCat.ofHom a.toRingHom)) := hfe₁
  have hb : IsFiniteEtale (Spec.map (CommRingCat.ofHom b.toRingHom)) := by
    change IsFiniteEtale (Spec.map (r₂ ≫ Eiso.hom))
    rw [Spec.map_comp]
    haveI := hfe₂
    haveI : IsFiniteEtale (Spec.map Eiso.hom) :=
      MorphismProperty.of_isIso @IsFiniteEtale (Spec.map Eiso.hom)
    infer_instance
  -- the conclusion from a map `φ` induced by `Spec ρ`
  have key : ∀ ρ : Γ(curveE E, XE E) ⟶ Γ(curveE E, XE E),
      (CommRingCat.ofHom b.toRingHom = ρ ≫ r₁) →
      ∀ φ : (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).Pi →
          (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).Pi,
        IsConjInduced (Spec.map ρ) φ → ∃ δ, ∀ p : P,
          (θ₂ p : (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).Pi) =
            δ * φ (θ₁ p) * δ⁻¹ := by
    intro ρ hρ φ hφ
    obtain ⟨δ, hδ⟩ := H ρ hρ.symm φ hφ
    exact ⟨δ, fun p => (hψe p).symm.trans (hδ (θ₁ p))⟩
  haveI : IsDomain B₁ := hd₁
  rcases hemiCore_eq_or_eq_neg_sections E hj a b ha hb with hab | hab
  · -- `F ≫ p₂ = p₁`: the isomorphism is inner in `Π_X`
    have hρ : CommRingCat.ofHom b.toRingHom = 𝟙 _ ≫ r₁ := by
      rw [Category.id_comp, hab]
      rfl
    have hid : IsConjInduced (Spec.map (𝟙 Γ(curveE E, XE E)))
        (autContinuousMulEquivOfIso
          (Iso.refl (fiber (basePoint Ω' (hypCurveX E) (compl_XE_nonempty E) ≫
            baseChangeSpec K Ω' Γ((hypCurveX E).Xbar, (hypCurveX E).U))))) :=
      (isConjInduced_id_autIso _).congr_hom (Spec.map_id _).symm
    obtain ⟨δ, hδ⟩ := key (𝟙 _) hρ _ hid
    refine ⟨hemiPiXEmbG E Ω' δ, fun p => ?_⟩
    have h := congrArg (hemiPiXEmbG E Ω') (hδ p)
    rw [hθ₂, map_mul, map_mul, map_inv] at h
    rw [h]
    congr 2
    exact (congrArg (hemiPiXEmbG E Ω') (autContinuousMulEquivOfIso_refl_apply₅ _)).trans (hθ₁ p)
  · -- `F ≫ p₂ = p₁ ≫ [−1]`: conjugation by an element of `Π_C ∖ Π_X`
    have hν := negSections_eqG E
    let ν : Γ(curveE E, XE E) ⟶ Γ(curveE E, XE E) :=
      CommRingCat.ofHom (hemiNegSections E).toRingEquiv.toRingHom
    have hρ : CommRingCat.ofHom b.toRingHom = ν ≫ r₁ := by
      rw [hab, hν]
      rfl
    obtain ⟨c⟩ : Nonempty (fiber ((basePoint Ω' (hypCurveX E) (compl_XE_nonempty E) ≫
        baseChangeSpec K Ω' Γ((hypCurveX E).Xbar, (hypCurveX E).U)) ≫ Spec.map ν) ≅
        fiber (basePoint Ω' (hypCurveX E) (compl_XE_nonempty E) ≫
        baseChangeSpec K Ω' Γ((hypCurveX E).Xbar, (hypCurveX E).U))) :=
      PreGaloisCategory.nonempty_iso_of_fiberFunctor _ _
    let φ := fun σ => autContinuousMulEquivOfIso c (fundamentalGroupMap (Spec.map ν) rfl σ)
    have hφ : IsConjInduced (Spec.map ν) φ := ⟨c, fun _ => rfl⟩
    obtain ⟨δ, hδ⟩ := key ν hρ φ hφ
    obtain ⟨τ, -, hτ⟩ := hemiInvG_conj E Ω' hφ
    refine ⟨hemiPiXEmbG E Ω' δ * τ, fun p => ?_⟩
    have h := congrArg (hemiPiXEmbG E Ω') (hδ p)
    rw [hθ₂, map_mul, map_mul, map_inv] at h
    have h' : hemiPiXEmbG E Ω' (φ (θ₁ p).1) = τ * f₁ p * τ⁻¹ := by
      rw [hτ, hθ₁]
    rw [h, h', mul_inv_rev]
    group

set_option maxHeartbeats 1600000 in
-- unifying the twisted maps with `hemi_selfCommG_one` unfolds `hemiPrK` and `hemiPiXEmbG`
include Ω' in
/-- **[AbsTopII] Cor. 3.3 (i) over `K`, the core property of `Π_C`**: `Π_C` is
self-commensurating over `Gal(k̄ / K)` — every two open injections `R ↪ Π_C` of a compact group
lying over `Gal(k̄ / K)` up to conjugation by some `g` differ by an inner automorphism of `Π_C`.
Inputs: the existence half of the rel-isom-DGC over the finite extensions of `K` and
`j(E) ∉ excJ`. -/
theorem hemi_selfCommG
    (hDGC : ∀ (M : Type) [Field M] [CharZero M] [Algebra K M] [FiniteDimensional K M],
      RelIsomDGC.Exists M)
    (hj : ∀ c ∈ AffOrbicurve.excJ, E.j ≠ (c : K)) :
    HodgeTheater.ExtendAut.SelfComm (hemiPrK E) := by
  intro R _ _ _ _ f₁ f₂ hi₁ ho₁ hi₂ ho₂ g hg
  have hslim := isSlim_hemiPiC E Ω'
  have hO : IsOpen (((hemiPiXEmbG E Ω').toMonoidHom.range :
      Subgroup (etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E)))) :
      Set (etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E)))) := by
    rw [MonoidHom.coe_range]
    exact (hemi_arith_orbiEmbG E Ω').1.isOpen_range
  -- a lift `t ∈ Π_X` of `g`
  obtain ⟨s, hs⟩ := (arithmeticExt Ω' (hypCurveX E) (compl_XE_nonempty E)).pr_surjective
    ((hemiGkEquivG E Ω').symm g)
  set t := hemiPiXEmbG E Ω' s with ht_def
  have ht : hemiPrK E t = g := by
    rw [ht_def, hemiPrK_hemiPiXEmbG, hs, ContinuousMulEquiv.apply_symm_apply]
  -- the open subgroup `P'` of `R` mapped into `Π_X` by `f₁` and `f₂`
  let P' : Subgroup R :=
    (hemiPiXEmbG E Ω').toMonoidHom.range.comap
        (f₁ : R →* etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E))) ⊓
      (hemiPiXEmbG E Ω').toMonoidHom.range.comap
        (f₂ : R →* etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E)))
  have hP' : IsOpen (P' : Set R) := (hO.preimage f₁.continuous).inter (hO.preimage f₂.continuous)
  haveI : CompactSpace P' :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_of_isOpen _ hP').isCompact
  let ι : P' →ₜ* R := ⟨P'.subtype, continuous_subtype_val⟩
  have hr : ∀ f : R →ₜ* etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E)),
      Set.range (f.comp ι) = ((P'.map (f : R →* etalePi1 (hemiData E).R (hemiData E).A
        (FFClosure (curveE E))) : Subgroup _) : Set _) := by
    intro f
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  -- the twist by `t⁻¹`
  let c : etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E)) →ₜ*
      etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E)) :=
    { toFun := fun y => t⁻¹ * y * t
      map_one' := by group
      map_mul' := fun y z => by group
      continuous_toFun := by fun_prop }
  have hc_inj : Function.Injective c := fun y z h => by
    have h' : t⁻¹ * y * t = t⁻¹ * z * t := h
    simpa using h'
  have hc_open : IsOpenMap (fun y : etalePi1 (hemiData E).R (hemiData E).A
      (FFClosure (curveE E)) => t⁻¹ * y * t) :=
    (Homeomorph.mulRight t).isOpenMap.comp (Homeomorph.mulLeft t⁻¹).isOpenMap
  let f₁' := f₁.comp ι
  let f₂' := c.comp (f₂.comp ι)
  have ho₁' : IsOpen (Set.range f₁') := by
    rw [hr f₁]
    exact isOpen_map_of_isOpen_range f₁ ho₁ hP'
  have ho₂' : IsOpen (Set.range f₂') := by
    have hrange : Set.range f₂' = (fun y => t⁻¹ * y * t) '' Set.range (f₂.comp ι) :=
      Set.range_comp (fun y => t⁻¹ * y * t) (f₂.comp ι)
    rw [hrange, hr f₂]
    exact hc_open _ (isOpen_map_of_isOpen_range f₂ ho₂ hP')
  have hr₁' : Set.range f₁' ⊆ Set.range (hemiPiXEmbG E Ω') := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := x.2.1
    exact ⟨w, hw⟩
  have hr₂' : Set.range f₂' ⊆ Set.range (hemiPiXEmbG E Ω') := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨w, hw⟩ := x.2.2
    have hw' : hemiPiXEmbG E Ω' w = f₂ x := hw
    refine ⟨s⁻¹ * w * s, ?_⟩
    change hemiPiXEmbG E Ω' (s⁻¹ * w * s) = t⁻¹ * f₂ x * t
    rw [map_mul, map_mul, map_inv, hw']
  have hpr : ∀ x, hemiPrCG E Ω' (f₂' x) = hemiPrCG E Ω' (f₁' x) := fun x => by
    apply (hemiGkEquivG E Ω').injective
    rw [← hemiPrK_eq E Ω', ← hemiPrK_eq E Ω']
    change hemiPrK E (t⁻¹ * f₂ x * t) = hemiPrK E (f₁ x)
    rw [map_mul (hemiPrK E) (t⁻¹ * f₂ x) t, map_mul (hemiPrK E) t⁻¹ (f₂ x),
      map_inv (hemiPrK E) t, ht, hg x]
    group
  obtain ⟨γ, hγ⟩ := hemi_selfCommG_one E Ω' hDGC hj P' f₁' f₂' (hi₁.comp Subtype.val_injective)
    ho₁' (hc_inj.comp (hi₂.comp Subtype.val_injective)) ho₂' hr₁' hr₂' hpr
  have hagree : ∀ u ∈ P', f₂ u = t * γ * f₁ u * (t * γ)⁻¹ := fun u hu => by
    have h := hγ ⟨u, hu⟩
    change t⁻¹ * f₂ u * t = γ * f₁ u * γ⁻¹ at h
    calc f₂ u = t * (t⁻¹ * f₂ u * t) * t⁻¹ := by group
      _ = t * γ * f₁ u * (t * γ)⁻¹ := by rw [h]; group
  let cf : R →ₜ* etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E)) :=
    ⟨(MulAut.conj (t * γ)).toMonoidHom.comp
        (f₁ : R →* etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E))),
      (continuous_const.mul f₁.continuous).mul continuous_const⟩
  exact ⟨t * γ, fun x => eq_of_eqOn_open₄ hslim f₂ cf ho₂ hP' hagree x⟩

end Main

end Iut.Reconstruction.HemiGen
