/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.LocalCoverIndex
import Iut.Multiradial.PrimeStrip.LocalNFStage
import Iut.Reconstruction.Cusp.HemiSelfCommGen

/-!
# `PivCoreSelfComm` from the rel-isom-DGC over `p`-adic fields (MR9 wave 8 track A)

`PivCoreSelfComm D v` (`PrimeStrip/LocalCoreExtend.lean`) is the self-commensuration of `π₁(C_v)`
over `G_v`, `C_v = [(E_v ∖ {O}) / ±1]` the `K_v`-core of `X̲_v` ([AbsTopII] Cor. 3.3 (i)). Over
number fields the same statement is MR8's `HemiCore.hemi_selfComm`. Here it is **proved** from
MR7's `hDGCp` (the existence half of the rel-isom-DGC over the finite extensions of `ℚ_{p_v}`,
[LocAn] Thm A) and the condition `j(E_F) ∉ excJ` of IUT I Def. 3.1 (`hj`, the same explicit
hypothesis as in MR8's `DStarCore`/`AutCK`; `DStarCore.j_notMem_excJ` derives it from
`CanLift27ArithNonCMAlgClosed`, IUT I Def 3.1 (d) (`CKu_core`) and the proved ascent
`CoreAscent.isCoreOf_hemi_baseChange`):

* generic transport (any `K` of characteristic `0`): `kbarHemi_piConstX_core` (iut's `piConstX` of
  `C = [(E ∖ {O}) / ±1]` is curves-jacobian's `piConstC` under `genuinePi1HemiEquiv` and
  `kbarHemi`), `hemiPrK_genuinePi1HemiEtaleEquiv`, and **`selfComm_prCore_of_hemi`**:
  `SelfComm (hemiPrK E) → SelfComm (prCore E)`;
* **`selfComm_prCore`**: `SelfComm (prCore E)` for any `K` of characteristic `0` with slim `G_K`,
  from the rel-isom-DGC over the finite extensions of `K` and `j(E) ∉ excJ`
  (`HemiGen.hemi_selfCommG`, `Cusp/HemiSelfCommGen.lean`);
* `relIsomDGC_finite_of_padic`: over `K / ℚ_p` finite, `hDGCp` gives the rel-isom-DGC over every
  finite extension of `K`;
* at `v`: `j_Xv_notMem` (`j(E_v) = j(E_F)`), **`pivCoreSelfComm_of_hDGCp`**,
  **`pivAutExtends_of_hDGCp`**, and the field statement `FieldLiftEtAlg D v` without the input
  `PivAutExtends` (`fieldLiftEtAlg_of_autPreservesNFPoints_hj`, `..._hj_good`).
-/

open CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp Belyi Belyi.Anabelian
  Pi1.Orbifold AffOrbicurve Topology Iut.Anabelian Iut.Reconstruction
  Iut.Reconstruction.HemiGenuine Iut.Reconstruction.HemiGen Pi1.Profinite

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

/-! ### Transport to iut's genuine `π₁(C)` -/

section Transport

variable {K : Type} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]

/-- **iut's `piConstX` of `C = [(E ∖ {O}) / ±1]` is curves-jacobian's `piConstC`** under
`genuinePi1HemiEquiv` and `kbarHemi` (as `kbarHemi_piConstX` for `E ∖ {O}`). -/
theorem kbarHemi_piConstX_core (y : (coreOrb E).genuinePi1)
    (z : algebraicClosure K (Genuine.Ω E)) :
    kbarHemi E (piConstX (coreOrb E) y z) =
      piConstC (hemiData E) (genuinePi1HemiEquiv E y) (kbarHemi E z) := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  apply Subtype.ext
  rw [coe_kbarHemi]
  change hemiOmegaEquiv E
      ((CurvesJacobian.Cusp.galResConst (Genuine.xG E) (Genuine.galEquiv E h.1) z :
      algebraicClosure K (Genuine.Ω E)) : Genuine.Ω E) =
    hemiGalEquiv E h.1 (hemiOmegaEquiv E (z : Genuine.Ω E))
  rw [CurvesJacobian.Cusp.galResConst_apply, Genuine.galEquiv_apply]
  exact (hemiGalEquiv_apply' E h.1 z).symm

/-- `hemiPrK ∘ genuinePi1HemiEtaleEquiv` is `prCore` followed by the isomorphism
`Gal(k̄ / K) ≃* Gal(k̄' / K)` induced by `kbarHemi`. -/
theorem hemiPrK_genuinePi1HemiEtaleEquiv (y : (coreOrb E).genuinePi1) :
    hemiPrK E (genuinePi1HemiEtaleEquiv E y) = AlgEquiv.autCongr (kbarHemi E) (prCore E y) := by
  have h1 : (hemiData E).equivPi1 (genuinePi1HemiEtaleEquiv E y) = genuinePi1HemiEquiv E y :=
    (hemiData E).equivPi1.apply_symm_apply _
  refine AlgEquiv.ext fun w => ?_
  obtain ⟨z, rfl⟩ := (kbarHemi E).surjective w
  rw [hemiPrK_apply, h1, AlgEquiv.autCongr_apply, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
    AlgEquiv.symm_apply_apply, prCore_apply]
  exact (kbarHemi_piConstX_core E y z).symm

set_option maxHeartbeats 800000 in
-- `genuinePi1HemiEtaleEquiv` and `hemiPrK` unfold through the Galois models
/-- **Transport of the self-commensuration** from curves-jacobian's `Π_C` (over `Gal(k̄' / K)`,
`hemiPrK`) to iut's genuine `π₁(C)` (over `Gal(k̄ / K)`, `prCore`), along
`genuinePi1HemiEtaleEquiv` and `kbarHemi`. -/
theorem selfComm_prCore_of_hemi (h : HodgeTheater.ExtendAut.SelfComm (hemiPrK E)) :
    HodgeTheater.ExtendAut.SelfComm (prCore E) := by
  intro R _ _ _ _ f₁ f₂ hi₁ ho₁ hi₂ ho₂ g hg
  let F : (R →ₜ* (coreOrb E).genuinePi1) →
      (R →ₜ* etalePi1 (hemiData E).R (hemiData E).A (FFClosure (curveE E))) := fun f =>
    (ContinuousMonoidHom.toContinuousMonoidHom (genuinePi1HemiEtaleEquiv E)).comp f
  have hF : ∀ f : R →ₜ* (coreOrb E).genuinePi1, ∀ x,
      F f x = genuinePi1HemiEtaleEquiv E (f x) := fun _ _ => rfl
  have hinj : ∀ f : R →ₜ* (coreOrb E).genuinePi1, Function.Injective f →
      Function.Injective (F f) :=
    fun f hf x y hxy => hf ((genuinePi1HemiEtaleEquiv E).injective hxy)
  have hopen : ∀ f : R →ₜ* (coreOrb E).genuinePi1, IsOpen (Set.range f) →
      IsOpen (Set.range (F f)) := by
    intro f hf
    have hr : Set.range (F f) = genuinePi1HemiEtaleEquiv E '' Set.range f := by
      ext y
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨f x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
    rw [hr]
    exact (genuinePi1HemiEtaleEquiv E).toHomeomorph.isOpenMap _ hf
  obtain ⟨γ, hγ⟩ := h R (F f₁) (F f₂) (hinj f₁ hi₁) (hopen f₁ ho₁) (hinj f₂ hi₂) (hopen f₂ ho₂)
    (AlgEquiv.autCongr (kbarHemi E) g) (fun x => by
      rw [hF, hF, hemiPrK_genuinePi1HemiEtaleEquiv, hemiPrK_genuinePi1HemiEtaleEquiv, hg x]
      have e₁ := map_mul (AlgEquiv.autCongr (kbarHemi E)) (g * prCore E (f₁ x)) g⁻¹
      have e₂ := map_mul (AlgEquiv.autCongr (kbarHemi E)) g (prCore E (f₁ x))
      have e₃ := map_inv (AlgEquiv.autCongr (kbarHemi E)) g
      exact e₁.trans (congrArg₂ (· * ·) e₂ e₃))
  refine ⟨(genuinePi1HemiEtaleEquiv E).symm γ, fun x => (genuinePi1HemiEtaleEquiv E).injective ?_⟩
  have h' : genuinePi1HemiEtaleEquiv E (f₂ x) =
      γ * genuinePi1HemiEtaleEquiv E (f₁ x) * γ⁻¹ := hγ x
  rw [h', map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]

/-- **[AbsTopII] Cor. 3.3 (i) for `C = [(E ∖ {O}) / ±1]` over any `K` of characteristic `0` with
slim `G_K`**: iut's `π₁(C)` is self-commensurating over `Gal(k̄ / K)`. Inputs: the existence half
of the rel-isom-DGC over the finite extensions of `K`, and `j(E) ∉ excJ` (so that `C` is a
`K`-core; the statement can fail for exceptional `j`). -/
theorem selfComm_prCore (Ω' : Type) [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω']
    [Algebra.IsAlgebraic K Ω'] [CharZero Ω'] [IsSlimGk K Ω']
    (hDGC : ∀ (M : Type) [Field M] [CharZero M] [Algebra K M] [FiniteDimensional K M],
      RelIsomDGC.Exists M)
    (hj : ∀ c ∈ AffOrbicurve.excJ, E.j ≠ (c : K)) :
    HodgeTheater.ExtendAut.SelfComm (prCore E) :=
  selfComm_prCore_of_hemi E (hemi_selfCommG E Ω' hDGC hj)

end Transport

/-! ### The inputs at `v` -/

/-- `j ∉ excJ` is preserved by base change. -/
theorem j_notMem_excJ_of_map {F L : Type} [Field F] [Field L] (E₀ : WeierstrassCurve F)
    [E₀.IsElliptic] (φ : F →+* L) (E : WeierstrassCurve L) [E.IsElliptic] (hE : E = E₀.map φ)
    (hj : ∀ c ∈ AffOrbicurve.excJ, E₀.j ≠ (c : F)) :
    ∀ c ∈ AffOrbicurve.excJ, E.j ≠ (c : L) := by
  subst hE
  intro c hc h
  rw [WeierstrassCurve.map_j] at h
  exact hj c hc (φ.injective (h.trans (map_ratCast φ c).symm))

/-- **The rel-isom-DGC over the finite extensions of a `p`-adic field** from `hDGCp` (a finite
extension of a finite extension of `ℚ_p` is a finite extension of `ℚ_p`). -/
theorem relIsomDGC_finite_of_padic (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
    [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} p fun L _ _ ↦ RelIsomDGC.Exists L)
    (M : Type) [Field M] [CharZero M] [Algebra K M] [FiniteDimensional K M] :
    RelIsomDGC.Exists M := by
  letI : Algebra ℚ_[p] M := ((algebraMap K M).comp (algebraMap ℚ_[p] K)).toAlgebra
  haveI : IsScalarTower ℚ_[p] K M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional ℚ_[p] M := Module.Finite.trans K M
  exact hDGCp M

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **`j(E_v) ∉ excJ`**: `E_v = (E_F)_{K_v}` (`Xv_E`, `XKu_to_XK.E_eq`), so `j(E_v) = j(E_F)`. -/
theorem j_Xv_notMem (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) :
    ∀ c ∈ AffOrbicurve.excJ, (Xv D v).E.j ≠ (c : Kv D v) := by
  have hE : (Xv D v).E = D.E.map ((algebraMap D.Kt (Kv D v)).comp (algebraMap D.F D.Kt)) := by
    rw [Xv_E, D.orb.XKu_to_XK.E_eq, ← WeierstrassCurve.map_map]
    rfl
  exact j_notMem_excJ_of_map D.E _ (Xv D v).E hE hj

/-- **`PivCoreSelfComm D v` is a theorem** given `hDGCp` (the rel-isom-DGC over the finite
extensions of `ℚ_{p_v}`, MR7) and `j(E_F) ∉ excJ` (IUT I Def. 3.1; `DStarCore.j_notMem_excJ`):
`selfComm_prCore` over `K_v` (with `Ω' = \bar{K_v}`, `G_{K_v}` slim by `isSlimGk_padic`). -/
theorem pivCoreSelfComm_of_hDGCp
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} (pv D v) fun L _ _ ↦ RelIsomDGC.Exists L)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) : PivCoreSelfComm D v := by
  letI := padicAlg D v
  haveI : FiniteDimensional ℚ_[pv D v] (Kv D v) :=
    LocalConstruct.finite_padicAlgebra (p := pv D v) rfl
  haveI : CharZero (AlgebraicClosure (Kv D v)) :=
    charZero_of_injective_algebraMap (algebraMap (Kv D v) (AlgebraicClosure (Kv D v))).injective
  haveI := isSlimGk_padic (pv D v) (K := Kv D v) (AlgebraicClosure (Kv D v))
  exact selfComm_prCore (Xv D v).E (AlgebraicClosure (Kv D v))
    (relIsomDGC_finite_of_padic (pv D v) hDGCp) (j_Xv_notMem D v hj)

/-- **`PivAutExtends D v` is a theorem** given `hDGCp` and `j(E_F) ∉ excJ`
(`pivAutExtends_of_selfComm`, `pivCoreSelfComm_of_hDGCp`). -/
theorem pivAutExtends_of_hDGCp
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} (pv D v) fun L _ _ ↦ RelIsomDGC.Exists L)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) : PivAutExtends D v :=
  pivAutExtends_of_selfComm D v (pivCoreSelfComm_of_hDGCp D v hDGCp hj)

/-- **The field statement at `v` without the input `PivAutExtends`**
(`fieldLiftEtAlg_of_autPreservesNFPoints` with `pivAutExtends_of_hDGCp`). -/
theorem fieldLiftEtAlg_of_autPreservesNFPoints_hj (hΔ : DeltaCharacteristicEt D v)
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} (pv D v) fun L _ _ ↦ RelIsomDGC.Exists L)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F))
    (hA : AutPreservesNFPointsAt D v) (hB : LocalNFStageConjAt D v) : FieldLiftEtAlg D v :=
  fieldLiftEtAlg_of_autPreservesNFPoints D v hΔ (pivAutExtends_of_hDGCp D v hDGCp hj) hDGCp hA hB

/-- **At `v ∉ V^bad`**, without the input `PivAutExtends`. -/
theorem fieldLiftEtAlg_of_autPreservesNFPoints_hj_good (hv : v ∉ D.VBad)
    (hΔ : DeltaCharacteristic D v)
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} (pv D v) fun L _ _ ↦ RelIsomDGC.Exists L)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F))
    (hA : AutPreservesNFPointsAt D v) (hB : LocalNFStageConjAt D v) : FieldLiftEtAlg D v :=
  fieldLiftEtAlg_of_autPreservesNFPoints_good D v hv hΔ (pivAutExtends_of_hDGCp D v hDGCp hj)
    hDGCp hA hB

end AtV

end PrimeStrip

end Multiradial

end Iut
