/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.ThetaCover
import Iut.EtaleTheta.ThetaClassPull

/-!
# [EtTh] Prop 1.3 for the pulled-back theta class: vanishing on `Kθ` of the cover (WP-B0c)

Setting of `ThetaClassTransport.lean` / `ThetaClassPull.lean`: `X̲ → X = E ∖ {O}` (`hgp`),
`C • E = E'`, `ι : Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}`.

* **`iota_mem_thetaKernelTemp`**: `ι` maps `Ker(Π^tp_X̲ ↠ (Π^tp_X̲)^Θ)` (computed through `X`,
  `coverThetaKernelTemp`, [EtTh] l.2318–2335) into MR14's `Kθ = Ker(Δ^tp_{X'} ↠ Δ_{X'}^Θ)`
  (`thetaKernelTemp`). Proved: an element `γ` of the left side has a lift
  `τ ∈ [[Δ_X, Δ_X], Δ_X]` of its image in `Π_X` (`map_thetaKernel_deltaHToPi`); `γ` acts on étale
  fibres by `τ` (`actsBy_of_lift` after the cover map), so `ι(γ)` acts by `φ τ φ⁻¹`
  (`ActsBy.tempPiEquiv`, `φ = omegaEquiv`) and has image `φ τ φ⁻¹` in `Π_{X'}`
  (`tempToPi_eq_of_actsBy`); conjugation by the `K`-isomorphism `φ` maps `Δ_X` (automorphisms
  fixing the algebraic elements) into `Δ_{X'}` (`deltaConj`), hence `[[Δ, Δ], Δ]` into
  `[[Δ, Δ], Δ]` (`map_thetaKernel_le`).
* **`evalTriv_thetaClassPull_eq_one`, `repCocycle_thetaClassPull_eq_one`**: the class
  `thetaClassPull` (MR14's class of the chosen system, pulled back to `P`) vanishes at every
  `k ∈ P ∩ coverThetaKernelTemp`, for every representative cocycle. From
  `iota_mem_thetaKernelTemp` and [EtTh] Prop 1.3 for MR14's class (`thetaSys_kerTheta`: the last
  conjunct of `exists_thetaClassTemp_thetaKernel`, proved in MR14 for the chosen system), via
  `ContH1.evalTriv_map`. This is the hypothesis `hx13` of `etThCor219Cyc_of`, for the class
  `thetaClassPull` (no further hypothesis beyond `ThetaYddCompat`, which `thetaClassPull` needs
  to exist at all).
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp Iut.EtaleTheta.Env
  Iut.Reconstruction.HemiGenuine

/-! ### `Δ → Δ_U` -/

section DeltaPi

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (D : GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]

/-- `Δ → Δ_U ⊆ Π_U` is the quotient map on `Δ ⊆ H` (by definition). -/
lemma subtype_deltaHToPi (z : deltaH D) :
    (deltaPi D).subtype (deltaHToPi D z) = ((z : D.H) : Pi D) := rfl

end DeltaPi

/-! ### `ι(Kθ of the cover) ⊆ Kθ` -/

section Ker

variable {K : Type u} [Field K] [CharZero K] {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} {E' : WeierstrassCurve K} [E'.IsElliptic] (hC : C • E = E')
  (O : ValuationSubring K) {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

include hgp in
/-- `H_X̲ ≤ H_X` for the cover. -/
lemma cover_H_le : (galoisData E ℓ M false).H ≤ (dataXG E).H := Subgroup.comap_mono hgp

include hgp in
/-- `H_{L, X̲} ≤ H_{L, X}` for the cover. -/
lemma cover_HL_le : (galoisData E ℓ M false).HL ≤ (dataXG E).HL := Subgroup.comap_mono hgp

/-- **Conjugation by `omegaEquiv` maps `Δ_X` into `Δ_{X'}`** (`Δ` = the elements of `H` fixing
the algebraic elements; `φ` is a `K`-isomorphism, so it preserves them). -/
def deltaConj : deltaH (dataXG E) →* deltaH (dataX E') where
  toFun y := ⟨⟨galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
      ((y : (dataXG E).H) : Ω E ≃ₐ[K₀ K (xG E)] Ω E),
      (mem_HL_iff hC _).1 (y : (dataXG E).H).2⟩, by
    refine mem_deltaH_iff.2 fun x hx => ?_
    rw [galConjMul_apply]
    have hx' : IsAlgebraic K ((omegaEquiv hC).symm x) :=
      hx.algHom (omegaEquiv hC).symm.toAlgHom
    change omegaEquiv hC (((y : (dataXG E).H) : Ω E ≃ₐ[K₀ K (xG E)] Ω E)
      ((omegaEquiv hC).symm x)) = x
    rw [mem_deltaH_iff.1 y.2 _ hx']
    exact (omegaEquiv hC).apply_symm_apply x⟩
  map_one' := Subtype.ext (Subtype.ext (map_one (galConjMul (omegaEquiv hC).toRingEquiv
    (rangeIff hC))))
  map_mul' a b := Subtype.ext (Subtype.ext (map_mul (galConjMul (omegaEquiv hC).toRingEquiv
    (rangeIff hC)) ((a : (dataXG E).H) : Ω E ≃ₐ[K₀ K (xG E)] Ω E)
    ((b : (dataXG E).H) : Ω E ≃ₐ[K₀ K (xG E)] Ω E)))

/-- **`ι` maps `Ker(Π^tp_X̲ ↠ (Π^tp_X̲)^Θ)` into MR14's `Kθ`** (proved; see the module doc). -/
theorem iota_mem_thetaKernelTemp (γ : TempPi (galoisData E ℓ M false) O V hV)
    (hγ : γ ∈ coverThetaKernelTemp (cover_H_le hgp) (cover_HL_le hgp) O V hV) :
    iota hgp hC O hV γ ∈ thetaKernelTemp (dataX E') O (valX hC (V := V))
      (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) := by
  obtain ⟨x, hx, hxe⟩ := hγ
  rw [← map_thetaKernel_deltaHToPi] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  -- the image of `γ` in `Π_X` through the cover map of tempered groups
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (tempToPi _ O V hV γ)
  have h0 := actsBy_of_lift (galoisData E ℓ M false) O V hV γ σ hσ σ.2
  letI := coverAlgebra E hgp
  haveI : IsScalarTower K (dataXG E).R (galoisData E ℓ M false).R :=
    IsScalarTower.of_algebraMap_eq fun c => ((coverAlg E hgp).commutes c).symm
  haveI : IsScalarTower (dataXG E).R (galoisData E ℓ M false).R (Ω E) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := subsingleton_A_of_le (dataX E') le_rfl
  have h1 := h0.temperedPi1Map (coverOrbMap E hgp)
  have hσ' : tempToPi (dataXG E) O V hV (coverTempMap E hgp O hV γ) =
      ((⟨_, cover_H_le hgp σ.2⟩ : (dataXG E).H) : Pi (dataXG E)) :=
    tempToPi_eq_of_actsBy (dataXG E) O V hV _ _ (cover_H_le hgp σ.2) h1
  -- `τ := y` is a lift of the same element of `Π_X`
  have hτ : (((y : deltaH (dataXG E)) : (dataXG E).H) : Pi (dataXG E)) =
      tempToPi (dataXG E) O V hV (coverTempMap E hgp O hV γ) := by
    rw [hσ']
    refine hxe.trans ?_
    rw [MonoidHom.comp_apply, ← hσ]
    rfl
  have h2 := actsBy_of_lift (dataXG E) O V hV (coverTempMap E hgp O hV γ) _ hτ
    ((y : deltaH (dataXG E)) : (dataXG E).H).2
  have h3 := h2.tempPiEquiv (dataXG E) (dataX E') (omegaEquiv hC)
    (map_mem_A₀ (omegaEquiv hC).toAlgHom (omegaEquiv_xG_mem hC))
    (map_mem_A₀ (omegaEquiv hC).symm.toAlgHom (omegaEquiv_symm_mem hC)) (mem_L_iff hC) O
    (mem_valX hC) hV
  have h4 := tempToPi_eq_of_actsBy (dataX E') O _ _ (iota hgp hC O hV γ)
    ((deltaConj hC y : deltaH (dataX E')) : (dataX E').H)
    ((deltaConj hC y : deltaH (dataX E')) : (dataX E').H).2 h3
  rw [thetaKernelTemp, Subgroup.mem_comap, h4, ← subtype_deltaHToPi]
  exact Subgroup.mem_map_of_mem _ ((map_thetaKernel_deltaHToPi (dataX E')).le
    (Subgroup.mem_map_of_mem _ (map_thetaKernel_le (deltaConj hC) (Subgroup.mem_map_of_mem _ hy))))

end Ker

/-! ### Evaluating the pulled-back class at an element acting trivially -/

section Eval

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} {t : TateCurvesTheta.TateParameter K} [t.tateCurve.IsElliptic]
  (hC : C • E = t.tateCurve)
  (O : ValuationSubring K) {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)
  (T : TemperedFundamentalGroups.TateObject.Data O (dataX t.tateCurve).R)
  {L : ℕ → IntermediateField (K₀ K (coordT (xN t.tateCurve))) (FFClosure (curveE t.tateCurve))}
  {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (FFClosure (curveE t.tateCurve) ≃ₐ[K₀ K
    (coordT (xN t.tateCurve))] FFClosure (curveE t.tateCurve)))}
  [∀ j, Fact ((hemiData t.tateCurve).L ≤ L j)]
  [∀ j, Algebra.Etale (dataX t.tateCurve).R
    (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)).R]
  (η : ∀ j, units (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)))
  (hC1 : LevelsDominated (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL)
  (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
  (h1 : ∀ γ ∈ P, iota hgp hC O hV γ ∈
    piYddotX (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL)
  (N : ℕ) [NeZero N]

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- `classOfIotaP` at an element acting trivially: `muMap` of MR14's class at `ι(k)`
(`ContH1.evalTriv_map`; by definition). -/
theorem evalTriv_classOfIotaP (k : P) (hk : ∀ ζ : Mu N (Ω E), k • ζ = ζ)
    (hk' : ∀ ζ : Mu N (FFClosure (curveE t.tateCurve)), iotaP hgp hC O hV T P h1 k • ζ = ζ) :
    ContH1.evalTriv k hk (classOfIotaP hgp hC O hV T η hC1 P h1 N) =
      muMap hC N (ContH1.evalTriv (iotaP hgp hC O hV T P h1 k) hk' (thetaClassTemp η hC1 N)) :=
  ContH1.evalTriv_map _ _ _ _ _ k hk hk' _

end Eval

/-! ### The pulled-back class vanishes on `P ∩ Kθ` -/

section Prop13

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)
  (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
  (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (N : ℕ) [NeZero N]

omit [CompleteSpace K] [IsUltrametricDist K] in
include hC in
/-- Elements of `P` in `Kθ` of the cover act trivially on `μ_N(Ω(E))` (through `ι` and
`muMap_iota_smul`). -/
lemma smul_mu_of_mem_coverThetaKernelTemp (k : P)
    (hk : (k : TempPi (galoisData E ℓ M false) O V hV) ∈
      coverThetaKernelTemp (cover_H_le hgp) (cover_HL_le hgp) O V hV)
    (ζ : Mu N (Ω E)) : k • ζ = ζ := by
  have hι := iota_mem_thetaKernelTemp hgp hC O hV _ hk
  obtain ⟨ζ', rfl⟩ := (muMap hC N).surjective ζ
  change (k : TempPi (galoisData E ℓ M false) O V hV) • muMap hC N ζ' = muMap hC N ζ'
  rw [← muMap_iota_smul hgp hC O hV N]
  congr 1
  change tempToPi (dataX t.tateCurve) O (valX hC (V := V))
    (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) (iota hgp hC O hV k) • ζ' = ζ'
  exact deltaPi_smul_mu (tempToPi_mem_deltaPi hι) N ζ'

/-- **[EtTh] Prop 1.3 for the pulled-back class**: `thetaClassPull` evaluates to `1` at every
`k ∈ P ∩ Kθ` (proved, from MR14's Prop 1.3 for the chosen system and
`iota_mem_thetaKernelTemp`). -/
theorem evalTriv_thetaClassPull_eq_one (k : P)
    (hk : (k : TempPi (galoisData E ℓ M false) O V hV) ∈
      coverThetaKernelTemp (cover_H_le hgp) (cover_HL_le hgp) O V hV) :
    ContH1.evalTriv k (smul_mu_of_mem_coverThetaKernelTemp hgp hC hV P N k hk)
      (thetaClassPull h2 h12 hs hO hgp hC hV P h1 N) = 1 := by
  have hι := iota_mem_thetaKernelTemp hgp hC O hV _ hk
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  have hvan := thetaSys_kerTheta h2 h12 hs O hO (valX hC (V := V))
    (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) (N - 1) N
    ⟨2, by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N)), Nat.mul_comm]⟩
    (iotaP hgp hC O hV (tateDataX O hO hs h12) P h1 k) hι
  have hk' : ∀ ζ : Mu N (FFClosure (curveE t.tateCurve)),
      iotaP hgp hC O hV (tateDataX O hO hs h12) P h1 k • ζ = ζ :=
    thetaKernelTemp_smul_mu (γ := iotaP hgp hC O hV (tateDataX O hO hs h12) P h1 k) hι N
  have hv2 : ContH1.evalTriv (iotaP hgp hC O hV (tateDataX O hO hs h12) P h1 k) hk'
      (thetaClassTemp (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO (valX hC (V := V))
        (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)) N) = 1 :=
    hvan
  refine (evalTriv_classOfIotaP hgp hC O hV (tateDataX O hO hs h12) (thetaSysEta h2 h12 hs O hO)
    (thetaSysC1 h2 h12 hs O hO (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV))
    P h1 N k _ hk').trans ?_
  rw [hv2, map_one]

/-- **`hx13` for the pulled-back class**: every representative cocycle of `thetaClassPull`
vanishes on `P ∩ Kθ` (proved). -/
theorem repCocycle_thetaClassPull_eq_one (k : P)
    (hk : (k : TempPi (galoisData E ℓ M false) O V hV) ∈
      coverThetaKernelTemp (cover_H_le hgp) (cover_HL_le hgp) O V hV) :
    repCocycle (thetaClassPull h2 h12 hs hO hgp hC hV P h1 N) k = 1 := by
  rw [repCocycle_eq_evalTriv _ _ (smul_mu_of_mem_coverThetaKernelTemp hgp hC hV P N
    k hk)]
  exact evalTriv_thetaClassPull_eq_one h2 h12 hs hO hgp hC hV P h1 N k hk

end Prop13

end Iut.EtaleTheta.CoordChange
