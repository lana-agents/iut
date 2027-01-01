/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.GaussPointCurve
import Iut.EtaleTheta.TorsionIntegral

/-!
# The decomposition group of the Gauss point (WP-DOV)

Setting of `GaussPointCurve.lean`: `k` complete, nontrivially normed, ultrametric, of
characteristic `0`, `‖2‖ = 1`; `t` a Tate parameter; `C_v • E = E_q`; `C = GC k` the Gauss field,
`C̄` its algebraic closure with the spectral norm; `Ω = Ω(E)` the algebraic closure of `k(E)`
(`Anabelian/Genuine`). This file **constructs** (no named hypothesis):

* `iota : Ω → C̄`, an embedding extending `ι₀ : k(E) → C` (`IsAlgClosed.lift`);
* `Vg = ι⁻¹(spectral unit ball)`, a valuation subring of `Ω` over the unit ball of `k`
  (`mem_Vg_algebraMap`): a valuation of `Ω` over the **Gauss point** of the Tate curve;
* for `N > 0`, `hN : Aut(Ω/k(E))` with `ι ∘ h_N = σ̄_N ∘ ι` (`σ̄_N` the extension to `C̄` of the
  twist `w^r ↦ χ_N(r) w^r`, `SpectralClosure.extendAut`), and proves: `h_N` preserves `Vg`
  (`hN_mem_Vg_iff`) and fixes every element of `Ω` integral over `k` (`hN_fix_integral`).
-/

open WeierstrassCurve TateCurvesTheta Iut.Anabelian Polynomial

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance low] Classical.propDecidable

namespace Iut.EtaleTheta.GaussPoint

open Iut.GaussAlg Iut.EtaleTheta.GaussTate Iut.SpectralClosure

variable {k : Type*} [NontriviallyNormedField k] [CompleteSpace k] [IsUltrametricDist k]
  [CharZero k] (h2 : ‖(2 : k)‖ = 1) (t : TateParameter k) {E : WeierstrassCurve k}
  {Cv : VariableChange k} (hC : Cv • E = t.tateCurve)

local notation "Cb" => AlgebraicClosure (GC k)
local notation "FF" => E.toAffine.FunctionField

/-- The `k(E)`-algebra structure on `C̄` through `ι₀`. -/
abbrev algFF : Algebra FF Cb := ((algebraMap (GC k) Cb).comp (iota0 h2 t hC)).toAlgebra

set_option synthInstance.maxHeartbeats 400000 in
-- the instances of `C̄ = AlgebraicClosure (GC k)` as a `k(E)`-algebra are slow to synthesize
/-- **`ι : Ω → C̄`**, extending `ι₀`. -/
def iota : Genuine.Ω E →+* Cb :=
  letI := algFF h2 t hC
  haveI : Module.IsTorsionFree FF Cb := DivisionSemiring.to_moduleIsTorsionFree
  (IsAlgClosed.lift (R := FF) (M := Cb) (S := Genuine.Ω E)).toRingHom

set_option synthInstance.maxHeartbeats 400000 in
-- the instances of `C̄ = AlgebraicClosure (GC k)` as a `k(E)`-algebra are slow to synthesize
lemma iota_algebraMap (f : FF) :
    iota h2 t hC (algebraMap FF (Genuine.Ω E) f) = algebraMap (GC k) Cb (iota0 h2 t hC f) := by
  letI := algFF h2 t hC
  haveI : Module.IsTorsionFree FF Cb := DivisionSemiring.to_moduleIsTorsionFree
  exact (IsAlgClosed.lift (R := FF) (M := Cb) (S := Genuine.Ω E)).commutes f

lemma iota_algebraMap_k (a : k) :
    iota h2 t hC (algebraMap k (Genuine.Ω E) a) = algebraMap k Cb a := by
  rw [IsScalarTower.algebraMap_apply k FF (Genuine.Ω E), iota_algebraMap, iota0_algebraMap_k,
    ← IsScalarTower.algebraMap_apply]

/-- `ι` as a `k`-algebra map. -/
def iotaK : Genuine.Ω E →ₐ[k] Cb :=
  { iota h2 t hC with commutes' := iota_algebraMap_k h2 t hC }

lemma iotaK_apply (z : Genuine.Ω E) : iotaK h2 t hC z = iota h2 t hC z := rfl

/-- **The valuation subring of the Gauss point**, `ι⁻¹` of the spectral unit ball of `C̄`. -/
def Vg : ValuationSubring (Genuine.Ω E) := (specVSR (GC k)).comap (iota h2 t hC)

lemma mem_Vg {z : Genuine.Ω E} : z ∈ Vg h2 t hC ↔ iota h2 t hC z ∈ specVSR (GC k) := Iff.rfl

/-- **`Vg` lies over the unit ball of `k`** (proved). -/
lemma mem_Vg_algebraMap (a : k) : algebraMap k (Genuine.Ω E) a ∈ Vg h2 t hC ↔ ‖a‖ ≤ 1 := by
  rw [mem_Vg, iota_algebraMap_k, IsScalarTower.algebraMap_apply k (GC k) Cb,
    mem_specVSR_algebraMap, norm_algebraMap_GC]

/-! ### Elements of `C̄` algebraic over `k` lie in `K̄` -/

lemma mem_range_of_isIntegral {z : Cb} (hz : IsIntegral k z) :
    ∃ c : KBar k, algebraMap (KBar k) Cb c = z := by
  have hint : IsIntegral (KBar k) z := hz.tower_top
  have hdeg : (minpoly (KBar k) z).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible (KBar k) (minpoly.irreducible hint))
  exact (minpoly.natDegree_eq_one_iff).1 hdeg

/-! ### The automorphisms `h_N` -/

variable {N : ℕ} (hN : 0 < N)

/-- `σ̄_N` on `C̄`. -/
def tauN : Cb ≃+* Cb := extendAut (sigmaN k hN)

lemma tauN_algebraMap (z : GC k) :
    tauN hN (algebraMap (GC k) Cb z) = algebraMap (GC k) Cb (sigmaN k hN z) :=
  extendAut_algebraMap _ z

lemma tauN_algebraMap_KBar (c : KBar k) :
    tauN hN (algebraMap (KBar k) Cb c) = algebraMap (KBar k) Cb c := by
  rw [IsScalarTower.algebraMap_apply (KBar k) (GC k) Cb, tauN_algebraMap, sigmaN_algebraMap]

lemma tauN_algebraMap_k (a : k) : tauN hN (algebraMap k Cb a) = algebraMap k Cb a := by
  rw [IsScalarTower.algebraMap_apply k (GC k) Cb, tauN_algebraMap, sigmaN_algebraMap_k]

/-- `σ̄_N` as a `k`-algebra automorphism. -/
def tauK : Cb ≃ₐ[k] Cb := { tauN hN with commutes' := tauN_algebraMap_k hN }

lemma tauK_apply (z : Cb) : tauK hN z = tauN hN z := rfl

/-! ### `σ_N` fixes `ι₀(k(E))` -/

lemma sigmaN_wU : Units.map (sigmaAlg k hN).toAlgHom.toMonoidHom (wU k) = wU k :=
  Units.ext (sigmaN_w k hN)

lemma sigma_P0 :
    Affine.Point.map (W' := E) (sigmaAlg k hN).toAlgHom (P0 h2 t hC) = P0 h2 t hC := by
  rw [P0, PsiA_symm_map, tpA_map t (tame_GC k h2) (norm_sigmaN k hN), sigmaN_wU]

lemma sigma_x0 : sigmaN k hN (x0 h2 t hC) = x0 h2 t hC := by
  have h := congrArg ptX (sigma_P0 h2 t hC hN)
  rw [ptX_map'] at h
  exact h

lemma sigma_y0 : sigmaN k hN (y0 h2 t hC) = y0 h2 t hC := by
  have h := congrArg ptY (sigma_P0 h2 t hC hN)
  rw [ptY_map'] at h
  exact h

lemma sigma_jE : (sigmaN k hN : GC k →+* GC k).comp (jE h2 t hC) = jE h2 t hC := by
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc, ← AdjoinRoot.algebraMap_eq]
    change (sigmaN k hN : GC k →+* GC k).comp ((evalPt E _).comp _) = (evalPt E _).comp _
    rw [evalPt_comp_algebraMap]
    ext a
    · simp [sigmaN_algebraMap_k]
    · simpa using sigma_x0 h2 t hC hN
  · change sigmaN k hN (evalPt E _ (Affine.CoordinateRing.mk E.toAffine X)) =
      evalPt E _ (Affine.CoordinateRing.mk E.toAffine X)
    rw [evalPt_yF]
    exact sigma_y0 h2 t hC hN

lemma sigma_iota0 (f : FF) : sigmaN k hN (iota0 h2 t hC f) = iota0 h2 t hC f := by
  have h : (sigmaN k hN : GC k →+* GC k).comp (iota0 h2 t hC) = iota0 h2 t hC := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors E.toAffine.CoordinateRing)
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply, iota0_algebraMap]
    exact congrArg (fun φ => φ a) (sigma_jE h2 t hC hN)
  exact congrArg (fun φ => φ f) h

lemma tauN_iota_FF (f : FF) :
    tauN hN (iota h2 t hC (algebraMap FF (Genuine.Ω E) f)) =
      iota h2 t hC (algebraMap FF (Genuine.Ω E) f) := by
  rw [iota_algebraMap, tauN_algebraMap, sigma_iota0]

/-- **`h_N ∈ Aut(Ω/k(E))` (`hAut`)** with `ι ∘ h_N = σ̄_N ∘ ι`. -/
def hAut : Genuine.Ω E ≃ₐ[FF] Genuine.Ω E :=
  pullEquiv (iota h2 t hC) (tauN hN).toRingHom fun f => tauN_iota_FF h2 t hC hN f

lemma iota_hN (z : Genuine.Ω E) : iota h2 t hC (hAut h2 t hC hN z) = tauN hN (iota h2 t hC z) :=
  pullEquiv_spec _ _ _ z

/-- **`h_N` preserves `Vg`** (proved: `σ̄_N` is isometric for the spectral norm). -/
lemma hN_mem_Vg_iff (z : Genuine.Ω E) : hAut h2 t hC hN z ∈ Vg h2 t hC ↔ z ∈ Vg h2 t hC := by
  rw [mem_Vg, mem_Vg, iota_hN]
  exact extendAut_mem_specVSR_iff (norm_sigmaN k hN) _

/-- **`h_N` is geometric**: it fixes every element of `Ω` integral over `k` (proved). -/
lemma hN_fix_integral {z : Genuine.Ω E} (hz : IsIntegral k z) : hAut h2 t hC hN z = z := by
  apply (iota h2 t hC).injective
  rw [iota_hN]
  have hz' : IsIntegral k (iota h2 t hC z) := by
    have := hz.map (iotaK h2 t hC)
    exact this
  obtain ⟨c, hc⟩ := mem_range_of_isIntegral hz'
  rw [← hc, tauN_algebraMap_KBar]

end Iut.EtaleTheta.GaussPoint
