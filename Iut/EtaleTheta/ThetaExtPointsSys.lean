/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaExtPoints
import Iut.EtaleTheta.ThetaClassPullEval
import Iut.Util.SkipPremiseIndex

/-!
# The theta class of the chosen system at points over finite extensions (MR30 WP-PSI5)

**`thetaSys_evalPlaces`** (proved): for the chosen theta system (`thetaSysL`, `thetaSysEta`),
every label `a`, level `j` and every Tate point `u' ∈ K'^×` of a finite extension `K'/K`
(`NormedAlgebra K K'`, complete) with `u'^{2(j+1)} = s^a·i` (`i ∈ K`, `i² = −1`), there is a
place `A` of `Ω` lying over `u'` (`LiesOverExt`), with residues of the level in a subfield finite
over `K` (`FinResidues`), base points `V ≤ A` over `O` exist, and at each of them the class
`classAt η j n` (`n ∣ 2(j+1)`) satisfies MR14's `ClassAtPoint` with value **`s^{−a²}·Θ̈(i)`** —
the value of `thetaSys_evalPoints` at `K`-rational points, now with no rationality condition on
`u'` (only `u'^{2(j+1)} ∈ K`).

Proof: the level function `F_N` of the chosen system is regular off `E_q[2N]`
(`thetaSys_levelFun`: it equals `F_N` of `exists_levelData`, `eq_of_hasTateValue`), its value at
the place is `f_N(s^a·i) ∈ K` (`evalTate_mapRing_thetaLevel`, `thetaLevel_bc`), and MR14's
`classAt_place_mul` needs only a place `A ⊇ K` with `κ(A)` algebraic over `K`
(`isIntegral_of_finResidues`).
-/

open Polynomial TateCurvesTheta TateParameter WeierstrassCurve
open CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

universe u

namespace Iut.EtaleTheta.CoordChange

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp

section Ext

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) (O : ValuationSubring K) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)

local notation "Ωq" => FFClosure (curveE t.tateCurve)
local notation "τq" => coordT (xN t.tateCurve)

set_option maxHeartbeats 1000000 in
-- `thetaSys_explicit` at the concrete Tate-curve levels
/-- **The level function of the chosen system is regular off `E_q[2N]`** (proved): `η_j` is
`ι_{2N}` of an element `b₀` of `K[E_q][1/ψ_{2N}]` (`N = 2(j+1)`) with the values `f_N(u^N)` at
the `K`-Tate points. (`thetaSys_explicit` and `exists_levelData` give two elements of `K(E_q)`
with the same values; `eq_of_hasTateValue`.) -/
theorem thetaSys_levelFun (j : ℕ) :
    haveI : NeZero (2 * (2 * (j + 1))) := ⟨by omega⟩
    ∃ b₀ : coverRingN t.tateCurve (2 * (2 * (j + 1))),
      mulByNEmb t.tateCurve (2 * (2 * (j + 1))) (algebraMap _ (TateField t) b₀) =
        (((thetaSysEta h2 h12 hs O hO j : (F (fieldData (transcendental_tau t.tateCurve)
          (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j)))ˣ) :
          F (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
            (thetaSysL_open h2 h12 hs O hO j))) : Ωq) ∧
      ∀ (u : Kˣ) (hu : OffOrbit t u), OffOrbit t (u ^ (2 * (2 * (j + 1)))) →
        HasTateValue t h12 (algebraMap _ (TateField t) b₀) hu
          (thetaLevel t (2 * (j + 1)) (by omega) (u ^ (2 * (j + 1)))) := by
  haveI : NeZero (2 * (2 * (j + 1))) := ⟨by omega⟩
  obtain ⟨gX, gY, Fθ, -, hη, hval⟩ := thetaSys_explicit h2 h12 hs O hO j
  obtain ⟨gX₀, gY₀, F₀, hF₀, hmul₀, ⟨b, b', hb, hb'⟩, hval₀⟩ :=
    exists_levelData (t := t) h12 h2 hs (N := 2 * (j + 1)) (by omega) ⟨j + 1, by ring⟩
  have hFF : Fθ = F₀ := by
    refine eq_of_hasTateValue (h12 := h12) (psiN_ne_zero_of_neZero t.tateCurve (2 * (2 * (j + 1))))
      (G := fun u => thetaLevel t (2 * (j + 1)) (by omega) (u ^ (2 * (j + 1))))
      (fun u hu hψ => ?_) (fun u hu hψ => ?_)
    · obtain ⟨hum, -⟩ := hasTateValue_mulByNHom (h12 := h12) (2 * (2 * (j + 1))) h2 hu hψ
      exact (hval u hu hum).2.2
    · obtain ⟨hum, -⟩ := hasTateValue_mulByNHom (h12 := h12) (2 * (2 * (j + 1))) h2 hu hψ
      exact (hval₀ u hu hum).2.2
  refine ⟨b, ?_, fun u hu hum => ?_⟩
  · rw [hb, ← hFF]
    exact hη.symm
  · rw [hb]
    exact (hval₀ u hu hum).2.2

variable {K' : Type u} [NormedField K'] [NormedAlgebra K K'] [CompleteSpace K']
  [IsUltrametricDist K'] [FiniteDimensional K K'] {i : Kˣ} (hi : i ^ 2 = -1)

omit [CompleteSpace K] [IsUltrametricDist K] [CharZero K] [t.tateCurve.IsElliptic]
  [CompleteSpace K'] [IsUltrametricDist K'] [FiniteDimensional K K'] in
theorem evalPoint_bc (a : ℤ) :
    evalPoint (unitsBC (K' := K') s) (unitsBC i) a = unitsBC (evalPoint s i a) := by
  rw [evalPoint, evalPoint, map_mul, map_zpow]

set_option maxHeartbeats 2000000 in
-- the chosen system at the concrete Tate-curve levels and two coordinate rings
include hi in
/-- **The theta class of the chosen system at points over finite extensions** (proved; WP-PSI5).
For every label `a`, level `j` and `u' ∈ K'^×` with `u'^{2(j+1)} = s^a·i` there is a place `A`
of `Ω` containing `K`, lying over `u'` (`LiesOverExt`) with finite residue field on the cover
`L_{4(j+1)}` (`FinResidues`), base points `V ≤ A` over `O` exist, and for every such `V` and
`n ∣ 2(j+1)` the class `classAt η j n` satisfies `ClassAtPoint` with value `s^{−a²}·Θ̈(i)`. -/
theorem thetaSys_evalPlaces (a : ℤ) (j : ℕ) (u' : K'ˣ)
    (hu' : u' ^ (2 * (j + 1)) = unitsBC (evalPoint s i a)) :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    haveI : NeZero (2 * (2 * (j + 1))) := ⟨by omega⟩
    ∃ (A : ValuationSubring Ωq) (hk : ∀ c : K, algebraMap K Ωq c ∈ A)
      (hoff : OffOrbit (t.bc K') u')
      (hψ : evalTate (t.bc K') (twelve_ne_zero_bc h12) hoff
        (psiN (t.bc K').tateCurve (2 * (2 * (j + 1)))) ≠ 0),
      LiesOverExt (2 * (2 * (j + 1))) h12 hoff hψ A ∧
      FinResidues K A hk (mulByNField t.tateCurve (2 * (2 * (j + 1)))) ∧
      (∃ V : ValuationSubring Ωq, V ≤ A ∧ V.comap (algebraMap K Ωq) = O) ∧
      ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O), V ≤ A →
      ∀ (n : ℕ) [NeZero n], n ∣ 2 * (j + 1) →
        ClassAtPoint V hV (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO)
          (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO V hV) j n
          ((s : K) ^ (-a ^ 2) * etaleTheta t i) := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  haveI hm : NeZero (2 * (2 * (j + 1))) := ⟨by omega⟩
  haveI : Algebra.IsAlgebraic K K' := Algebra.IsAlgebraic.of_finite K K'
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap K K').injective
  set t' := t.bc K'
  have h12' := twelve_ne_zero_bc (K' := K') h12
  have h2' := norm_two_bc (K' := K') h2
  haveI : t'.tateCurve.IsElliptic := t'.tateCurve_isElliptic h12'
  have hN : 0 < 2 * (j + 1) := by omega
  have hs' : unitsBC (K' := K') s ^ 2 = t'.q := by rw [← map_pow, hs]; rfl
  have hi' : unitsBC (K' := K') i ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  have hu₂ : u' ^ (2 * (j + 1)) = evalPoint (unitsBC s) (unitsBC i) a := by
    rw [hu', evalPoint_bc]
  have hoff := offOrbit_of_pow_eq_evalPoint two_ne_zero hs' hi' hu₂
  have hψ : evalTate t' h12' hoff (psiN t'.tateCurve (2 * (2 * (j + 1)))) ≠ 0 :=
    evalTate_psiN_ne_zero h2' h12' (even_two_mul _) hoff
      (offOrbit_pow_two_mul_of_pow_eq_evalPoint two_ne_zero hs' hi' hu₂)
  obtain ⟨W, hW, hQ⟩ := exists_place_ext (2 * (2 * (j + 1))) h12 hoff hψ
  have hfin := finResidues_ext (2 * (2 * (j + 1))) h12 hoff hψ hW hQ
  have hint := isIntegral_of_finResidues hW.1 _ hfin
  -- the value of the level function at `W`
  obtain ⟨b₀, hb₀η, hb₀val⟩ := thetaSys_levelFun h2 h12 hs O hO j
  set U := evalPoint s i a
  have hval : evalCoverExt (2 * (2 * (j + 1))) h12 hoff hψ b₀ =
      algebraMap K K' (thetaLevel t (2 * (j + 1)) hN U) := by
    obtain ⟨k, a₀, hka⟩ := IsLocalization.Away.surj (psiN t.tateCurve (2 * (2 * (j + 1)))) b₀
    have hFa : algebraMap _ (TateField t) b₀ *
        algebraMap _ (TateField t) (psiN t.tateCurve (2 * (2 * (j + 1))) ^ k) =
          algebraMap _ (TateField t) a₀ := by
      rw [IsScalarTower.algebraMap_apply (TateRing t) (coverRingN t.tateCurve (2 * (2 * (j + 1))))
        (TateField t) a₀, ← hka, map_mul, IsScalarTower.algebraMap_apply (TateRing t)
        (coverRingN t.tateCurve (2 * (2 * (j + 1)))) (TateField t), map_pow, map_pow]
    have key := evalTate_mapRing_thetaLevel h12 h2 hs hN ⟨j + 1, by ring⟩ hFa hb₀val u' hoff hψ
    have h1 := congrArg (evalCoverExt (2 * (2 * (j + 1))) h12 hoff hψ) hka
    rw [map_mul, map_pow, evalCoverExt_algebraMap, evalCoverExt_algebraMap, mapRing_psiN,
      key] at h1
    have hP : evalTate t' h12' hoff (psiN t'.tateCurve (2 * (2 * (j + 1)))) ^ k ≠ 0 :=
      pow_ne_zero _ hψ
    rw [mul_right_cancel₀ hP h1, hu', thetaLevel_bc]
  have hmem : ∀ b : coverRingN t.tateCurve (2 * (2 * (j + 1))),
      mulByNEmb t.tateCurve (2 * (2 * (j + 1))) (algebraMap _ _ b) ∈ W := fun b =>
    toΩ_mem hW _ (coverEquivCoordRing t.tateCurve (2 * (2 * (j + 1))) b)
  have hηA : (((thetaSysEta h2 h12 hs O hO j : (F (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j)))ˣ) :
      F (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
        (thetaSysL_open h2 h12 hs O hO j))) : Ωq) ∈ W := hb₀η ▸ hmem b₀
  have hresη : residue W ⟨_, hηA⟩ =
      residue W ⟨algebraMap K Ωq (thetaLevel t (2 * (j + 1)) hN U), hW.1 _⟩ := by
    have e : (⟨_, hηA⟩ : W) = ⟨_, hmem b₀⟩ := Subtype.ext hb₀η.symm
    rw [e]
    exact residue_toΩ_eq_ext hW _ (evalLevelExt (2 * (2 * (j + 1))) h12 hoff hψ)
      (evalLevelExt_algebraMap _ h12 hoff hψ) hQ _ _
      (by rw [evalLevelExt_coverEquiv]; exact hval)
  refine ⟨W, hW.1, hoff, hψ, ⟨hmem, fun b => ?_⟩, hfin, exists_le_comap_eq W hW.1 O,
    fun V hV hVA n _ hn => ?_⟩
  · have := residue_eq_zero_iff_ext hW _ (evalLevelExt (2 * (2 * (j + 1))) h12 hoff hψ) hQ
      (coverEquivCoordRing t.tateCurve (2 * (2 * (j + 1))) b)
    rwa [evalLevelExt_coverEquiv] at this
  have hU : etaleTheta t U ≠ 0 := etaleTheta_evalPoint_ne_zero two_ne_zero hs hi a
  have h : ClassAtPoint V hV (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO)
      (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO V hV) j n (etaleTheta t U) := by
    intro c hc
    obtain ⟨d, hd⟩ := hn
    have hg := etaleTheta_tatePow_ne_zero t (2 * (j + 1)) hN hU
    have hf : thetaLevel t (2 * (j + 1)) hN U =
        etaleTheta t U * ((etaleTheta (tatePow t (2 * (j + 1)) hN) U ^ d)⁻¹) ^ n := by
      unfold thetaLevel
      rw [inv_pow, ← pow_mul, mul_comm d n, ← hd, div_eq_mul_inv]
    exact classAt_place_mul (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO V hV) j n c
      hc W hVA hW.1 hint _ _ hU (inv_ne_zero (pow_ne_zero _ hg)) hηA (by rw [hresη, hf])
  rwa [etaleTheta_evalPoint hs hi] at h

end Ext

end Iut.EtaleTheta.CoordChange

-- the statements above are slow for Lean's premise-selection indexes (see
-- `Iut/Util/SkipPremiseIndex.lean`)
skip_premise_index
