/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.ArcPacketVol
import Iut.Multiradial.ModFrob.HaarArc

/-!
# Archimedean packet log-volumes against the Haar log-volumes of `K_v`: the factor `π` (WP-ARC3)

`LogShell/ArcPacketVol.lean` (WP-ARC2) normalises the log-volumes of the archimedean tensor packets
by the **mono-analytic** integral structure `I` (`μ^log(I) = 0`, in the coordinate `z / π` of
`log(D⊢_v) ≅ ℂ`). `ModFrob/HaarArc.lean` (WP-ARC2) computes Haar log-volumes on the local fields
`K_v`, normalised by the **holomorphic** unit ball `O_{K_v}` (`logVol_v(O_{K_v}) = 0`). This file
compares the two for **one-label** packets (`j = 0`).

IUT III, Remark 3.9.1 (ii) (`references/iut3.txt` l.6829–6870): for `v_ℚ ∈ V^arc_ℚ`,
`k_i = K_{v_i}`,
"write `O_{k_i} = {λ ∈ k_i | |λ| ≤ 1} ⊆ k_i` for the 'set of integers' of `k_i`,
`I_i = π · O_{k_i} ⊆ k_i` — cf. Remark 1.2.2, (ii). Then, roughly speaking, […] the discrepancy
between the mono-analytic integral structures of Proposition 3.2, (ii), determined by the
`I(†F_{v_i}) ⥲ I_i ⊆ k_i` and the local holomorphic integral structures […] may be computed entirely
in terms of the given initial Θ-data, by applying the following two [easily verified]
observations" ((a): the factor `2` of `ℂ ⊗_ℝ ℂ ≅ ℂ ⊕ ℂ`, needed only for two or more labels; not
treated here).

## What is constructed

* **`unitCoord : ℂ ≃ₗᵢ[ℝ] ArcSummand 0`**: the coordinates `(re, im)` (Mathlib's orthonormal basis
  `Complex.orthonormalBasisOneI`), indexed by `Fin 1 → Fin 2` (the basis of the summand
  `⊗_{t ≤ 0} ℂ`
  of `ArcPacketVol.lean`).
* **`packetCoord e : L ≃+ ArcSummand 0`** for an additive isometric bijection `e : L ≃+ ℂ` (for
  `L = K_v`: Mathlib's `extensionEmbedding`): `x ↦ π⁻¹ · unitCoord (e x)`, the coordinate `z / π` of
  `ArcPacket.lean` (the log-shell `I_v = π · O_{K_v}` becomes the unit ball). This is the
  identification `I(†F_v) ⥲ I_v ⊆ k_v` of Remark 3.9.1 (ii) **in the model coordinates**; it depends
  only on `e` (and is the same for every procession, as `ArcPacketVol.lean`).

## Results (proved, no named hypothesis)

* `toReal_div_image_eq` (generic): for an additive homeomorphism `φ : L ≃+ E` onto a
  finite-dimensional real normed space, ratios of Lebesgue measures of images are ratios of Haar
  measures in `L` (uniqueness of Haar measure, Mathlib's `isAddLeftInvariant_eq_smul`).
* **`arcComponentVol_packetCoord`**: if the projection of a region `T` of the one-label packet to
  the
  summand `c` is `packetCoord e '' S` with `0 < μ_L(S) < ∞`, then
  `arcComponentVol c T = logVol_L(S) / 2 − log π`.
* **`arcComponentVol_Karc`**: the same at `v ∈ V^arc` for `L = K_v` (`Karc D w`), which is complex
  (`isComplex_sectInf`, from `√−1 ∈ F ⊆ K`, IUT I Def 3.1 (a)).
* **`arcPacketVol_Karc`**: for a region `T` of the one-label packet whose projection to the summand
  of `v` is `packetCoord_v '' S_v` for every `v`,
  `μ^log_pkt(T) = (1/[F_mod : ℚ]) · Σ_{v ∈ V^arc} (weight_v / [K_v : ℝ]) · logVol_v(S_v) − log π`,
  with exactly the scalars of `deg_eq_logVol_all` (`HaarArc.lean`), divided by `[F_mod : ℚ]`.
* **`arcPacketVol_unitBalls`**: the packet-normalised log-volume of the holomorphic integral
  structure `⊕_v O_{K_v}` (read in the packet) is `−log π`; such a region exists
  (`exists_arcRegion`).
  This is the discrepancy of Remark 3.9.1 (ii) for one label.

## What this depends on, and what is not done

* `packetCoord` reads `K_v` in the packet through `e` and the coordinate `z / π`. That this is the
  paper's identification `I(†F_v) ⥲ I_v` rests on WP-A2's model of the log-shell as the closed disc
  of
  radius `π` (`ArcLogShell.equivClosedBall`); `e` is unique up to complex conjugation, which
  preserves
  all volumes (`arcPacketVol_act`).
* Only one-label packets. For two or more labels, the holomorphic integral structure of
  `⊗_t K_{c t} ≅ ⊕ ℂ` and the factor `2` of Remark 3.9.1 (ii)(a) are not computed (IUT IV, §1).
* The "radial log-volume" of [AbsTopIII] Prop 5.7 (ii) is not formalised; we use the Lebesgue
  log-volume divided by the real dimension, as `ArcPacketVol.lean` and `HaarArc.lean` do
  **(verify)** that the two agree.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.ModFrob

open MeasureTheory Metric NumberField Module LogShell PrimeStrip Iut.HodgeTheater
open scoped Pointwise NNReal ENNReal

/-! ### Generic: ratios of measures of images under additive homeomorphisms -/

section Generic

variable {L : Type*} [NormedField L] [ProperSpace L] [MeasurableSpace L] [BorelSpace L]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Ratios of measures of images under an additive homeomorphism `φ : L ≃+ E`**: for any Haar
measure `ν` of `E`, `ν(φ A) / ν(φ B) = μ_L(A) / μ_L(B)` (`μ_L = addHaar`). Uniqueness of Haar
measure
up to a positive scalar. -/
theorem toReal_div_image_eq (ν : Measure E) [ν.IsAddHaarMeasure] (φ : L ≃+ E)
    (hφ : Continuous φ) (hφ' : Continuous φ.symm) (A B : Set L) :
    (ν (φ '' A)).toReal / (ν (φ '' B)).toReal =
      ((Measure.addHaar : Measure L) A).toReal / ((Measure.addHaar : Measure L) B).toReal := by
  haveI := φ.isAddHaarMeasure_map (Measure.addHaar : Measure L) hφ hφ'
  let h : L ≃ₜ E := { toEquiv := φ.toEquiv, continuous_toFun := hφ, continuous_invFun := hφ' }
  let m : L ≃ᵐ E := h.toMeasurableEquiv
  have hm : (Measure.map φ (Measure.addHaar : Measure L)) = Measure.map m Measure.addHaar := rfl
  have key : ∀ C : Set L, ν (φ '' C) =
      Measure.addHaarScalarFactor ν (Measure.map φ Measure.addHaar) *
        (Measure.addHaar : Measure L) C := fun C => by
    conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul ν (Measure.map φ Measure.addHaar)]
    rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    congr 1
    rw [hm, MeasurableEquiv.map_apply]
    congr 1
    exact φ.toEquiv.preimage_image C
  have hpos := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν
    (Measure.map φ (Measure.addHaar : Measure L))
  rw [key, key, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    mul_div_mul_left _ _ (NNReal.coe_ne_zero.2 hpos.ne')]

end Generic

/-! ### The coordinate `z / π` of the one-label packet -/

/-- **The coordinates `(re, im)` of `ℂ` in the summand `⊗_{t ≤ 0} ℂ = ArcSummand 0`** (indexed by
`Fin 1 → Fin 2`); a linear isometry. -/
def unitCoord : ℂ ≃ₗᵢ[ℝ] ArcSummand 0 :=
  Complex.orthonormalBasisOneI.repr.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.funUnique (Fin 1) (Fin 2)).symm)

section Coord

variable {L : Type*} [NormedField L] [ProperSpace L] [MeasurableSpace L] [BorelSpace L]
  (e : L ≃+ ℂ)

/-- **The coordinate `z / π` of `L ≅ ℂ` in the one-label packet**: `x ↦ π⁻¹ · unitCoord (e x)`. -/
def packetCoord : L ≃+ ArcSummand 0 where
  toFun x := Real.pi⁻¹ • unitCoord (e x)
  invFun y := e.symm (unitCoord.symm (Real.pi • y))
  left_inv x := by
    simp only [smul_inv_smul₀ Real.pi_ne_zero, LinearIsometryEquiv.symm_apply_apply,
      AddEquiv.symm_apply_apply]
  right_inv y := by
    simp only [AddEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
      inv_smul_smul₀ Real.pi_ne_zero]
  map_add' x y := by simp only [map_add, smul_add]

lemma packetCoord_apply (x : L) : packetCoord e x = Real.pi⁻¹ • unitCoord (e x) := rfl

variable {e}

lemma norm_of_isometry (he : Isometry e) (x : L) : ‖e x‖ = ‖x‖ := by
  rw [← dist_zero_right, ← dist_zero_right, ← map_zero e, he.dist_eq]

lemma norm_packetCoord (he : Isometry e) (x : L) : ‖packetCoord e x‖ = ‖x‖ / Real.pi := by
  rw [packetCoord_apply, norm_smul, LinearIsometryEquiv.norm_map, norm_of_isometry he,
    Real.norm_of_nonneg (inv_nonneg.2 Real.pi_pos.le), inv_mul_eq_div]

lemma continuous_packetCoord (he : Isometry e) : Continuous (packetCoord e) :=
  continuous_const.smul (unitCoord.continuous.comp he.continuous)

lemma continuous_packetCoord_symm (he : Isometry e) : Continuous (packetCoord e).symm := by
  change Continuous fun y => e.symm (unitCoord.symm (Real.pi • y))
  exact (continuous_symm_of_isometry e he).comp
    (unitCoord.symm.continuous.comp (continuous_const_smul Real.pi))

/-- **The unit ball of the packet coordinate is the image of `π · O_L`** (`I_v = π · O_{K_v}`). -/
lemma packetCoord_image_closedBall_pi (he : Isometry e) :
    packetCoord e '' closedBall 0 Real.pi = closedBall 0 1 := by
  have hpre : packetCoord e ⁻¹' closedBall 0 1 = closedBall 0 Real.pi := by
    ext x
    simp only [Set.mem_preimage, mem_closedBall, dist_zero_right, norm_packetCoord he,
      div_le_one Real.pi_pos]
  rw [← hpre]
  exact (packetCoord e).toEquiv.image_preimage _

end Coord

lemma finrank_arcSummand_zero : finrank ℝ (ArcSummand 0) = 2 := by
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; rfl

/-! ### The comparison for one summand -/

section Compare

variable {D : InitialThetaData.{0}}
variable {L : Type*} [NormedField L] [ProperSpace L] [MeasurableSpace L] [BorelSpace L]

/-- **The packet log-volume of one summand against the Haar log-volume of `L ≅ ℂ`**: if the
projection of `T` to the summand `c` of the one-label packet is `packetCoord e '' S` with
`0 < μ_L(S) < ∞`, then `arcComponentVol c T = logVol_L(S) / 2 − log π` (proved). The `− log π` is
`I_v = π · O_L` (IUT III, Remark 3.9.1 (ii)); the `/ 2` is the division by the real dimension. -/
theorem arcComponentVol_packetCoord {e : L ≃+ ℂ} (he : Isometry e) (c : Fin 1 → Varc D)
    (T : Set (ArcPkt D 0)) (S : Set L) (hT : arcProj c '' T = packetCoord e '' S)
    (h0 : (Measure.addHaar : Measure L) S ≠ 0) (hfin : (Measure.addHaar : Measure L) S ≠ ⊤) :
    arcComponentVol c T = logVol L S / 2 - Real.log Real.pi := by
  have hc := continuous_packetCoord he
  have hc' := continuous_packetCoord_symm he
  have hball := addHaar_closedBall_of_isometry e he Real.pi_pos.le
  rw [Complex.finrank_real_complex] at hball
  have hO := toReal_addHaar_unitBall_pos L
  have hS : 0 < ((Measure.addHaar : Measure L) S).toReal := ENNReal.toReal_pos h0 hfin
  unfold arcComponentVol logVol
  rw [hT, arcProj_image_arcIntegral, ← packetCoord_image_closedBall_pi he,
    toReal_div_image_eq volume (packetCoord e) hc hc', hball, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_arcSummand_zero]
  have e2 : ((Measure.addHaar : Measure L) S).toReal / (Real.pi ^ 2 *
      ((Measure.addHaar : Measure L) (closedBall 0 1)).toReal) =
      ((Measure.addHaar : Measure L) S).toReal /
        ((Measure.addHaar : Measure L) (closedBall 0 1)).toReal / Real.pi ^ 2 := by ring
  rw [e2, Real.log_div (div_pos hS hO).ne' (by positivity), Real.log_pow]
  push_cast
  ring

end Compare

/-! ### At the places `v ∈ V^arc` of the D-data -/

variable {D : InitialThetaData.{0}}

/-- **`K_v` is complex at every `v ∈ V^arc`**: `F` contains `√−1` (IUT I, Definition 3.1 (a);
`sqrt_neg_one` of the global data), hence so does `K ⊇ F`. -/
theorem isComplex_sectInf (w : InfinitePlace (Fmod D)) : (D.V.sectInf w).IsComplex := by
  obtain ⟨r, hr⟩ := D.global.sqrt_neg_one
  by_contra h
  have hw := InfinitePlace.not_isComplex_iff_isReal.mp h
  have h1 := congrArg (InfinitePlace.embedding_of_isReal hw) (congrArg (algebraMap D.F D.Kt) hr)
  simp only [map_neg, map_one, map_mul] at h1
  nlinarith [mul_self_nonneg (InfinitePlace.embedding_of_isReal hw (algebraMap D.F D.Kt r))]

/-- `[K_v : ℝ] = 2` at every `v ∈ V^arc`. -/
theorem dArc_eq_two (w : InfinitePlace (Fmod D)) : dArc w = 2 := by
  rw [dArc, if_pos (isComplex_sectInf w)]

/-- **The identification `K_v ≅ ℂ`** at `v ∈ V^arc` (Mathlib's `extensionEmbedding`; `K_v` is
complex). -/
def karcEquiv (w : InfinitePlace (Fmod D)) : Karc D w ≃+ ℂ :=
  (InfinitePlace.Completion.ringEquivComplexOfIsComplex (isComplex_sectInf w)).toAddEquiv

lemma isometry_karcEquiv (w : InfinitePlace (Fmod D)) : Isometry (karcEquiv w) :=
  InfinitePlace.Completion.isometry_extensionEmbedding _

section Measure

variable [∀ w : InfinitePlace (Fmod D), MeasurableSpace (Karc D w)]
  [∀ w : InfinitePlace (Fmod D), BorelSpace (Karc D w)]

/-- **The packet log-volume of the summand `v` against the Haar log-volume of `K_v`** (IUT III,
Remark 3.9.1 (ii), one label): `arcComponentVol (v) T = logVol_v(S) / [K_v : ℝ] − log π` if the
projection of `T` is `S ⊆ K_v` read in the coordinate `z / π` (proved). -/
theorem arcComponentVol_Karc (w : Varc D) (T : Set (ArcPkt D 0)) (S : Set (Karc D w))
    (hT : arcProj (fun _ => w) '' T = packetCoord (karcEquiv w) '' S)
    (h0 : (Measure.addHaar : Measure (Karc D w)) S ≠ 0)
    (hfin : (Measure.addHaar : Measure (Karc D w)) S ≠ ⊤) :
    arcComponentVol (fun _ => w) T = logVol (Karc D w) S / dArc w - Real.log Real.pi := by
  rw [dArc_eq_two, Nat.cast_ofNat]
  exact arcComponentVol_packetCoord (isometry_karcEquiv w) _ T S hT h0 hfin

/-- **IUT III, Prop 3.9 (i) against Prop 3.9 (iii) at `∞`, one label**: for a region `T` of the
one-label packet whose projection to the summand of every `v ∈ V^arc` is `S_v ⊆ K_v` (in the
coordinate `z / π`), with `0 < μ(S_v) < ∞`, the packet-normalised log-volume is

  `μ^log_pkt(T) = (1/[F_mod : ℚ]) · Σ_v (weight_v / [K_v : ℝ]) · logVol_v(S_v) − log π`,

with the archimedean scalars `weight_v / [K_v : ℝ]` of `deg_eq_logVol_all` (proved). -/
theorem arcPacketVol_Karc (T : Set (ArcPkt D 0)) (S : ∀ w : Varc D, Set (Karc D w))
    (hT : ∀ w, arcProj (fun _ => w) '' T = packetCoord (karcEquiv w) '' S w)
    (h0 : ∀ w, (Measure.addHaar : Measure (Karc D w)) (S w) ≠ 0)
    (hfin : ∀ w, (Measure.addHaar : Measure (Karc D w)) (S w) ≠ ⊤) :
    arcPacketVol D 0 T =
      (∑ w : Varc D, weight D (.inr w) / dArc w * logVol (Karc D w) (S w)) /
          finrank ℚ (Fmod D) - Real.log Real.pi := by
  have hsum : arcPacketVol D 0 T = ∑ w : Varc D, arcPlaceWt w * arcComponentVol (fun _ => w) T := by
    unfold arcPacketVol
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Varc D)) _ _ fun c => ?_
    have hc : c = fun _ => c 0 := funext fun t => by rw [Fin.fin_one_eq_zero t]
    rw [arcSummandWeight, Fin.prod_univ_one]
    conv_lhs => rw [hc]
    rfl
  rw [hsum]
  simp only [fun w => arcComponentVol_Karc w T (S w) (hT w) (h0 w) (hfin w), mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, sum_arcPlaceWt, one_mul, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [arcPlaceWt, weight]
  ring

/-- **A region of the one-label packet with prescribed projections**: for nonempty `A_v` in every
summand there is a region whose projection to the summand of `v` is `A_v` (the set of all `y` with
`proj_v y ∈ A_v`). -/
theorem exists_arcRegion (A : Varc D → Set (ArcSummand 0)) (hA : ∀ w, (A w).Nonempty) :
    ∃ T : Set (ArcPkt D 0), ∀ w, arcProj (fun _ => w) '' T = A w := by
  classical
  refine ⟨{y | ∀ w, arcProj (fun _ => w) y ∈ A w}, fun w => ?_⟩
  ext z
  refine ⟨fun ⟨y, hy, hyz⟩ => hyz ▸ hy w, fun hz => ?_⟩
  let b : Varc D → ArcSummand 0 := fun w' => if w' = w then z else (hA w').some
  let y : ArcPkt D 0 := WithLp.toLp 2 fun i => b (i 0).1 (fun _ => (i 0).2)
  have hy : ∀ w', arcProj (fun _ => w') y = b w' := fun w' => by
    ext e
    have he : e = fun _ => e 0 := funext fun t => by rw [Fin.fin_one_eq_zero t]
    rw [arcProj_apply]
    conv_rhs => rw [he]
    rfl
  refine ⟨y, fun w' => ?_, by rw [hy]; exact if_pos rfl⟩
  rw [hy]
  by_cases h : w' = w
  · subst h; simp only [b, if_pos rfl]; exact hz
  · simp only [b, if_neg h]; exact (hA w').some_mem

/-- **The discrepancy of IUT III, Remark 3.9.1 (ii), for one label**: the packet-normalised
log-volume of the local holomorphic integral structure `⊕_{v ∈ V^arc} O_{K_v}` (read in the packet
through the coordinates `z / π`; such a region exists, `exists_arcRegion`) is `−log π`, whereas the
mono-analytic integral structure `I` has `μ^log(I) = 0` (`arcPacketVol_arcIntegral`; proved). -/
theorem arcPacketVol_unitBalls (T : Set (ArcPkt D 0))
    (hT : ∀ w, arcProj (fun _ => w) '' T = packetCoord (karcEquiv w) '' closedBall 0 1) :
    arcPacketVol D 0 T = -Real.log Real.pi := by
  rw [arcPacketVol_Karc T (fun _ => closedBall 0 1) hT (fun w => addHaar_unitBall_ne_zero _)
    (fun w => addHaar_closedBall_ne_top _ 1)]
  simp [logVol, div_self (toReal_addHaar_unitBall_pos _).ne']

end Measure

end Iut.Multiradial.ModFrob
