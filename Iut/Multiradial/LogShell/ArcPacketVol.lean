/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Iut.Multiradial.Input
import Iut.Multiradial.LogShell.ArcPacket

/-!
# Log-volumes of the archimedean tensor packets (IUT III, Prop 3.9 (i), (ii) at `∞`; WP-ARC2)

IUT III, Proposition 3.9 (i) (`references/iut3.txt` l.6629–6656): for `v_ℚ ∈ V^arc_ℚ`, "the sum of
the radial log-volumes on each of the direct summand complex archimedean fields of `I^ℚ(αF_{v_ℚ})`,
`I^ℚ(AF_{v_ℚ})` […] — cf. the direct sum decompositions of Proposition 3.1, (i), together with the
discussion of normalized weights in Remark 3.1.1, (ii), (iii), (iv) — determines […] log-volumes
`μ^log_{A,v_ℚ} : M(I^ℚ(AF_{v_ℚ})) → ℝ` […] normalized so that multiplication of an element of
`M(−)` by `e = 2.71828 …` corresponds to adding the quantity `1 = log(e) ∈ ℝ`; we shall refer
to this normalization as the packet-normalization. […] `μ^log_{A,v_ℚ}` is invariant with respect to
permutations of `A`. Finally, when working with collections of capsules in a procession […] we
normalize by taking the average, over the various capsules under consideration; we shall refer to
this normalization as the procession-normalization". Proposition 3.9 (ii) transports these to the
mono-analytic packets `I^ℚ(AD⊢_{v_ℚ})` (the packets of `ArcPacket.lean`).

## What is constructed (in the coordinates of the model, as `ArcPacket.lean`)

`ArcPkt D j = ⊗_{t ≤ j} ⊕_{v ∈ V^arc} ℂ` (coordinate `z / π` on each `log(D⊢_v) ≅ ℂ`). It is the
direct sum, over the choices `c : Fin (j+1) → V^arc` of a place for every label, of the summands
`⊗_t ℂ_{c t}` (`ArcSummand j = EuclideanSpace ℝ (Fin (j+1) → Fin 2)`, the real tensor power of
`ℂ = ℝ²`).

* `arcProj c : ArcPkt D j →ₗ[ℝ] ArcSummand j`: the projection to the summand `c`;
  **`arcProj_image_arcIntegral`** (proved): the projection of the integral structure
  `I(S_j; D⊢_∞)` (the unit ball, `arcIntegral`) is the unit ball of the summand.
* `arcComponentVol c S = log (μ(proj_c S) / μ(proj_c I)) / dim_ℝ (⊗_t ℂ)` (`μ` = Lebesgue measure
  of the Euclidean space), the analogue of `componentVol` (`Concrete/LocalConstruct/Volume.lean`)
  of the non-archimedean packets.
* `arcPlaceWt w = [(F_mod)_w : ℝ] / [F_mod : ℚ]`, `arcSummandWeight c = ∏_t arcPlaceWt (c t)`
  (**`sum_arcSummandWeight`**: they sum to `1`, from Mathlib's `InfinitePlace.sum_mult_eq`). As for
  `summandWeight` at `V^non`, the normalised weight of IUT III, Remark 3.1.1 (ii), (iii) is
  `1/(∏_t [K_{c t} : (F_mod)_{c t}] · ∑_{(w_t)} ∏_t [(F_mod)_{w_t} : ℝ])` applied to the
  unnormalised log-volume; since `[K_v : ℝ] = 2` for every `v ∈ V^arc` (`√−1 ∈ F ⊆ K`) and
  `arcComponentVol` is already divided by `dim_ℝ ⊗_t ℂ = 2^{j+1}`, this is `arcSummandWeight c`.
* **`arcPacketVol S = ∑_c arcSummandWeight c · arcComponentVol c S`**: the packet-normalised
  log-volume; **`arcProcVol`**: its average over the capsules (procession-normalisation).

## What is proved

* **`arcPacketVol_arcIntegral`**: `μ^log(I) = 0`. **By definition** (normalisation built into
  `arcComponentVol`; it holds for every set in the place of `I`).
* **`arcPacketVol_smul`** (packet-normalisation): `μ^log(r · S) = μ^log(S) + log r` for `r > 0`
  and every region `S` whose projections have positive finite measure (proved, Mathlib's
  `addHaar_smul`; the weights sum to `1`). In particular multiplication by `e` adds `1`.
  **`arcProcVol_smul`**: the same for the procession-normalised log-volume.
* **`arcPacketVol_act`** (compatibility with the readings, (Ind1) and the archimedean (Ind2)):
  for every change of identifications `r : ArcReading D j` (a permutation of the labels, and the
  identity or complex conjugation on each factor `(t, v)`; WP-A2's `logShellMap_eq_or`),
  `μ^log(r · S) = μ^log(S)` (proved: `r` maps the summand `c ∘ r.perm` isometrically onto the
  summand `c`, and the weights are permutation invariant). This contains "invariant with respect to
  permutations of `A`". **`arcPacketVol_neg`**: invariance under `−1` (the `{±1}` of the
  identifications of a factor, IUT III, Prop. 1.2 (vii)).

## What this depends on, and what is not done

* The construction depends on the input only through `|V^arc|`, the multiplicities of the places of
  `F_mod` at `∞` and the length `j + 1` of the capsule: in the model coordinates it is the same for
  every procession (as `arcIntegral`). That the readings of a procession differ by an
  `ArcReading` is WP-A2's `logShellMap_eq_or` plus the label permutations; it is not formalised as
  a statement about maps out of WP-A2's `ArcLogShell` (as in `ArcPacket.lean`).
* The normalisation is relative to the **mono-analytic** integral structure `I` (`μ^log(I) = 0`).
  The paper normalises the *local holomorphic* integral structure `O` (product of the unit discs of
  the direct summand fields of `⊗_t ℂ ≅ ⊕ ℂ`) to `0`; the two differ by an additive quantity, the
  "discrepancy" of IUT III, Remark 3.9.1 (ii) (the factor `π` of `I_v = π · O_{k_v}` and the factor
  `2` of Remark 3.9.1 (ii)(a)), which is not computed here (IUT IV, §1). For one-label packets it is
  computed in `ModFrob/ArcPacketHaar.lean` (WP-ARC3): `⊕_v O_{K_v}` has packet log-volume `−log π`.
* The "radial log-volume" of [AbsTopIII] Prop 5.7 (ii) is not formalised; we use the Lebesgue
  log-volume divided by the real dimension, which has the normalisation stated in the paper
  ("multiplication by `e` adds `1`") **(verify)** that the two agree.
* As in WP-RAW2, the log-volume is defined on all subsets (the paper: on `M(−)`, compact closures of
  nonempty open subsets); the scaling law is stated under positivity and finiteness hypotheses.
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open MeasureTheory Metric NumberField Module PrimeStrip
open scoped Pointwise

variable {D : InitialThetaData.{0}}

/-! ### The summands `⊗_t ℂ_{c t}` -/

/-- **A summand `⊗_{t ≤ j} ℂ_{c t}`** of the archimedean packet, as a real Euclidean space with the
orthonormal basis of tensors of the coordinates `(re, im)`. -/
abbrev ArcSummand (j : ℕ) : Type := EuclideanSpace ℝ (Fin (j + 1) → Fin 2)

/-- The basis vector of `ArcPkt D j` of the summand `c` with coordinates `e`. -/
def arcMk {j : ℕ} (c : Fin (j + 1) → Varc D) (e : Fin (j + 1) → Fin 2) : ArcIdx D j :=
  fun t => (c t, e t)

lemma arcMk_injective {j : ℕ} (c : Fin (j + 1) → Varc D) : Function.Injective (arcMk c) :=
  fun _ _ h => funext fun t => (Prod.ext_iff.1 (congrFun h t)).2

/-- **The projection to the summand `c`.** -/
def arcProj {j : ℕ} (c : Fin (j + 1) → Varc D) : ArcPkt D j →ₗ[ℝ] ArcSummand j where
  toFun y := WithLp.toLp 2 fun e => y (arcMk c e)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma arcProj_apply {j : ℕ} (c : Fin (j + 1) → Varc D) (y : ArcPkt D j)
    (e : Fin (j + 1) → Fin 2) : arcProj c y e = y (arcMk c e) := rfl

/-- The extension by zero of an element of the summand `c`. -/
def arcExt {j : ℕ} (c : Fin (j + 1) → Varc D) (z : ArcSummand j) : ArcPkt D j := by
  classical
  exact WithLp.toLp 2 fun c' => if h : ∀ t, (c' t).1 = c t then z (fun t => (c' t).2) else 0

lemma arcProj_arcExt {j : ℕ} (c : Fin (j + 1) → Varc D) (z : ArcSummand j) :
    arcProj c (arcExt c z) = z := by
  ext e
  simp [arcExt, arcMk]

lemma norm_sq_arcProj_le {j : ℕ} (c : Fin (j + 1) → Varc D) (y : ArcPkt D j) :
    ‖arcProj c y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [arcProj_apply]
  rw [← Finset.sum_image (f := fun c' => y c' ^ 2) (s := Finset.univ)
    (fun _ _ _ _ h => arcMk_injective c h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    fun _ _ _ => sq_nonneg _

lemma norm_sq_arcExt {j : ℕ} (c : Fin (j + 1) → Varc D) (z : ArcSummand j) :
    ‖arcExt c z‖ ^ 2 = ‖z‖ ^ 2 := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simp only [arcExt, PiLp.toLp_apply]
  have h1 : ∀ c' : ArcIdx D j, (if h : ∀ t, (c' t).1 = c t then z (fun t => (c' t).2) else 0) ^ 2
      = if c' ∈ Finset.image (arcMk c) Finset.univ then z (fun t => (c' t).2) ^ 2 else 0 := by
    intro c'
    by_cases h : ∀ t, (c' t).1 = c t
    · have hm : c' ∈ Finset.image (arcMk c) Finset.univ :=
        Finset.mem_image.2 ⟨fun t => (c' t).2, Finset.mem_univ _,
          funext fun t => Prod.ext (h t).symm rfl⟩
      rw [dif_pos h, if_pos hm]
    · have hm : c' ∉ Finset.image (arcMk c) Finset.univ := by
        rintro hm
        obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hm
        exact h fun t => rfl
      rw [dif_neg h, if_neg hm, sq, zero_mul]
  simp only [h1]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_image (fun e _ e' _ h => arcMk_injective c h)]
  rfl

lemma norm_arcProj_le {j : ℕ} (c : Fin (j + 1) → Varc D) (y : ArcPkt D j) :
    ‖arcProj c y‖ ≤ ‖y‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (norm_sq_arcProj_le c y)

lemma norm_arcExt {j : ℕ} (c : Fin (j + 1) → Varc D) (z : ArcSummand j) :
    ‖arcExt c z‖ = ‖z‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (norm_sq_arcExt c z)

/-- **The projection of the integral structure `I(S_j; D⊢_∞)` to the summand `c` is the unit ball
of the summand** (proved: the projection does not increase the norm, and the extension by zero is
isometric). -/
theorem arcProj_image_arcIntegral {j : ℕ} (c : Fin (j + 1) → Varc D) :
    arcProj c '' arcIntegral D j = closedBall 0 1 := by
  ext z
  simp only [arcIntegral, Set.mem_image, mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (norm_arcProj_le c y).trans hy
  · intro hz
    exact ⟨arcExt c z, (norm_arcExt c z).trans_le hz, arcProj_arcExt c z⟩

/-! ### Log-volumes of the summands -/

/-- **The normalised log-volume of the projection of `S` to the summand `c`**:
`log (μ(proj_c S) / μ(proj_c I)) / dim_ℝ ⊗_t ℂ` (the archimedean analogue of `componentVol`). -/
def arcComponentVol {j : ℕ} (c : Fin (j + 1) → Varc D) (S : Set (ArcPkt D j)) : ℝ :=
  Real.log ((volume (arcProj c '' S)).toReal / (volume (arcProj c '' arcIntegral D j)).toReal) /
    finrank ℝ (ArcSummand j)

lemma volume_closedBall_summand_pos (j : ℕ) :
    0 < (volume (closedBall (0 : ArcSummand j) 1)).toReal :=
  ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne'
    (isCompact_closedBall _ _).measure_lt_top.ne

/-- **Scaling law of a summand**: `arcComponentVol c (r · S) = arcComponentVol c S + log r` for
`r > 0`, if `proj_c S` has positive finite measure. -/
theorem arcComponentVol_smul {j : ℕ} (c : Fin (j + 1) → Varc D) (S : Set (ArcPkt D j))
    {r : ℝ} (hr : 0 < r) (h0 : volume (arcProj c '' S) ≠ 0) (hT : volume (arcProj c '' S) ≠ ⊤) :
    arcComponentVol c (r • S) = arcComponentVol c S + Real.log r := by
  have hd : (0 : ℝ) < finrank ℝ (ArcSummand j) := by exact_mod_cast finrank_pos
  have hS : 0 < (volume (arcProj c '' S)).toReal := ENNReal.toReal_pos h0 hT
  have hI := volume_closedBall_summand_pos j
  unfold arcComponentVol
  rw [image_smul_set, Measure.addHaar_smul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), abs_of_pos (pow_pos hr _),
    arcProj_image_arcIntegral, mul_div_assoc,
    Real.log_mul (by positivity) (div_pos hS hI).ne', Real.log_pow, add_div, add_comm]
  congr 1
  field_simp

/-! ### The normalised weights (IUT III, Remark 3.1.1 (ii), (iii)) -/

/-- **The weight `[(F_mod)_w : ℝ] / [F_mod : ℚ]` of a place `w ∈ V^arc`.** -/
def arcPlaceWt (w : Varc D) : ℝ :=
  (w.mult : ℝ) / finrank ℚ (↥(fieldOfModuli D.F D.E))

/-- **The normalised weight of the summand `⊗_t ℂ_{c t}`**: `∏_t arcPlaceWt (c t)`. -/
def arcSummandWeight {j : ℕ} (c : Fin (j + 1) → Varc D) : ℝ := ∏ t, arcPlaceWt (c t)

lemma arcPlaceWt_nonneg (w : Varc D) : 0 ≤ arcPlaceWt w := by
  unfold arcPlaceWt; positivity

/-- **The weights of the places at `∞` sum to `1`** (`∑_w [(F_mod)_w : ℝ] = [F_mod : ℚ]`). -/
theorem sum_arcPlaceWt : ∑ w : Varc D, arcPlaceWt w = 1 := by
  simp only [arcPlaceWt, ← Finset.sum_div]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq, div_self]
  exact_mod_cast finrank_pos.ne'

/-- **The normalised weights of the summands sum to `1`.** -/
theorem sum_arcSummandWeight (j : ℕ) :
    ∑ c : Fin (j + 1) → Varc D, arcSummandWeight c = 1 := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin (j + 1) => (Finset.univ : Finset (Varc D)))
    (fun _ v => arcPlaceWt v)
  rw [Fintype.piFinset_univ] at h
  rw [show (∑ c : Fin (j + 1) → Varc D, arcSummandWeight c) = _ from h.symm]
  simp [sum_arcPlaceWt]

theorem arcSummandWeight_comp {j : ℕ} (c : Fin (j + 1) → Varc D) (π : Equiv.Perm (Fin (j + 1))) :
    arcSummandWeight (c ∘ π) = arcSummandWeight c :=
  Equiv.prod_comp π fun t => arcPlaceWt (c t)

/-! ### Packet- and procession-normalised log-volumes -/

variable (D) in
/-- **The packet-normalised log-volume** `μ^log_{A,∞}(S) = ∑_c w(c) · μ^log_c(S)` of a region `S`
of the archimedean packet `log(S_j; D⊢_∞)` (IUT III, Prop 3.9 (i), (ii) at `v_ℚ = ∞`). -/
def arcPacketVol (j : ℕ) (S : Set (ArcPkt D j)) : ℝ :=
  ∑ c : Fin (j + 1) → Varc D, arcSummandWeight c * arcComponentVol c S

/-- **`μ^log(I(S_j; D⊢_∞)) = 0`. By definition** (the normalisation is built into
`arcComponentVol`). -/
theorem arcPacketVol_arcIntegral (j : ℕ) : arcPacketVol D j (arcIntegral D j) = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  have hI := volume_closedBall_summand_pos j
  rw [arcComponentVol, arcProj_image_arcIntegral, div_self hI.ne', Real.log_one, zero_div,
    mul_zero]

/-- **The packet-normalisation** (IUT III, Prop 3.9 (i)): `μ^log(r · S) = μ^log(S) + log r` for
`r > 0` (multiplication by `e` adds `1`), for regions whose projections to the summands have
positive finite measure (proved). -/
theorem arcPacketVol_smul (j : ℕ) (S : Set (ArcPkt D j)) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ c, volume (arcProj c '' S) ≠ 0) (hT : ∀ c, volume (arcProj c '' S) ≠ ⊤) :
    arcPacketVol D j (r • S) = arcPacketVol D j S + Real.log r := by
  unfold arcPacketVol
  simp only [arcComponentVol_smul _ S hr (h0 _) (hT _), mul_add, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_arcSummandWeight, one_mul]

variable (D) in
/-- **The procession-normalised log-volume at `v_ℚ = ∞`** (IUT III, Prop 3.9 (i)): the average
over the capsules `j = 0, …, ℓ*` of the packet-normalised log-volumes. -/
def arcProcVol (S : ∀ j : Fin (lstar D + 1), Set (ArcPkt D j)) : ℝ :=
  (∑ j : Fin (lstar D + 1), arcPacketVol D j (S j)) / (lstar D + 1 : ℕ)

/-- **The procession-normalisation**: scaling every capsule's region by `r > 0` adds `log r`. -/
theorem arcProcVol_smul (S : ∀ j : Fin (lstar D + 1), Set (ArcPkt D j)) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ j c, volume (arcProj c '' S j) ≠ 0) (hT : ∀ j c, volume (arcProj c '' S j) ≠ ⊤) :
    arcProcVol D (fun j => r • S j) = arcProcVol D S + Real.log r := by
  unfold arcProcVol
  simp only [arcPacketVol_smul _ _ hr (h0 _) (hT _), Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_div]
  congr 1
  have : ((lstar D + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- `μ^log(I) = 0` for the procession (**by definition**, `arcPacketVol_arcIntegral`). -/
theorem arcProcVol_arcIntegral : arcProcVol D (fun j => arcIntegral D j) = 0 := by
  simp [arcProcVol, arcPacketVol_arcIntegral]

/-! ### Invariance under the changes of identifications -/

section SignPerm

variable {ι : Type} [Fintype ι]

/-- **A signed permutation of the coordinates** `z ↦ (s_i · z_{π i})_i`, `s_i = ±1`, as a linear
isometry of `EuclideanSpace ℝ ι`. -/
def signPerm (s : ι → ℝ) (hs : ∀ i, s i ^ 2 = 1) (π : ι ≃ ι) :
    EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toFun z := WithLp.toLp 2 fun i => s i * z (π i)
  invFun z := WithLp.toLp 2 fun i => s (π.symm i) * z (π.symm i)
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  left_inv z := by
    ext i
    simp only [Equiv.apply_symm_apply, ← mul_assoc, ← sq, hs, one_mul]
  right_inv z := by
    ext i
    simp only [Equiv.symm_apply_apply, ← mul_assoc, ← sq, hs, one_mul]
  norm_map' z := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, PiLp.toLp_apply, mul_pow, hs,
      one_mul]
    exact Fintype.sum_equiv π _ _ fun _ => rfl

/-- A linear isometry preserves the Lebesgue measure of images. -/
theorem volume_image_linearIsometryEquiv (σ : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι)
    (A : Set (EuclideanSpace ℝ ι)) : volume (σ '' A) = volume A := by
  have h := (LinearIsometryEquiv.measurePreserving σ.symm).measure_preimage_equiv
    (f := σ.symm.toMeasurableEquiv) A
  rw [← h]
  congr 1
  exact σ.toEquiv.image_eq_preimage_symm A

end SignPerm

namespace ArcReading

variable {j : ℕ} (r : ArcReading D j)

/-- The signed permutation of the summand `c` induced by `r`. -/
def summandMap (c : Fin (j + 1) → Varc D) : ArcSummand j ≃ₗᵢ[ℝ] ArcSummand j :=
  signPerm (fun e => r.signAt (arcMk c e)) (fun _ => r.signAt_sq _)
    (r.perm.symm.arrowCongr (Equiv.refl _))

/-- **`r` maps the summand `c ∘ r.perm` onto the summand `c`** by a signed permutation. -/
theorem arcProj_act (c : Fin (j + 1) → Varc D) (y : ArcPkt D j) :
    arcProj c (r.act y) = r.summandMap c (arcProj (c ∘ r.perm) y) := by
  ext e
  rfl

/-- **The log-volume of a summand read through `r`** (proved). -/
theorem arcComponentVol_act (c : Fin (j + 1) → Varc D) (S : Set (ArcPkt D j)) :
    arcComponentVol c (r.act '' S) = arcComponentVol (c ∘ r.perm) S := by
  unfold arcComponentVol
  have h : arcProj c '' (r.act '' S) = r.summandMap c '' (arcProj (c ∘ r.perm) '' S) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun y _ => r.arcProj_act c y
  rw [h, volume_image_linearIsometryEquiv, arcProj_image_arcIntegral,
    arcProj_image_arcIntegral]

/-- **The packet-normalised log-volume is the same through every change of identifications**
(permutations of the labels, identity or complex conjugation on each factor; proved). In
particular it is invariant under permutations of the labels (IUT III, Prop 3.9 (i)). -/
theorem arcPacketVol_act (S : Set (ArcPkt D j)) :
    arcPacketVol D j (r.act '' S) = arcPacketVol D j S := by
  unfold arcPacketVol
  simp only [arcComponentVol_act]
  refine Fintype.sum_equiv (r.perm.arrowCongr (Equiv.refl _)).symm _ _ fun c => ?_
  have hc : ((r.perm.arrowCongr (Equiv.refl (Varc D))).symm c) = c ∘ r.perm := by
    funext t; simp [Equiv.arrowCongr]
  rw [hc, arcSummandWeight_comp]

end ArcReading

/-- **Invariance under `−1`** (proved: `y ↦ −y` is a linear isometry, so `−1` acts on every
summand by a measure-preserving map). -/
theorem arcPacketVol_neg (j : ℕ) (S : Set (ArcPkt D j)) :
    arcPacketVol D j (-S) = arcPacketVol D j S := by
  unfold arcPacketVol
  refine Finset.sum_congr rfl fun c _ => ?_
  unfold arcComponentVol
  have h : arcProj c '' (-S) = -(arcProj c '' S) := by
    ext z
    simp only [Set.mem_image, Set.mem_neg]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨-y, hy, map_neg _ _⟩
    · rintro ⟨y, hy, hz⟩
      exact ⟨-y, by rwa [neg_neg], by rw [map_neg, hz, neg_neg]⟩
  rw [h, Measure.measure_neg]

end Iut.Multiradial.LogShell
