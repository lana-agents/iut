/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Iut.Multiradial.PrimeStrip.Full

/-!
# Archimedean mono-analytic tensor packets and their integral structures (MR30 WP-ARC)

IUT III, Proposition 3.2 (`references/iut3.txt`, l.5489–5590): for `v_ℚ = ∞` the tensor packet of
an `n`-capsule `{αD⊢}_{α ∈ A}` is `log(A D⊢_∞) = ⊗_{α ∈ A} ⊕_{v ∈ V^arc} log(αD⊢_v)`, and "by
regarding the mono-analytic log-shell `I_{†D⊢_v}` of Proposition 1.2, (vii), as the 'closed unit
ball' of a Hermitian metric on `log(†D⊢_v)`, and considering the induced direct sum Hermitian metric
on `log(αD⊢_{v_ℚ})`, together with the induced tensor product Hermitian metric on
`log(AD⊢_{v_ℚ})`, one obtains Hermitian metrics […] whose associated closed unit balls
`I(αD⊢_{v_ℚ})`, `I(AD⊢_{v_ℚ})` […] may be regarded as integral structures".

## What is constructed (in the coordinates of the model)

`log(D⊢_v) ≅ ℂ` through an identification of `D⊢_v` with `tmModel = (O^▷_ℂ, (0, 1])`; the
log-shell is the closed disc of radius `π` (WP-A2, `ArcLogShell.equivClosedBall`), so the
Hermitian metric with unit ball `I_{D⊢_v}` is `|z|/π`. In the coordinate `z/π`:

* `ArcPkt D j = EuclideanSpace ℝ (Fin (j+1) → V^arc × Fin 2)`: the real Hilbert space
  `⊗_{t ≤ j} ⊕_{v ∈ V^arc} ℂ` in the orthonormal basis of tensors of the coordinates `(re, im)`;
* `arcTprod x = ⊗_t (x_{t,v})_v` (elementary tensors), with **`norm_sq_arcTprod`** (proved):
  `‖⊗_t x_t‖² = ∏_t ∑_v |x_{t,v}|²`, i.e. the norm of `ArcPkt` is the tensor product of the direct
  sum metrics (the defining property of the tensor product Hermitian metric on elementary tensors);
* **`arcIntegral D j`**: the closed unit ball, the integral structure `I(S_j; D⊢_∞)` of IUT III,
  Prop. 3.2 (ii) at `v_ℚ = ∞`;
* **`ArcReading`**, **`ArcReading.act`**: a change of the identifications. Isomorphisms of
  processions permute the labels of a capsule (`perm`), and an automorphism of `D⊢_v = tmModel` acts
  on its log-shell trivially or by complex conjugation (WP-A2, `TMVdash.Iso.logShellMap_eq_or`;
  the flags `conj`). **`act_arcTprod`** (proved): `act` is the induced map on elementary tensors;
  **`norm_act`**, **`image_act_arcIntegral`** (proved): it is an isometry and maps `arcIntegral`
  onto itself. So the integral structure read through any identifications is the same set.

## What this depends on, and what is not done

* The construction depends on the input only through `|V^arc|` and the length `j + 1` of the
  capsule: in the coordinates of the model it is the same for every procession. The comparison
  "two identifications differ by an `ArcReading`" is the content of WP-A2's
  `logShellMap_eq_or` plus the label permutations; it is **not** formalised as a statement about
  the readings of a procession here (the readings are not built as maps out of WP-A2's
  `ArcLogShell`).
* That `ArcPkt` with `arcTprod` is *the* tensor product (universal property) is not formalised;
  only the values of the norm on elementary tensors are proved.
* Log-volumes at `V^arc` (IUT III, Prop. 3.9 (i), the archimedean part) are in
  `LogShell/ArcPacketVol.lean` (WP-ARC2).
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open PrimeStrip

variable (D : InitialThetaData.{0})

/-- The index set of the orthonormal basis of `⊗_{t ≤ j} ⊕_{v ∈ V^arc} ℂ` over `ℝ`. -/
abbrev ArcIdx (j : ℕ) : Type := Fin (j + 1) → Varc D × Fin 2

/-- **The archimedean tensor packet `log(S_j; D⊢_∞) = ⊗_{t ≤ j} ⊕_{v ∈ V^arc} log(D⊢_v)`** in the
coordinates of the model (`log(D⊢_v) ≅ ℂ`, coordinate `z/π`), as a real Hilbert space. -/
abbrev ArcPkt (j : ℕ) : Type := EuclideanSpace ℝ (ArcIdx D j)

variable {D}

/-- The real coordinates `(re z, im z)`. -/
def coordC (z : ℂ) : Fin 2 → ℝ := ![z.re, z.im]

lemma sum_coordC_sq (z : ℂ) : ∑ i, coordC z i ^ 2 = ‖z‖ ^ 2 := by
  rw [Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]
  simp only [coordC, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- **The direct sum Hermitian metric** on `⊕_{v ∈ V^arc} ℂ`. -/
def factorNorm (y : Varc D → ℂ) : ℝ := √(∑ v, ‖y v‖ ^ 2)

/-- **The elementary tensor `⊗_t (x_{t,v})_v`** of `ArcPkt`. -/
def arcTprod {j : ℕ} (x : Fin (j + 1) → Varc D → ℂ) : ArcPkt D j :=
  WithLp.toLp 2 fun c => ∏ t, coordC (x t (c t).1) (c t).2

/-- **The norm of `ArcPkt` is the tensor product of the direct sum metrics** (proved):
`‖⊗_t x_t‖² = ∏_t ‖x_t‖²`. -/
theorem norm_sq_arcTprod {j : ℕ} (x : Fin (j + 1) → Varc D → ℂ) :
    ‖arcTprod x‖ ^ 2 = ∏ t, factorNorm (x t) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [arcTprod, factorNorm]
  have h : ∀ t, √(∑ v, ‖x t v‖ ^ 2) ^ 2 = ∑ p : Varc D × Fin 2, coordC (x t p.1) p.2 ^ 2 := by
    intro t
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun v _ => (sum_coordC_sq _).symm
  simp only [h, Finset.prod_univ_sum, ← Finset.prod_pow]
  rfl

theorem norm_arcTprod {j : ℕ} (x : Fin (j + 1) → Varc D → ℂ) :
    ‖arcTprod x‖ = ∏ t, factorNorm (x t) := by
  have h := norm_sq_arcTprod x
  rw [Finset.prod_pow] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)).1 h

variable (D) in
/-- **The integral structure `I(S_j; D⊢_∞)`** (IUT III, Prop. 3.2 (ii) at `v_ℚ = ∞`): the closed
unit ball of the tensor product Hermitian metric. -/
def arcIntegral (j : ℕ) : Set (ArcPkt D j) := Metric.closedBall 0 1

/-- An elementary tensor lies in `I(S_j; D⊢_∞)` iff the product of the norms of its factors is
at most `1` (proved). -/
theorem arcTprod_mem_arcIntegral_iff {j : ℕ} (x : Fin (j + 1) → Varc D → ℂ) :
    arcTprod x ∈ arcIntegral D j ↔ ∏ t, factorNorm (x t) ≤ 1 := by
  rw [arcIntegral, Metric.mem_closedBall, dist_zero_right, norm_arcTprod]

/-! ### Changes of the identifications -/

variable (D) in
/-- **A change of the identifications** of the factors of a capsule: a permutation of the labels
and, for each label and place, the identity or complex conjugation (the two ways an automorphism
of `tmModel` acts on its log-shell, WP-A2 `TMVdash.Iso.logShellMap_eq_or`). -/
structure ArcReading (j : ℕ) where
  /-- The permutation of the labels. -/
  perm : Equiv.Perm (Fin (j + 1))
  /-- Complex conjugation (`true`) or the identity (`false`) on the factor `(t, v)`. -/
  conj : Fin (j + 1) → Varc D → Bool

namespace ArcReading

variable {j : ℕ} (r : ArcReading D j)

/-- The sign by which `r` multiplies the basis vector `c`. -/
def signAt (c : ArcIdx D j) : ℝ :=
  ∏ t, if r.conj t (c t).1 = true ∧ (c t).2 = 1 then -1 else 1

lemma signAt_sq (c : ArcIdx D j) : r.signAt c ^ 2 = 1 := by
  rw [signAt, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun t _ => by split_ifs <;> norm_num

/-- **The action of a change of identifications on the packet**. -/
def act (y : ArcPkt D j) : ArcPkt D j :=
  WithLp.toLp 2 fun c => r.signAt c * y (c ∘ r.perm)

/-- The factors of `x` read through `r`: label `s` comes from label `r.perm⁻¹ s`, conjugated where
`r.conj` says so. -/
def readFactors (x : Fin (j + 1) → Varc D → ℂ) : Fin (j + 1) → Varc D → ℂ :=
  fun s v => if r.conj s v then (starRingEnd ℂ) (x (r.perm.symm s) v) else x (r.perm.symm s) v

lemma coordC_ite (b : Bool) (z : ℂ) (i : Fin 2) :
    (if b = true ∧ i = 1 then (-1 : ℝ) else 1) * coordC z i =
      coordC (if b then (starRingEnd ℂ) z else z) i := by
  fin_cases i <;> cases b <;> simp [coordC]

/-- **`act` is the induced map on elementary tensors** (proved). -/
theorem act_arcTprod (x : Fin (j + 1) → Varc D → ℂ) :
    r.act (arcTprod x) = arcTprod (r.readFactors x) := by
  ext c
  change r.signAt c * (∏ t, coordC (x t ((c ∘ r.perm) t).1) ((c ∘ r.perm) t).2) =
    ∏ s, coordC (r.readFactors x s (c s).1) (c s).2
  have h2 : ∏ t, coordC (x t ((c ∘ r.perm) t).1) ((c ∘ r.perm) t).2 =
      ∏ s, coordC (x (r.perm.symm s) (c s).1) (c s).2 :=
    Fintype.prod_equiv r.perm _ _ fun t => by simp
  rw [h2, signAt, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun s _ => coordC_ite _ _ _

/-- The reindexing `c ↦ c ∘ r.perm` of the basis. -/
def permIdx : ArcIdx D j ≃ ArcIdx D j where
  toFun c := c ∘ r.perm
  invFun c := c ∘ r.perm.symm
  left_inv c := funext fun t => by simp
  right_inv c := funext fun t => by simp

/-- **`act` is an isometry** (proved). -/
theorem norm_act (y : ArcPkt D j) : ‖r.act y‖ = ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [EuclideanSpace.real_norm_sq_eq, act]
  simp only [mul_pow, signAt_sq, one_mul]
  exact Fintype.sum_equiv r.permIdx _ _ fun _ => rfl

/-- **The integral structure read through any change of identifications is the same set**
(proved: `act` is a bijective isometry). -/
theorem image_act_arcIntegral : r.act '' arcIntegral D j = arcIntegral D j := by
  ext y
  simp only [arcIntegral, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rwa [norm_act]
  · intro hy
    let z : ArcPkt D j := WithLp.toLp 2 fun c => r.signAt (c ∘ r.perm.symm) * y (c ∘ r.perm.symm)
    have hz : r.act z = y := by
      ext c
      simp only [act, z, PiLp.toLp_apply]
      have hc : (c ∘ r.perm) ∘ r.perm.symm = c := funext fun t => by simp
      rw [hc, ← mul_assoc, ← sq, signAt_sq, one_mul]
    refine ⟨z, ?_, hz⟩
    rwa [← r.norm_act z, hz]

end ArcReading

end Iut.Multiradial.LogShell
