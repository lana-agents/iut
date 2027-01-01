/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.Region
import Iut.Multiradial.LogLink.Arc
import Iut.Multiradial.LogShell.ArcIsmPacket

/-!
# Upper semi-compatibility at `V^arc`: the surjections "↠" (MR30 Phase I, WP-GAP6)

IUT III, Theorem 3.11 (ii), (Ind3) (`references/iut3.txt` l.9150–9157): "as one varies `m ∈ ℤ`,
the isomorphisms of (a) are 'upper semi-compatible', relative to the log-links of the `n`-th column
[…], in a sense that involves certain natural inclusions '⊆' at `v_ℚ ∈ V^non_ℚ` and certain natural
surjections '↠' at `v_ℚ ∈ V^arc_ℚ` — cf. Proposition 3.5, (ii), (a), (b), for more details."

IUT III, Proposition 3.5 (ii)(b) (l.5926–5945): "(Archimedean Primes) For `v_ℚ ∈ V^arc_ℚ`, the
closed unit ball `I(S^±_{j+1}F(n,◦D≻)_{v_ℚ})` […] contains the image, via the tensor product, over
`|t| ∈ {0, …, j}`, of the [relevant] Kummer isomorphisms of (i), of both (1) the groups of units
`(Ψ_cns(n,mF≻)_{|t|})^×_v`, for `V ∋ v | v_ℚ`, and (2) the closed balls of radius `π` inside
`(Ψ_cns(n,mF≻)_{|t|})^gp_v` […]. Here, we recall from the discussion of Remark 1.2.2, (ii), (iii),
that, if we regard each log-link as a correspondence that only concerns the units that appear in
its domain [cf. Remark 1.1.1], then a closed ball as in (2) contains, for each `m′ ≥ 1`, a subset
that surjects, via the `m′`-th iterate of the log-link of the `n`-th column […], onto the subset of
the group of units `(Ψ_cns(n,m−m′F≻)_{|t|})^×_v` on which this iterate is defined."

## The archimedean log-link, read in `ℂ`

At `v ∈ V^arc` the log-link `†F_v → log(†F_v)` of IUT III, Definition 1.1 (ii) (l.1372–1420)
identifies `Ψ^gp_{log(†F_v)}` with the universal covering `Ψ^∼_{†F_v}` of `Ψ^gp_{†F_v}`, the
covering map being `exp`. Read in `ℂ` (through an isomorphism `ψ` of the Aut-holomorphic space with
a once-punctured torus, `LogLink.kummerRead`; WP-MR26) it is `exp : ℂ → ℂ^×`, and the units
`Ψ^×` are the unit circle. As a correspondence that only concerns the units in its domain, the
`m′`-th iterate of the log-link of a column therefore relates an element `z` of `Ψ^gp` at the
vertex `(n, m)` with the unit `exp^[m′] z` at `(n, m − m′)` **provided** every intermediate value
`exp^[i] z`, `1 ≤ i ≤ m′`, is a unit (`ArcChain m′ z`). `arcIterDom m′` is the set of units at
`(n, m − m′)` on which the iterate is defined.

The universal covering of the units of `A_{†D_v}` is not constructed in the library (`Arc.lean`,
"Remaining debts"), so the log-links of the column enter here **only in these coordinates**: the
readings of the vertices `(n, m)` and `(n, m − m′)` are not compared through elements of WP-Λ's
vertical arrows. Two readings of one constituent differ by `id` or complex conjugation
(`arcTransition_eq_id_or_conj`), and everything stated here is stable under conjugation
(`conj_mem_arcIterDom`, `arcChain_conj`), so it does not depend on the reading.

## Results (all proved; no input from the hypothesis of `thm311`)

* **`exp_iterate_closedBall_arcChain`** (Prop. 3.5 (ii)(b), the surjection clause, in `ℂ`): for
  every `m′ ≥ 1` the closed ball of radius `π` contains a subset (its points `z` with
  `ArcChain m′ z`) that the `m′`-th iterate maps **onto** `arcIterDom m′`. Content: the last
  logarithm can be taken principal, `‖log u‖ ≤ π` for `‖u‖ = 1`.
* **`arcIterDom_one`**: `arcIterDom 1` is the whole unit circle (the first iterate is defined on all
  units: every unit has a logarithm in `[−πi, πi]`). **`arcIterDom_two`**: `arcIterDom 2 =
  {exp i, exp (−i)}`. **`arcIterDom_eq_empty`**: for `m′ ≥ 3` the iterate is defined on **no** unit
  (`exp(±i)` has real part `cos 1 ≠ 0`, so it is not the exponential of a unit). So the surjection
  clause has content for `m′ = 1, 2` only and is vacuous for `m′ ≥ 3`; the paper does not say this.
* **`mkAt_single_mem_arcIntegralAt`** (Prop. 3.5 (ii)(b)(1), (2), in the coordinates of the model):
  an elementary tensor `⊗_t x_t` of the genuine packet `log(S_j; P_∞)` of a procession `P`, with
  `x_t` supported at one place `w_t ∈ V^arc` and of absolute value `≤ π` (e.g. a unit, or a point of
  the closed ball of radius `π`), read in the coordinate `z/π` of WP-ARC, lies in the integral
  structure `I(S_j; P_∞)` (WP-RAW4's `arcIntegralAt`). A tensor-norm computation
  (`norm_arcTprod`).
* **`thm311_ii_b_arcIterate`**, **`thm311_ii_b_arcPacket`**: the two statements at the vertices of
  the `n`-th column of WP-Λ's lattice (the Kummer readings of the units of the arc constituent of
  the `F`-prime-strip with label `t` at `(n, m − m′)`), and at the procession `Prc(n,∘D⊢_T)` of the
  raw output.

## What is not asserted

* The Kummer isomorphism of (i) at `V^arc` from the `F`-prime-strips of the column to the packets of
  `Prc(n,∘D⊢_T)` is **not** constructed: (1), (2) are stated for elementary tensors of complex
  numbers of absolute value `≤ π`, not for images of the genuine units under a map of strips.
* The iterate is the `ℂ`-reading `exp^[m′]` (see above); it is not built from elements of the
  vertical arrows, and every vertex of WP-Λ's lattice carries the same Hodge theater
  (`ht D a = HT.ofThetaData D`, **by definition**), so nothing distinguishes the vertices.
* `R^ss`, the log-volumes at `V^arc` as `m` varies (IUT III Rem. 3.9.4 (vi)) and the (Ind3) `⊆` at
  `V^non` are not touched here (the latter is `thm311_ii_a_packet`).
-/

noncomputable section

namespace Iut.Multiradial

open Complex Metric PrimeStrip
open scoped ComplexConjugate

namespace LogLink

/-! ### The iterates of the archimedean log-link, read in `ℂ` -/

/-- **`z` starts a chain of the `m′`-th iterate of the archimedean log-link**: every value
`exp^[i] z`, `1 ≤ i ≤ m′`, is a unit (absolute value `1`), i.e. lies in the domain of the next
log-link (IUT III, Remark 1.1.1: the log-link is a correspondence that only concerns units). -/
def ArcChain (m' : ℕ) (z : ℂ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ m' → ‖Complex.exp^[i] z‖ = 1

/-- **The units on which the `m′`-th iterate of the archimedean log-link is defined** (read in
`ℂ`): the values `exp^[m′] z` of chains `ArcChain m′ z`. -/
def arcIterDom (m' : ℕ) : Set ℂ :=
  Complex.exp^[m'] '' {z | ArcChain m' z}

theorem exp_iterate_succ_log_exp (z : ℂ) (i : ℕ) :
    Complex.exp^[i + 1] (Complex.log (Complex.exp z)) = Complex.exp^[i + 1] z := by
  rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
    Complex.exp_log (Complex.exp_ne_zero z)]

/-- **IUT III, Proposition 3.5 (ii)(b), the surjection clause, read in `ℂ`** (proved): for every
`m′ ≥ 1`, the closed ball of radius `π` contains a subset (the `z` with `ArcChain m′ z`) which the
`m′`-th iterate of the log-link maps **onto** the units on which this iterate is defined. -/
theorem exp_iterate_closedBall_arcChain {m' : ℕ} (hm : 1 ≤ m') :
    Complex.exp^[m'] '' {z | z ∈ closedBall (0 : ℂ) Real.pi ∧ ArcChain m' z} = arcIterDom m' := by
  apply Set.Subset.antisymm
  · exact Set.image_mono fun z hz => hz.2
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨k, rfl⟩ : ∃ k, m' = k + 1 := ⟨m' - 1, by omega⟩
  have h1 : ‖Complex.exp z‖ = 1 := by simpa using hz 1 le_rfl hm
  refine ⟨Complex.log (Complex.exp z), ⟨?_, fun i hi hik => ?_⟩, exp_iterate_succ_log_exp z k⟩
  · rw [mem_closedBall, dist_zero_right]
    exact Iut.LogLink.norm_log_le_pi h1
  · obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [exp_iterate_succ_log_exp]
    exact hz _ hi hik

theorem norm_exp_eq_one_iff (w : ℂ) : ‖Complex.exp w‖ = 1 ↔ w.re = 0 := by
  rw [Complex.norm_exp, Real.exp_eq_one_iff]

/-- A unit with real part `0` is `i` or `−i`. -/
theorem eq_I_or_neg_I {w : ℂ} (hw : ‖w‖ = 1) (hre : w.re = 0) : w = I ∨ w = -I := by
  have h : w.im * w.im = 1 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply, hre] at this
    linarith
  rcases mul_self_eq_one_iff.mp h with h1 | h1
  · exact Or.inl (Complex.ext (by simp [hre]) (by simp [h1]))
  · exact Or.inr (Complex.ext (by simp [hre]) (by simp [h1]))

/-- **The first iterate is defined on every unit** (proved): `arcIterDom 1` is the unit circle. -/
theorem arcIterDom_one : arcIterDom 1 = sphere (0 : ℂ) 1 := by
  ext u
  rw [mem_sphere_zero_iff_norm]
  refine ⟨?_, fun hu => ⟨Complex.log u, fun i hi hi1 => ?_, ?_⟩⟩
  · rintro ⟨z, hz, rfl⟩
    exact hz 1 le_rfl le_rfl
  · have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hu
      exact zero_ne_one hu
    obtain rfl : i = 1 := le_antisymm hi1 hi
    simpa [Complex.exp_log hu0] using hu
  · have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hu
      exact zero_ne_one hu
    simp [Complex.exp_log hu0]

/-- The middle value of a chain of length `2` is `±i`. -/
theorem exp_eq_I_or_neg_I_of_arcChain {z : ℂ} {m' : ℕ} (hz : ArcChain m' z) {i : ℕ} (hi : 1 ≤ i)
    (him : i + 1 ≤ m') : Complex.exp^[i] z = I ∨ Complex.exp^[i] z = -I := by
  refine eq_I_or_neg_I (hz i hi (by omega)) ?_
  rw [← norm_exp_eq_one_iff, ← Function.iterate_succ_apply' Complex.exp]
  exact hz (i + 1) (by omega) him

/-- **The second iterate is defined exactly on `exp(±i)`** (proved). -/
theorem arcIterDom_two : arcIterDom 2 = {Complex.exp I, Complex.exp (-I)} := by
  ext u
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply']
    rcases exp_eq_I_or_neg_I_of_arcChain hz le_rfl le_rfl with h | h <;>
      rw [Function.iterate_one] at h <;> simp [h]
  · have key : ∀ w : ℂ, w = I ∨ w = -I → Complex.exp w ∈ arcIterDom 2 := by
      intro w hw
      have hw1 : ‖w‖ = 1 := by rcases hw with rfl | rfl <;> simp
      have hw0 : w ≠ 0 := by
        intro h
        rw [h, norm_zero] at hw1
        exact zero_ne_one hw1
      refine ⟨Complex.log w, fun i hi hi2 => ?_, ?_⟩
      · interval_cases i
        · simpa [Complex.exp_log hw0] using hw1
        · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
            Complex.exp_log hw0, norm_exp_eq_one_iff]
          rcases hw with rfl | rfl <;> simp
      · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one,
          Complex.exp_log hw0]
    rintro (rfl | rfl)
    · exact key I (Or.inl rfl)
    · exact key (-I) (Or.inr rfl)

/-- **For `m′ ≥ 3` the `m′`-th iterate is defined on no unit** (proved): the value `exp(±i)` of a
chain of length `2` has real part `cos 1 ≠ 0`, so it is not the logarithm of a unit. -/
theorem arcIterDom_eq_empty {m' : ℕ} (hm : 3 ≤ m') : arcIterDom m' = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 ?_
  rintro _ ⟨z, hz, -⟩
  have h1 := exp_eq_I_or_neg_I_of_arcChain hz (i := 1) le_rfl (by omega)
  have h2 := exp_eq_I_or_neg_I_of_arcChain hz (i := 2) (by omega) (by omega)
  rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply'] at h2
  have hre : (Complex.exp (Complex.exp^[1] z)).re = Real.cos 1 := by
    rcases h1 with h | h <;> rw [h] <;> simp [Complex.exp_re]
  have hcos : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_gt_three]⟩
  rcases h2 with h | h <;> rw [h] at hre <;> simp at hre <;> linarith

theorem exp_iterate_conj (i : ℕ) (z : ℂ) :
    Complex.exp^[i] (conj z) = conj (Complex.exp^[i] z) := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      Complex.exp_conj]

/-- Chains are stable under complex conjugation (the change of reading, `arcTransition`). -/
theorem arcChain_conj {m' : ℕ} {z : ℂ} (hz : ArcChain m' z) : ArcChain m' (conj z) :=
  fun i hi him => by rw [exp_iterate_conj, Complex.norm_conj]; exact hz i hi him

/-- `arcIterDom` is stable under complex conjugation, so it does not depend on the reading. -/
theorem conj_mem_arcIterDom {m' : ℕ} {u : ℂ} (hu : u ∈ arcIterDom m') : conj u ∈ arcIterDom m' := by
  obtain ⟨z, hz, rfl⟩ := hu
  exact ⟨conj z, arcChain_conj hz, exp_iterate_conj m' z⟩

end LogLink

/-! ### Prop. 3.5 (ii)(b)(1), (2) in the coordinates of the genuine packets -/

namespace LogShell

variable {D : InitialThetaData.{0}}

/-- **IUT III, Proposition 3.5 (ii)(b)(1), (2), in the coordinates of the model** (proved): for a
procession `P`, an identification `ψ` of its archimedean factors and complex numbers `x_{t,v}`
supported at one place `w_t ∈ V^arc` per label `t` with `|x_{t,w_t}| ≤ π` (units, of absolute value
`1`, and the points of the closed balls of radius `π`), the element of the genuine packet
`log(S_j; P_∞)` read through `ψ` as the elementary tensor `⊗_t (x_{t,v}/π)_v` (the coordinate `z/π`
of WP-ARC, in which the log-shell is the unit disc) lies in the integral structure
`I(S_j; P_∞)`. A tensor-norm computation (`norm_arcTprod`); the Kummer isomorphism from the
`F`-prime-strips is **not** involved. -/
theorem mkAt_single_mem_arcIntegralAt {P : Input D} {j : Fin (lstar D + 1)} (ψ : ArcFrames P j)
    (x : Fin (j + 1) → Varc D → ℂ) (w : Fin (j + 1) → Varc D) (hx : ∀ t v, v ≠ w t → x t v = 0)
    (hxπ : ∀ t, ‖x t (w t)‖ ≤ Real.pi) :
    ArcPacket.mkAt ψ (arcTprod fun t v => x t v / Real.pi) ∈ arcIntegralAt P j := by
  rw [mem_arcIntegralAt_iff ψ, ArcPacket.eval_mkAt, arcTprod_mem_arcIntegral_iff]
  refine Finset.prod_le_one (fun t _ => Real.sqrt_nonneg _) fun t _ => ?_
  have hs : ∑ v, ‖x t v / Real.pi‖ ^ 2 = ‖x t (w t) / Real.pi‖ ^ 2 :=
    Finset.sum_eq_single (w t) (fun v _ hv => by rw [hx t v hv]; simp) (by simp)
  rw [factorNorm, hs, Real.sqrt_sq (norm_nonneg _), norm_div, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  exact (div_le_one Real.pi_pos).2 (hxπ t)

end LogShell

/-! ### At the vertices of the `n`-th column and at `Prc(n,∘D⊢_T)` -/

namespace Kummer

open Iut.Frobenioid Iut.AutHol

variable (D : InitialThetaData.{0})

/-- **IUT III, Proposition 3.5 (ii)(b), the surjection clause, at the vertex `(n, m − m′)` of the
`n`-th column** (proved): for every unit `e` of the arc constituent at `v ∈ V^arc` of the
`F`-prime-strip with label `t` at `(n, m − m′)` whose Kummer image (read through any `ψ`) lies in
the set `arcIterDom m′` on which the `m′`-th iterate is defined, there is `z` in the closed ball of
radius `π` (at `(n, m)`) which the iterate relates to it. The iterate is the `ℂ`-reading
`exp^[m′]` (see the module docstring); the statement holds for every `F`-prime-strip alike (every
vertex carries the same Hodge theater by definition). -/
theorem thm311_ii_b_arcIterate (n m : ℤ) (t : ZMod D.ℓ) (v : Varc D) (m' : ℕ) (hm : 1 ≤ m')
    {L : PeriodPair}
    {ψ : (((ht D (n, m - m')).FT (labelAt (ht D (n, m - m')) t)).arc v).X.S.X ≃ₜ Ell.punct L}
    (hψ : AutHol.IsIso (((ht D (n, m - m')).FT (labelAt (ht D (n, m - m')) t)).arc v).X.S.A
      (Ell.ellStr L) ψ)
    (p : (((ht D (n, m - m')).FT (labelAt (ht D (n, m - m')) t)).arc v).X.S.X)
    (A : (((ht D (n, m - m')).FT (labelAt (ht D (n, m - m')) t)).arc v).X.F.C)
    (hA : IsIsotropic (((ht D (n, m - m')).FT (labelAt (ht D (n, m - m')) t)).arc v).X.F.P A)
    (e : Orhd (((ht D (n, m - m')).FT (labelAt (ht D (n, m - m')) t)).arc v).X.F.P A)
    (he : LogLink.kummerRead _ hψ p A hA e ∈ LogLink.arcIterDom m') :
    ∃ z ∈ closedBall (0 : ℂ) Real.pi, LogLink.ArcChain m' z ∧
      Complex.exp^[m'] z = LogLink.kummerRead _ hψ p A hA e := by
  rw [← LogLink.exp_iterate_closedBall_arcChain hm] at he
  obtain ⟨z, ⟨hz, hc⟩, hze⟩ := he
  exact ⟨z, hz, hc, hze⟩

/-- **IUT III, Proposition 3.5 (ii)(b)(1), (2), at `Prc(n,∘D⊢_T)`, in coordinates** (proved): the
datum `Raw.arcIntegralRun D (coricProc D n) j` of the raw output (the integral structure
`I(S_j; ∞)`, WP-RAW4) contains every element read through an identification `ψ` as `⊗_t x_t/π`,
`x_t` supported at one place `w_t` with `|x_{t,w_t}| ≤ π`. -/
theorem thm311_ii_b_arcPacket (n : ℤ) (j : Fin (lstar D + 1))
    (ψ : LogShell.ArcFrames (coricProc D n) j)
    (x : Fin (j + 1) → Varc D → ℂ) (w : Fin (j + 1) → Varc D) (hx : ∀ t v, v ≠ w t → x t v = 0)
    (hxπ : ∀ t, ‖x t (w t)‖ ≤ Real.pi) :
    LogShell.ArcPacket.mkAt ψ (LogShell.arcTprod fun t v => x t v / Real.pi) ∈
      Raw.arcIntegralRun D (coricProc D n) j :=
  LogShell.mkAt_single_mem_arcIntegralAt ψ x w hx hxπ

/-- **IUT III, Theorem 3.11 (ii), (Ind3) at `V^arc` (the surjections "↠"), i.e. Proposition 3.5
(ii)(b), as formalised** at the `n`-th column (conjunct (ii).18 of `Thm311ii`):

1. the surjection clause read in `ℂ`: for `m′ ≥ 1`, `exp^[m′]` maps the points `z` of the closed
   ball of radius `π` with `ArcChain m′ z` **onto** `arcIterDom m′` (proved);
2. `arcIterDom 1` is the unit circle, `arcIterDom 2 = {exp i, exp (−i)}`, and `arcIterDom m′ = ∅`
   for `m′ ≥ 3` (proved; so the clause is vacuous for `m′ ≥ 3`);
3. the clause for the Kummer images (read through any `ψ`) of the units of the arc constituents of
   the `F`-prime-strips of the column (`thm311_ii_b_arcIterate`; proved, from 1);
4. (1), (2) of Prop. 3.5 (ii)(b) in the coordinates of the genuine packets of `Prc(n,∘D⊢_T)`
   (`thm311_ii_b_arcPacket`; proved, a tensor-norm computation).

Not asserted: the Kummer isomorphism from the `F`-prime-strips to the packets; the iterate built
from the vertical arrows (it is the `ℂ`-reading `exp^[m′]`); anything distinguishing the vertices. -/
def ArcUpperSemiArc (n : ℤ) : Prop :=
  (∀ m' : ℕ, 1 ≤ m' →
      Complex.exp^[m'] '' {z | z ∈ closedBall (0 : ℂ) Real.pi ∧ LogLink.ArcChain m' z} =
        LogLink.arcIterDom m') ∧
    LogLink.arcIterDom 1 = sphere (0 : ℂ) 1 ∧
    LogLink.arcIterDom 2 = {Complex.exp I, Complex.exp (-I)} ∧
    (∀ m' : ℕ, 3 ≤ m' → LogLink.arcIterDom m' = ∅) ∧
    (∀ (m : ℤ) (t : ZMod D.ℓ) (v : Varc D) (m' : ℕ), 1 ≤ m' → ∀ (L : PeriodPair)
      (ψ : (((ht D (n, m - m')).FT (labelAt (ht D (n, m - m')) t)).arc v).X.S.X ≃ₜ Ell.punct L)
      (hψ : AutHol.IsIso (((ht D (n, m - m')).FT (labelAt (ht D (n, m - m')) t)).arc v).X.S.A
        (Ell.ellStr L) ψ)
      (p : (((ht D (n, m - m')).FT (labelAt (ht D (n, m - m')) t)).arc v).X.S.X)
      (A : (((ht D (n, m - m')).FT (labelAt (ht D (n, m - m')) t)).arc v).X.F.C)
      (hA : IsIsotropic (((ht D (n, m - m')).FT (labelAt (ht D (n, m - m')) t)).arc v).X.F.P A)
      (e : Orhd (((ht D (n, m - m')).FT (labelAt (ht D (n, m - m')) t)).arc v).X.F.P A),
      LogLink.kummerRead _ hψ p A hA e ∈ LogLink.arcIterDom m' →
      ∃ z ∈ closedBall (0 : ℂ) Real.pi, LogLink.ArcChain m' z ∧
        Complex.exp^[m'] z = LogLink.kummerRead _ hψ p A hA e) ∧
    ∀ (j : Fin (lstar D + 1)) (ψ : LogShell.ArcFrames (coricProc D n) j)
      (x : Fin (j + 1) → Varc D → ℂ) (w : Fin (j + 1) → Varc D),
      (∀ t v, v ≠ w t → x t v = 0) → (∀ t, ‖x t (w t)‖ ≤ Real.pi) →
      LogShell.ArcPacket.mkAt ψ (LogShell.arcTprod fun t v => x t v / Real.pi) ∈
        Raw.arcIntegralRun D (coricProc D n) j

/-- **`ArcUpperSemiArc D n` holds** (proved; no hypothesis). -/
theorem arcUpperSemiArc (n : ℤ) : ArcUpperSemiArc D n :=
  ⟨fun _ hm => LogLink.exp_iterate_closedBall_arcChain hm, LogLink.arcIterDom_one,
    LogLink.arcIterDom_two, fun _ hm => LogLink.arcIterDom_eq_empty hm,
    fun m t v m' hm _ _ hψ p A hA e he => thm311_ii_b_arcIterate D n m t v m' hm hψ p A hA e he,
    fun j ψ x w hx hxπ => thm311_ii_b_arcPacket D n j ψ x w hx hxπ⟩

end Kummer

end Iut.Multiradial
