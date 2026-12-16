/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogLink.Prop12

/-!
# IUT III, Proposition 1.2 (iii) for all Borel sets of deep units (MR26, step 3)

`Iut/Multiradial/LogLink/Prop12.lean` proves Proposition 1.2 (iii) (compatibility of the log-link
with the radial log-volumes) at `v ∈ V^non` for the closed balls of deep units
`{‖u − 1‖ ≤ ‖2p‖}` of `K_v`. Here it is extended to **all Borel subsets** of the deep units.

The argument is general: in a second countable ultrametric normed group the closed balls of
positive radius form a π-system (two closed balls are disjoint or nested,
`closedBall_subset_of_inter`) which generates the Borel σ-algebra
(`borel_eq_generateFrom_posClosedBalls`). A map which is an isometry of a closed ball
`closedBall a ρ` onto a closed ball `closedBall b ρ` maps every closed ball inside onto a closed
ball of the same radius, so it transports the restriction of a translation-invariant measure
`μ` to `closedBall a ρ` onto its restriction to `closedBall b ρ`
(`map_restrict_eq_of_isometryOn`, uniqueness of finite measures agreeing on a generating
π-system), and preserves the measure of every Borel subset (`measure_image_of_isometryOn`; the
image is Borel by the Lusin–Souslin theorem).

## Main results

* `map_restrict_padicLog`, `measure_padicLog_image` (any complete discretely valued `k` of
  characteristic `0` with `‖p‖ < 1`, second countable): the logarithm on the deep units preserves
  every translation-invariant measure which is finite on the deep units;
* **`logLink_prop12_iii_borel`** (Proposition 1.2 (iii) at `v ∈ V^non`, all Borel sets): for every
  Borel set `A` of deep units of `K_v`, the log-link maps every `w ∈ A` to `ι(log w)` (read
  through `log(†F)_v ≅ C_v`) and `μ(log A) = μ(A)` for every translation-invariant measure `μ` on
  `K_v` which is finite on `𝒪_{K_v}` (e.g. a Haar measure); and the pushforward of `μ|_{deep}` by
  `log` is `μ|_{closedBall 0 ‖2p‖}`.

## Remaining debts (`TODO(MR26)`)

* As in `Prop12.lean`: `logLink P` is `P`-independent at `V^non` (the Kummer data of MR21); the
  statement is about the units of `K_v`, read through `ι` and the canonical Kummer isomorphism.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace LogLink

open MeasureTheory Metric Set PadicLogVolume PadicField
open Iut.Reconstruction Iut.Multiradial.PrimeStrip
open scoped Valued

/-! ### Closed balls in ultrametric groups -/

section Ultra

variable {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E]

/-- In an ultrametric space a closed ball of radius `r ≤ ρ` meeting `closedBall b ρ` lies in it. -/
theorem closedBall_subset_of_inter {y b : E} {r ρ : ℝ} (hr : r ≤ ρ)
    (h : (closedBall y r ∩ closedBall b ρ).Nonempty) : closedBall y r ⊆ closedBall b ρ := by
  obtain ⟨z, hzy, hzb⟩ := h
  intro w hw
  rw [mem_closedBall] at *
  exact (IsUltrametricDist.dist_triangle_max w z b).trans
    (max_le ((IsUltrametricDist.dist_triangle_max w y z).trans
      (max_le (hw.trans hr) ((dist_comm z y ▸ hzy).trans hr))) hzb)

/-- In an ultrametric space every point of a closed ball is a centre of it. -/
theorem closedBall_eq_of_mem {y z : E} {r : ℝ} (hz : z ∈ closedBall y r) :
    closedBall y r = closedBall z r := by
  rw [mem_closedBall] at hz
  ext w
  simp only [mem_closedBall]
  constructor
  · intro hw
    exact (IsUltrametricDist.dist_triangle_max w y z).trans (max_le hw (dist_comm z y ▸ hz))
  · intro hw
    exact (IsUltrametricDist.dist_triangle_max w z y).trans (max_le hw hz)

omit [IsUltrametricDist E] in
/-- An isometry of a set onto its image is continuous on it. -/
theorem continuousOn_of_isometryOn {f : E → E} {s : Set E}
    (hiso : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist x y) : ContinuousOn f s := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  exact ⟨ε, hε, fun {y} hy hd => by rwa [hiso y hy x hx]⟩

variable (E) in
/-- The closed balls of positive radius. -/
def posClosedBalls : Set (Set E) :=
  {s | ∃ x : E, ∃ r : ℝ, 0 < r ∧ s = closedBall x r}

/-- **The closed balls of positive radius form a π-system** (ultrametric). -/
theorem isPiSystem_posClosedBalls : IsPiSystem (posClosedBalls E) := by
  rintro _ ⟨x, r, hr, rfl⟩ _ ⟨y, s, hs, rfl⟩ hne
  rcases le_total r s with h | h
  · rw [inter_eq_left.2 (closedBall_subset_of_inter h hne)]
    exact ⟨x, r, hr, rfl⟩
  · rw [inter_eq_right.2 (closedBall_subset_of_inter h (by rwa [inter_comm]))]
    exact ⟨y, s, hs, rfl⟩

/-- The closed balls of positive radius form a basis of the topology (ultrametric). -/
theorem isTopologicalBasis_posClosedBalls :
    TopologicalSpace.IsTopologicalBasis (posClosedBalls E) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨x, r, hr, rfl⟩
    exact IsUltrametricDist.isOpen_closedBall x hr.ne'
  · intro a U ha hU
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU a ha
    exact ⟨closedBall a (ε / 2), ⟨a, ε / 2, half_pos hε, rfl⟩,
      mem_closedBall_self (half_pos hε).le,
      (closedBall_subset_ball (half_lt_self hε)).trans hball⟩

/-- **The closed balls of positive radius generate the Borel σ-algebra** (ultrametric, second
countable). -/
theorem borel_eq_generateFrom_posClosedBalls [SecondCountableTopology E] :
    borel E = MeasurableSpace.generateFrom (posClosedBalls E) :=
  borel_eq_generateFrom_of_subbasis isTopologicalBasis_posClosedBalls.eq_generateFrom

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddLeftInvariant]

/-- Closed balls of the same radius have the same measure. -/
theorem measure_closedBall_eq (x y : E) (r : ℝ) :
    μ (closedBall x r) = μ (closedBall y r) := by
  have h : closedBall x r = (fun z => (y - x) + z) ⁻¹' closedBall y r := by
    ext z
    simp only [mem_preimage, mem_closedBall, dist_eq_norm]
    rw [show y - x + z - y = z - x by abel]
  rw [h, measure_preimage_add]

variable [SecondCountableTopology E]

/-- **An isometry of `closedBall a ρ` onto `closedBall b ρ` transports `μ|_{closedBall a ρ}` onto
`μ|_{closedBall b ρ}`**, for a translation-invariant measure `μ` finite on these balls
(ultrametric, second countable). -/
theorem map_restrict_eq_of_isometryOn {f : E → E} {a b : E} {ρ : ℝ}
    (hiso : ∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ, dist (f x) (f y) = dist x y)
    (himg : f '' closedBall a ρ = closedBall b ρ) (hfin : μ (closedBall b ρ) ≠ ⊤) :
    (μ.restrict (closedBall a ρ)).map f = μ.restrict (closedBall b ρ) := by
  have hS : MeasurableSet (closedBall a ρ) := measurableSet_closedBall
  have hf : AEMeasurable f (μ.restrict (closedBall a ρ)) :=
    (continuousOn_of_isometryOn hiso).aemeasurable hS
  have hmaps : ∀ x ∈ closedBall a ρ, f x ∈ closedBall b ρ := fun x hx =>
    himg ▸ mem_image_of_mem f hx
  have hab := measure_closedBall_eq μ a b ρ
  have hpre : ∀ s, MeasurableSet s →
      (μ.restrict (closedBall a ρ)).map f s = μ (f ⁻¹' s ∩ closedBall a ρ) := fun s hs => by
    rw [Measure.map_apply_of_aemeasurable hf hs, Measure.restrict_apply' hS]
  haveI : IsFiniteMeasure ((μ.restrict (closedBall a ρ)).map f) := by
    refine ⟨?_⟩
    rw [hpre _ MeasurableSet.univ, preimage_univ, univ_inter, hab]
    exact hfin.lt_top
  refine ext_of_generate_finite _ ((BorelSpace.measurable_eq (α := E)).trans
    borel_eq_generateFrom_posClosedBalls) isPiSystem_posClosedBalls ?_ ?_
  · rintro _ ⟨y, r, -, rfl⟩
    rw [hpre _ measurableSet_closedBall, Measure.restrict_apply measurableSet_closedBall]
    by_cases hne : (closedBall y r ∩ closedBall b ρ).Nonempty
    · rcases le_or_gt ρ r with hρr | hrρ
      · -- the ball contains `closedBall b ρ`
        have hsub : closedBall b ρ ⊆ closedBall y r := by
          obtain ⟨z, hzy, hzb⟩ := hne
          rw [closedBall_eq_of_mem hzy, closedBall_eq_of_mem hzb]
          exact closedBall_subset_closedBall hρr
        rw [inter_eq_right.2 hsub, ← hab]
        congr 1
        ext x
        exact ⟨fun h => h.2, fun h => ⟨hsub (hmaps x h), h⟩⟩
      · -- the ball lies in `closedBall b ρ`, and is centred at some `f c`
        have hsub := closedBall_subset_of_inter hrρ.le hne
        obtain ⟨z, hz, -⟩ := hne
        obtain ⟨c, hc, rfl⟩ : z ∈ f '' closedBall a ρ := himg ▸ hsub hz
        rw [inter_eq_left.2 hsub, closedBall_eq_of_mem hz]
        have hcb : closedBall c r ⊆ closedBall a ρ := by
          rw [closedBall_eq_of_mem hc]
          exact closedBall_subset_closedBall hrρ.le
        have h : f ⁻¹' closedBall (f c) r ∩ closedBall a ρ = closedBall c r := by
          ext x
          simp only [mem_inter_iff, mem_preimage]
          constructor
          · rintro ⟨h1, h2⟩
            rw [mem_closedBall, hiso x h2 c hc] at h1
            exact h1
          · intro h
            have hx := hcb h
            refine ⟨?_, hx⟩
            rw [mem_closedBall, hiso x hx c hc]
            exact h
        rw [h, measure_closedBall_eq μ c (f c) r]
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne]
      have h : f ⁻¹' closedBall y r ∩ closedBall a ρ = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_empty_iff_false, iff_false, not_and]
        intro h1 h2
        exact (eq_empty_iff_forall_notMem.1 hne) (f x) ⟨h1, hmaps x h2⟩
      rw [h]
  · rw [hpre _ MeasurableSet.univ, preimage_univ, univ_inter,
      Measure.restrict_apply MeasurableSet.univ, univ_inter, hab]

/-- **An isometry of `closedBall a ρ` onto `closedBall b ρ` preserves the measure of every Borel
subset of `closedBall a ρ`**, for a translation-invariant measure `μ` finite on these balls
(ultrametric, complete, second countable). -/
theorem measure_image_of_isometryOn [CompleteSpace E] {f : E → E} {a b : E} {ρ : ℝ}
    (hiso : ∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ, dist (f x) (f y) = dist x y)
    (himg : f '' closedBall a ρ = closedBall b ρ) (hfin : μ (closedBall b ρ) ≠ ⊤)
    {A : Set E} (hA : MeasurableSet A) (hAS : A ⊆ closedBall a ρ) :
    μ (f '' A) = μ A := by
  have hcont := continuousOn_of_isometryOn hiso
  have hinjS : InjOn f (closedBall a ρ) := fun x hx y hy hxy => by
    rw [← dist_eq_zero, ← hiso x hx y hy, hxy, dist_self]
  have hmeas : MeasurableSet (f '' A) :=
    hA.image_of_continuousOn_injOn (hcont.mono hAS) (hinjS.mono hAS)
  have hmaps : f '' A ⊆ closedBall b ρ := himg ▸ image_mono hAS
  have h : (μ.restrict (closedBall a ρ)).map f (f '' A) =
      μ.restrict (closedBall b ρ) (f '' A) := by
    rw [map_restrict_eq_of_isometryOn μ hiso himg hfin]
  rw [Measure.map_apply_of_aemeasurable (hcont.aemeasurable measurableSet_closedBall) hmeas,
    Measure.restrict_apply' measurableSet_closedBall,
    Measure.restrict_apply' measurableSet_closedBall, inter_eq_left.2 hmaps] at h
  rw [← h]
  congr 1
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_image]
  constructor
  · rintro ⟨⟨y, hy, hxy⟩, hx⟩
    rwa [← hinjS (hAS hy) hx hxy]
  · intro hx
    exact ⟨⟨x, hx, rfl⟩, hAS hx⟩

end Ultra

/-! ### The logarithm on the deep units -/

section Deep

variable {k : Type*} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))]
  [CompleteSpace k] [CharZero k] {p : ℕ} (hp : p.Prime) (hpk : ‖(p : k)‖ < 1)
include hp hpk

theorem padicLog_isometryOn_deep :
    ∀ x ∈ closedBall (1 : k) ‖2 * (p : k)‖, ∀ y ∈ closedBall (1 : k) ‖2 * (p : k)‖,
      dist (padicLog x) (padicLog y) = dist x y := fun x hx y hy => by
  rw [mem_closedBall, dist_eq_norm] at hx hy
  rw [dist_eq_norm, dist_eq_norm, norm_padicLog_sub_padicLog hp hpk hx hy]

theorem padicLog_image_deep :
    padicLog '' closedBall (1 : k) ‖2 * (p : k)‖ = closedBall 0 ‖2 * (p : k)‖ := by
  rw [padicLog_image_closedBall hp hpk (c := 1) (by simp) le_rfl, padicLog_one]

variable [SecondCountableTopology k] [MeasurableSpace k] [BorelSpace k] (μ : Measure k)
  [μ.IsAddLeftInvariant]

/-- **The logarithm transports `μ` restricted to the deep units onto `μ` restricted to the ball
`closedBall 0 ‖2p‖`.** -/
theorem map_restrict_padicLog (hfin : μ (closedBall 0 ‖2 * (p : k)‖) ≠ ⊤) :
    (μ.restrict (closedBall 1 ‖2 * (p : k)‖)).map padicLog =
      μ.restrict (closedBall 0 ‖2 * (p : k)‖) :=
  map_restrict_eq_of_isometryOn μ (padicLog_isometryOn_deep hp hpk) (padicLog_image_deep hp hpk)
    hfin

/-- **The logarithm preserves the measure of every Borel set of deep units.** -/
theorem measure_padicLog_image (hfin : μ (closedBall 0 ‖2 * (p : k)‖) ≠ ⊤) {A : Set k}
    (hA : MeasurableSet A) (hAS : A ⊆ closedBall 1 ‖2 * (p : k)‖) :
    μ (padicLog '' A) = μ A :=
  measure_image_of_isometryOn μ (padicLog_isometryOn_deep hp hpk) (padicLog_image_deep hp hpk)
    hfin hA hAS

end Deep

/-! ### Proposition 1.2 (iii) at `v ∈ V^non` for all Borel sets -/

section Kv

variable {D : InitialThetaData.{0}} (v : Vnon D)

attribute [local instance] padicAlg finiteDimensional_Kv isAlgebraic_padicAlg

instance secondCountableTopology_Kv : SecondCountableTopology (Kv D v) := inferInstance

/-- **IUT III, Proposition 1.2 (iii) at `v ∈ V^non`, for all Borel sets of deep units**
(compatibility of the log-link with the radial log-volumes): for every Borel set `A` of deep
units `{‖w − 1‖ ≤ ‖2p‖}` of `K_v`, the log-link maps every `w ∈ A` to `ι(log w)` (read through
`log(†F)_v ≅ C_v`), and `log A` has the same measure as `A` for every translation-invariant measure
`μ` on `K_v` which is finite on `𝒪_{K_v}` (e.g. every Haar measure); moreover `log` transports
`μ` restricted to the deep units onto `μ` restricted to `closedBall 0 ‖2p‖`. -/
theorem logLink_prop12_iii_borel (P : FStrip D) [MeasurableSpace (Kv D v)]
    [BorelSpace (Kv D v)] (μ : Measure (Kv D v)) [μ.IsAddLeftInvariant]
    (hfin : μ (closedBall 0 1) ≠ ⊤) {A : Set (Kv D v)} (hA : MeasurableSet A)
    (hAS : A ⊆ closedBall 1 ‖2 * ((pv D v : ℕ) : Kv D v)‖) :
    (∀ w ∈ A, ∃ hw : ‖w - 1‖ < 1,
        logRingEquiv (pv D v)
            (logLinkUnits P v (unitOfKv v (principalToUnitGroup hball_auto hw))) =
          iotaV v (padicLog w)) ∧
      μ (padicLog '' A) = μ A ∧
      (μ.restrict (closedBall 1 ‖2 * ((pv D v : ℕ) : Kv D v)‖)).map padicLog =
        μ.restrict (closedBall 0 ‖2 * ((pv D v : ℕ) : Kv D v)‖) := by
  have hp := (Fact.out : (pv D v).Prime)
  have hpk := norm_pv_lt_one v
  have hfin' : μ (closedBall 0 ‖2 * ((pv D v : ℕ) : Kv D v)‖) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono (closedBall_subset_closedBall
      (norm_two_mul_lt_one hpk).le))
  refine ⟨fun w hw => ?_, measure_padicLog_image hp hpk μ hfin' hA hAS,
    map_restrict_padicLog hp hpk μ hfin'⟩
  have hw1 : ‖w - 1‖ < 1 := by
    have := hAS hw
    rw [mem_closedBall, dist_eq_norm] at this
    exact this.trans_lt (norm_two_mul_lt_one hpk)
  exact ⟨hw1, logRingEquiv_logLinkUnits_principal v P hw1⟩

end Kv

end LogLink

end Multiradial

end Iut
