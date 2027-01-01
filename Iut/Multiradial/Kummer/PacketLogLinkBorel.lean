/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.PacketLogLinkMulti
import Iut.Multiradial.LogLink.Prop12Borel

/-!
# IUT III, Prop 3.9 (iv)(b) for all Borel regions of the packets at `V^non` (WP-GAP5)

IUT III, Proposition 3.9 (iv)(b) (`references/iut3.txt` l.6750–6756): "At the level of the
`ℚ`-spans of log-shells `I^ℚ((−))` that arise from the various `F`-prime-strips involved, the
log-volumes of (a) indexed by `(n, m)` are compatible — in the sense discussed in Propositions 1.2,
(iii); 1.3, (iii) — with the corresponding log-volumes indexed by `(n, m − 1)`, relative to the
log-link `n,m−1HT ⟶ n,mHT`." IUT III, Theorem 3.11 (ii) (l.9162–9165): "as one varies `m ∈ ℤ`, the
isomorphisms of (a) are [precisely!] compatible, relative to the log-links of the `n`-th column of
the LGP-Gaussian log-theta-lattice under consideration, with the respective log-volumes [cf.
Proposition 3.9, (iv)]."

For packets with several labels the paper reads this through IUT III, Remark 3.9.4 (v)
(l.7263–7307): "the measure space `k_{i_A}` may be regarded as a product measure space of [finite
extensions of] "`k`" as in (iii), (iv), so one may extend (iii), (iv) to `k_{i_A}` by applying
(iii), (iv) to each factor of this product measure space".

WP-P39b (`Kummer/PacketLogLinkMulti.lean`, `thm311_ii_a_packetLogLinkMulti`) formalised this for
**product regions** `Φ(∏_i A_i)` only (item 5 of `Plans/MR30Phase1.md` §6.x: "Prop. 3.9 (iv)
beyond product regions"). Here it is extended to **every Borel region** of the product measure
space: for coordinates `Φ : K_v^σ ≅ T` and **any** Borel set `B ⊆ K_v^σ` of tuples of deep units,
the regions `Φ(B)` and `Φ(Log B)` (`Log` = the log-link, i.e. `log`, applied in every coordinate)
have the same packet log-volume. Since `Φ` is bijective, the regions `Φ(B)` are exactly the Borel
subsets of `Φ(U^σ)` (`U` = deep units), so this is the compatibility for every Borel region of `T`
inside `Φ(U^σ)`, not only for the image of `Sub(K_v)^σ → Sub(T)`.

## Main results (proved, no named hypothesis; the hypothesis of `thm311` is not used)

* `LogLink.measure_pi_image_of_isometryOn` (generic: ultrametric, complete, second countable `E`,
  translation-invariant σ-finite `μ`): if `f` maps `closedBall a ρ` isometrically onto
  `closedBall b ρ` (and `μ` is finite there), then `x ↦ (f (x i))_i` preserves the product measure
  `μ^σ` of every Borel subset of `(closedBall a ρ)^σ`. Inputs: WP-L's
  `map_restrict_eq_of_isometryOn` (factor by factor), Mathlib's `Measure.pi_map_pi`,
  `Measure.restrict_pi_pi` and the Lusin–Souslin theorem
  (`MeasurableSet.image_of_continuousOn_injOn`) for the measurability of the image. The product
  measure of a non-rectangular `B` is not a product of one-factor measures, so this is not a formal
  consequence of the product-region statement: it uses the push-forward of the product measure.
* `LogLink.measure_pi_padicLog_image`: the same for `f = log` on the deep units
  `closedBall 1 ‖2p‖` (WP-L's `padicLog_isometryOn_deep`, `padicLog_image_deep`).
* `LogShell.componentVol_image_congr_pi`: the packet log-volumes of `Φ(B)` and `Φ(B')` agree when
  the product Haar measures of `B`, `B'` agree (uniqueness of Haar measure, WP-P39b's
  `piMeasure_eq`).
* **`Kummer.packetVol_logLink_borel`** (Prop 3.9 (iv)(b) for the packets of capsule `j`, any number
  of labels, **every Borel region** in coordinates): for every `F`-prime-strip `P`, every
  `ℚ_p`-linear isomorphism `Φ : K_v^σ ≅ ⊗_t K_{c t}` (`v = c α`), every Borel set `B` of
  `σ`-tuples of deep units `{‖x − 1‖ ≤ ‖2p‖}` of `K_v`, and model regions `S`, `S'` whose summand
  projections are `Φ(Log B)` and `Φ(B)`: the log-link of `P` maps every coordinate `x_i` of every
  `x ∈ B` to `ι(log x_i)`, and the packet log-volumes at `Prc(n,∘D⊢_T)` of the Kummer images of `S`
  and `S'` agree. `packetVol_logLink_multi` is the special case `B = ∏_i A_i`.
* `Kummer.thm311_ii_a_packetLogLinkBorel`: the same at the vertex `(n, m)` of WP-Λ's lattice, for
  the `F`-prime-strip with label `t` of `ht D (n, m)`; added to `Thm311ii` (`Thm311.lean`).

**What these statements depend on.** As for WP-P39b: the packet side depends only on the concrete
packet `T` (the number field and the places `c t ∣ p`), on `Φ`, and on `kumPacket`, which is the
identity on each factor **by construction** (WP-ii). The log-link enters only through WP-L's
`logLinkUnits` of the strip at the place `v = c α`, which **by definition** does not depend on the
strip (WP-L, `LogLink/Prop12Borel.lean`, `TODO(MR26)`). So the statement is the same for every
`F`-prime-strip and every vertex `(n, m)`: it does **not** distinguish the vertices of a column. The
log-link of the label `α` is applied in every coordinate; the other labels enter only through `Φ`.

**Deviations from the text.** The text's statement is about the realified semi-simplifications
`R^ss(−)`; `R^ss` is not formalised, only the equality of log-volumes of the regions. The regions
are those inside `Φ(U^σ)` for the deep units `U` (where `log` is an isometry onto
`closedBall 0 ‖2p‖`); regions meeting the complement (e.g. the whole log-shell, or units that are
not deep) are not covered. The coordinates `Φ` are arbitrary (not canonical), and the log-link acts
through the coordinates of `Φ`, i.e. on `Φ(B)` by `Φ ∘ Log ∘ Φ⁻¹` (not by an intrinsic log-link of
the packet, which is not additive and does not exist on `T`). `V^arc` is not treated.
-/

noncomputable section

namespace Iut.Multiradial

open MeasureTheory Metric Set NumberField Iut.LocalConstruct Iut.HodgeTheater
  Iut.Multiradial.LogShell Iut.Multiradial.PrimeStrip Iut.Multiradial.ModFrob Iut.Reconstruction
  PadicLogVolume PadicField
open scoped TensorProduct Valued

namespace LogLink

section Ultra

variable {E : Type*} [NormedAddCommGroup E] [IsUltrametricDist E] [MeasurableSpace E]
  [BorelSpace E] (μ : Measure E) [μ.IsAddLeftInvariant] [SecondCountableTopology E]

/-- **A coordinatewise isometry of `(closedBall a ρ)^σ` onto `(closedBall b ρ)^σ` preserves the
product measure of every Borel subset**: if `f` maps `closedBall a ρ` isometrically onto
`closedBall b ρ` (`μ` translation invariant, σ-finite, finite on the ball), then
`μ^σ((f (x i))_i '' B) = μ^σ(B)` for every Borel `B ⊆ (closedBall a ρ)^σ` (ultrametric, complete,
second countable). -/
theorem measure_pi_image_of_isometryOn [CompleteSpace E] [SigmaFinite μ] {σ : Type*} [Fintype σ]
    {f : E → E} {a b : E} {ρ : ℝ}
    (hiso : ∀ x ∈ closedBall a ρ, ∀ y ∈ closedBall a ρ, dist (f x) (f y) = dist x y)
    (himg : f '' closedBall a ρ = closedBall b ρ) (hfin : μ (closedBall b ρ) ≠ ⊤)
    {B : Set (σ → E)} (hB : MeasurableSet B) (hBS : B ⊆ univ.pi fun _ => closedBall a ρ) :
    Measure.pi (fun _ : σ => μ) ((fun x i => f (x i)) '' B) = Measure.pi (fun _ : σ => μ) B := by
  have hcont := continuousOn_of_isometryOn hiso
  have hinjS : InjOn f (closedBall a ρ) := fun x hx y hy hxy => by
    rw [← dist_eq_zero, ← hiso x hx y hy, hxy, dist_self]
  set g : (σ → E) → (σ → E) := fun x i => f (x i) with hg
  have hgc : ContinuousOn g (univ.pi fun _ => closedBall a ρ) :=
    continuousOn_pi.2 fun i => hcont.comp (continuous_apply i).continuousOn
      fun x hx => hx i (mem_univ i)
  have hginj : InjOn g (univ.pi fun _ => closedBall a ρ) := fun x hx y hy hxy =>
    funext fun i => hinjS (hx i (mem_univ i)) (hy i (mem_univ i)) (congrFun hxy i)
  have hmeas : MeasurableSet (g '' B) :=
    hB.image_of_continuousOn_injOn (hgc.mono hBS) (hginj.mono hBS)
  have hmaps : g '' B ⊆ univ.pi fun _ => closedBall b ρ := by
    rintro _ ⟨x, hx, rfl⟩ i -
    exact himg ▸ mem_image_of_mem f (hBS hx i (mem_univ i))
  have hmap := map_restrict_eq_of_isometryOn μ hiso himg hfin
  have hsf : SigmaFinite ((μ.restrict (closedBall a ρ)).map f) := by
    rw [hmap]
    infer_instance
  have hf : AEMeasurable f (μ.restrict (closedBall a ρ)) :=
    hcont.aemeasurable measurableSet_closedBall
  have hpi := Measure.pi_map_pi (μ := fun _ : σ => μ.restrict (closedBall a ρ))
    (f := fun _ => f) (hμ := fun _ => hsf) fun _ => hf
  simp only [hmap] at hpi
  have hgm : AEMeasurable g (Measure.pi fun _ : σ => μ.restrict (closedBall a ρ)) :=
    aemeasurable_pi_lambda _ fun i =>
      hf.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval _ i)
  have hball : MeasurableSet (univ.pi fun _ : σ => closedBall a ρ) :=
    MeasurableSet.univ_pi fun _ => measurableSet_closedBall
  calc Measure.pi (fun _ : σ => μ) (g '' B)
      = (Measure.pi fun _ : σ => μ).restrict (univ.pi fun _ => closedBall b ρ) (g '' B) := by
        rw [Measure.restrict_apply hmeas, inter_eq_left.2 hmaps]
    _ = Measure.pi (fun _ : σ => μ.restrict (closedBall b ρ)) (g '' B) := by
        rw [Measure.restrict_pi_pi]
    _ = (Measure.pi fun _ : σ => μ.restrict (closedBall a ρ)).map g (g '' B) := by
        rw [hpi]
    _ = Measure.pi (fun _ : σ => μ.restrict (closedBall a ρ)) (g ⁻¹' (g '' B)) :=
        Measure.map_apply_of_aemeasurable hgm hmeas
    _ = (Measure.pi fun _ : σ => μ).restrict (univ.pi fun _ => closedBall a ρ)
          (g ⁻¹' (g '' B)) := by
        rw [Measure.restrict_pi_pi]
    _ = Measure.pi (fun _ : σ => μ) (g ⁻¹' (g '' B) ∩ univ.pi fun _ => closedBall a ρ) :=
        Measure.restrict_apply' hball
    _ = Measure.pi (fun _ : σ => μ) B := by
        congr 1
        ext x
        simp only [mem_inter_iff, mem_preimage, mem_image]
        constructor
        · rintro ⟨⟨y, hy, hxy⟩, hx⟩
          rwa [← hginj (hBS hy) hx hxy]
        · intro hx
          exact ⟨⟨x, hx, rfl⟩, hBS hx⟩

end Ultra

section Deep

variable {k : Type*} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))]
  [CompleteSpace k] [CharZero k] {p : ℕ} (hp : p.Prime) (hpk : ‖(p : k)‖ < 1)
  [SecondCountableTopology k] [MeasurableSpace k] [BorelSpace k] (μ : Measure k)
  [μ.IsAddLeftInvariant] [SigmaFinite μ]
include hp hpk

/-- **The logarithm, applied in every coordinate, preserves the product measure of every Borel
set of `σ`-tuples of deep units** (`μ` translation invariant, σ-finite, finite on the deep
units). -/
theorem measure_pi_padicLog_image (hfin : μ (closedBall 0 ‖2 * (p : k)‖) ≠ ⊤) {σ : Type*}
    [Fintype σ] {B : Set (σ → k)} (hB : MeasurableSet B)
    (hBS : B ⊆ univ.pi fun _ => closedBall (1 : k) ‖2 * (p : k)‖) :
    Measure.pi (fun _ : σ => μ) ((fun x i => padicLog (x i)) '' B) =
      Measure.pi (fun _ : σ => μ) B :=
  measure_pi_image_of_isometryOn μ (padicLog_isometryOn_deep hp hpk) (padicLog_image_deep hp hpk)
    hfin hB hBS

end Deep

end LogLink

namespace LogShell

section Product

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} {ι : Type} [Fintype ι]
  {c : ι → Iut.Place K} {k : Type*} [NormedField k] [ProperSpace k]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [ContinuousSMul ℚ_[p] k]
  [MeasurableSpace k] [BorelSpace k] {σ : Type} [Finite σ]
  (Φ : (σ → k) ≃ₗ[ℚ_[p]] Tensor K (.finite p) c)

/-- **Volume compatibility for arbitrary regions in coordinates**: if `B`, `B' ⊆ k^σ` have the same
product Haar measure, the regions `Φ(B)`, `Φ(B')` of the packet have the same log-volume
(`μ_T(Φ(−)) = κ_Φ · μ_k^σ(−)`, WP-P39b's `piMeasure_eq`). -/
theorem componentVol_image_congr_pi [Fintype σ] {B B' : Set (σ → k)}
    (h : Measure.pi (fun _ : σ => (Measure.addHaar : Measure k)) B =
        Measure.pi (fun _ : σ => (Measure.addHaar : Measure k)) B') :
    componentVol (.finite p) c (Φ '' B) = componentVol (.finite p) c (Φ '' B') := by
  unfold componentVol
  rw [← piMeasure_apply, ← piMeasure_apply, piMeasure_eq, Measure.smul_apply, Measure.smul_apply,
    h]

end Product

end LogShell

namespace Kummer

variable {D : InitialThetaData.{0}}

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv isAlgebraic_padicAlg

/-- Prop 1.2 (iii) for the product Haar measure of `K_v^σ` and **every Borel set of `σ`-tuples of
deep units** (`LogLink.measure_pi_padicLog_image` at `K_v`), with the log-link of `P` in every
coordinate (WP-L's `logRingEquiv_logLinkUnits_principal`). -/
theorem addHaar_pi_padicLog_image (P : FStrip D) (w : Vnon D)
    [MeasurableSpace (Kv D w)] [BorelSpace (Kv D w)] {σ : Type} [Fintype σ]
    {B : Set (σ → Kv D w)} (hB : MeasurableSet B)
    (hBS : B ⊆ univ.pi fun _ => closedBall 1 ‖2 * ((pv D w : ℕ) : Kv D w)‖) :
    (∀ x ∈ B, ∀ i, ∃ hx : ‖x i - 1‖ < 1,
        LogLink.logRingEquiv (pv D w)
            (LogLink.logLinkUnits P w (LogLink.unitOfKv w (principalToUnitGroup hball_auto hx))) =
          LogLink.iotaV w (padicLog (x i))) ∧
      Measure.pi (fun _ : σ => (Measure.addHaar : Measure (Kv D w)))
          ((fun x i => padicLog (x i)) '' B) =
        Measure.pi (fun _ : σ => (Measure.addHaar : Measure (Kv D w))) B := by
  have hp := (Fact.out : (pv D w).Prime)
  have hpk := LogLink.norm_pv_lt_one w
  refine ⟨fun x hx i => ?_, ?_⟩
  · have hw1 : ‖x i - 1‖ < 1 := by
      have := hBS hx i (mem_univ i)
      rw [mem_closedBall, dist_eq_norm] at this
      exact this.trans_lt (norm_two_mul_lt_one hpk)
    exact ⟨hw1, LogLink.logRingEquiv_logLinkUnits_principal w P hw1⟩
  · exact LogLink.measure_pi_padicLog_image hp hpk Measure.addHaar
      (isCompact_closedBall (0 : Kv D w) _).measure_lt_top.ne hB hBS

/-- **IUT III, Proposition 3.9 (iv)(b) for the packets of capsule `j` at `V^non`, any number of
labels, every Borel region in coordinates** (Rem 3.9.4 (v): `T` as a product measure space): for
every `F`-prime-strip `P`, every `ℚ_p`-linear isomorphism `Φ : K_v^σ ≅ ⊗_t K_{c t}` (`v = c α`),
every Borel set `B` of `σ`-tuples of deep units of `K_v` and model regions `S`, `S'` with summand
projections `Φ(Log B)`, `Φ(B)` (`Log` = `log` in every coordinate): the log-link of `P` maps every
coordinate `x_i` of every `x ∈ B` to `ι(log x_i)`, and the packet log-volumes at `Prc(n,∘D⊢_T)` of
the Kummer images of `S` and `S'` agree. -/
theorem packetVol_logLink_borel (P : FStrip D) (n : ℤ) {j : Fin (lstar D + 1)} {p : Nat.Primes}
    (c : Fin (j + 1) → Vp D p) (α : Fin (j + 1)) {σ : Type} [Finite σ]
    [MeasurableSpace (Kv D (c α).1)] [BorelSpace (Kv D (c α).1)]
    (Φ : letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
      (σ → Kv D (c α).1) ≃ₗ[ℚ_[p]] Tensor D.Kt (.finite p) (fun t => placeOf (c t).1))
    {B : Set (σ → Kv D (c α).1)} (hB : MeasurableSet B)
    (hBS : B ⊆ univ.pi fun _ => closedBall 1 ‖2 * ((pv D (c α).1 : ℕ) : Kv D (c α).1)‖)
    (S S' : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)))
    (hS : LinAutFamily.packetProj ℚ_[p] c '' S = Φ '' ((fun x i => padicLog (x i)) '' B))
    (hS' : LinAutFamily.packetProj ℚ_[p] c '' S' = Φ '' B) :
    (∀ x ∈ B, ∀ i, ∃ hx : ‖x i - 1‖ < 1,
        LogLink.logRingEquiv (pv D (c α).1)
            (LogLink.logLinkUnits P (c α).1
              (LogLink.unitOfKv (c α).1 (principalToUnitGroup hball_auto hx))) =
          LogLink.iotaV (c α).1 (padicLog (x i))) ∧
      packetVol (coricProc D n) j p c (kumPacket n j p '' S) =
        packetVol (coricProc D n) j p c (kumPacket n j p '' S') := by
  letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
  haveI : FiniteDimensional ℚ_[p] (Kv D (c α).1) := finite_padicAlgebra (c α).2
  haveI : ContinuousSMul ℚ_[p] (Kv D (c α).1) :=
    continuousSMul_of_algebraMap ℚ_[p] _ (continuous_padicEmb (c α).2)
  haveI := Fintype.ofFinite σ
  obtain ⟨h1, h2⟩ := addHaar_pi_padicLog_image P (c α).1 hB hBS
  refine ⟨h1, ?_⟩
  rw [packetVol_kumPacket, packetVol_kumPacket, hS, hS']
  exact componentVol_image_congr_pi Φ h2

variable (D) in
/-- **Theorem 3.11 (ii)(a), the last sentence ("compatible, relative to the log-links of the `n`-th
column, with the respective log-volumes [cf. Proposition 3.9, (iv)]"), for the packets of every
capsule `j` at `V^non` and every Borel region in coordinates**, at the vertex `(n, m)` of WP-Λ's
log-theta-lattice: `packetVol_logLink_borel` for the `F`-prime-strip with label `t` of
`ht D (n, m)`. It holds for every strip alike (module docstring). -/
theorem thm311_ii_a_packetLogLinkBorel (n m : ℤ) (t : ZMod D.ℓ) {j : Fin (lstar D + 1)}
    {p : Nat.Primes} (c : Fin (j + 1) → Vp D p) (α : Fin (j + 1)) {σ : Type} [Finite σ]
    [MeasurableSpace (Kv D (c α).1)] [BorelSpace (Kv D (c α).1)]
    (Φ : letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
      (σ → Kv D (c α).1) ≃ₗ[ℚ_[p]] Tensor D.Kt (.finite p) (fun t => placeOf (c t).1))
    {B : Set (σ → Kv D (c α).1)} (hB : MeasurableSet B)
    (hBS : B ⊆ univ.pi fun _ => closedBall 1 ‖2 * ((pv D (c α).1 : ℕ) : Kv D (c α).1)‖)
    (S S' : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)))
    (hS : LinAutFamily.packetProj ℚ_[p] c '' S = Φ '' ((fun x i => padicLog (x i)) '' B))
    (hS' : LinAutFamily.packetProj ℚ_[p] c '' S' = Φ '' B) :
    (∀ x ∈ B, ∀ i, ∃ hx : ‖x i - 1‖ < 1,
        LogLink.logRingEquiv (pv D (c α).1)
            (LogLink.logLinkUnits ((ht D (n, m)).FT (labelAt (ht D (n, m)) t)) (c α).1
              (LogLink.unitOfKv (c α).1 (principalToUnitGroup hball_auto hx))) =
          LogLink.iotaV (c α).1 (padicLog (x i))) ∧
      packetVol (coricProc D n) j p c (kumPacket n j p '' S) =
        packetVol (coricProc D n) j p c (kumPacket n j p '' S') :=
  packetVol_logLink_borel _ n c α Φ hB hBS S S' hS hS'

end Kummer

end Iut.Multiradial
