/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogLink.Local
import Iut.LogLink.Local
import Iut.Reconstruction.Local.LogShellMono
import Iut.Reconstruction.Local.LogVolumeCompletion
import Iut.Reconstruction.Cusp.GaloisConj

/-!
# IUT III, Proposition 1.2 (iii), (iv), (viii), (ix) for the log-link at `V^non` (MR26, step 2)

Continuation of `Iut/Multiradial/LogLink/Local.lean` (MR26, step 1: `logLink`, Proposition 1.2
(i), (ii), (vi)). The statements here are model-level (about `K_v` and `k∼`, independent of `P`);
they are stated for the log-link `logLink : FStrip D → FStrip D` at `v ∈ V^non`, read in
`K_v = Kv D v` (the completion of `K` with its own valuation) through
the embedding `ι : K_v → \bar{ℚ}_p` (`PrimeStrip.iota`, `ι(K_v) = L_v`) and the Kummer
isomorphism `log(†F)_v ≅ C_v` of the codomain (`logRingEquiv`, induced by `log_k`).

## Main definitions

* `unitOfKv v u`: a unit `u ∈ O^×_{K_v}` as an element of the domain `O^{×μ}_{\bar{ℚ}_p}` of the
  log-link (through `ι`); `logRingEquiv_logLinkUnits_unitOfKv`: the log-link maps it to
  `ι(log u)` (for principal units `u`: `logRingEquiv_logLinkUnits_principal`);
* `logIter P n`: the vertical line `†F, log(†F), log(log(†F)), …` of tautological log-links,
  and `logIterSet P v n ⊆ \bar{ℚ}_p`: the units `O^×_{K_v}` of level `0` and their images under
  the `n`-fold iterated log-link (read through the Kummer isomorphisms of the levels).

## Main results

* **`logLink_prop12_iii`** (Proposition 1.2 (iii), compatibility with log-volumes): on the deep
  units `{‖u − 1‖ ≤ ‖2p‖}` of `K_v` the log-link is an isometry (`norm_padicLog_sub_padicLog`),
  maps every closed ball `B(c, r)` of deep units onto the closed ball `B(log c, r)`
  (`padicLog_image_closedBall`), and so preserves the Haar measure of these balls
  (`measure_padicLog_image_closedBall`, for every translation-invariant measure on `K_v`);
* **`logLink_prop12_iv`** (Proposition 1.2 (iv), the log-link is not compatible with the
  multiplicative/Kummer structures): the log-link sends `1` to `0` (`logLinkUnits_one`), so no
  monoid homomorphism into the field of the codomain agrees with it
  (`not_exists_monoidHom_eq_logLinkUnits`); and some unit of `O^×_{K_v}` is sent to `2p`, a
  non-zero element of norm `< 1` fixed by every ring endomorphism of `\bar{ℚ}_p`: the units of the
  domain are not mapped to units of the codomain, whatever Kummer identification is used;
* **`logLink_prop12_viii`** (Proposition 1.2 (viii), the Kummer isomorphisms between mono-analytic
  and holomorphic log-shells): the group-theoretic log-shell `𝓘(G_v)` (`D^⊢_v`) is carried onto
  the log-shell of `log(†F)_v` (`logLinkShell P v`, built from `F^{⊢×μ}_v`), which is carried
  by the Kummer isomorphism `log(†F)_v ≅ C_v` onto `ι(𝓘_{K_v})` (`F_v`);
* **`logLink_prop12_ix`** (Proposition 1.2 (ix), mono-analytic log-volumes): the normalised Haar
  log-volume of the log-shell of `log(†F)_v`, read in `K_v`, is the number `monoLogVol G_v`
  computed from the topological group `G_v` alone ([AbsTopIII], Proposition 5.8 (iii));
* **`logIter_toD`** (Proposition 1.2 (i), iterated): every level of the vertical line has the
  `D`-prime-strip of `P`;
* **`logIterSet_subset_logShell`** (upper semi-compatibility, IUT III, Proposition 3.5 (ii)(a),
  on the genuine log-links): the units of `K_v` and all their iterated log-link images lie in
  `ι(𝓘_{K_v})`;
* **`taut_toFun_eq_logLink`**: the tautological local log-link `Iut.LogLink.LocalLogLink.taut` of
  the model layer (shell #15), on `K_v`, *is* the genuine log-link read through `ι` and
  `log(†F)_v ≅ C_v`, so the model's local-field results (`Iut/LogLink/Local.lean`,
  `Column.lean`) apply to the genuine log-link on the units of `K_v`.

## Remaining debts (`TODO(MR26)`)

* `logLink P` is built from `P` (WP-L, `Local.lean`), but its field `k∼` is the model's, read
  through the Kummer identification of `†F_v`; so `logIterSet P v n` and the statements here do not
  depend on `P`. The Kummer isomorphism of a level `log(†F)_v ≅ C_v` used to read them is
  `logLinkKummerNon`, whose field part is `log_k`.
* Proposition 1.2 (vii) is in `Arc.lean` (Kummer part, on the readings `ψ`); the archimedean log
  map on the universal covering of the units is not constructed.
* (iii) is proved for closed balls of deep units (which generate the Borel sets); measure
  preservation for all Borel subsets of the deep units is not formalised.
* Shells #15 (`LocalLogLink`) and #16 (`LogColumn`) still stand: the model takes the
  poly-isomorphisms `log(†F_v) ≅ ‡F_v` and the Kummer isomorphisms as field isomorphisms, while a
  genuine isomorphism of `F`-prime-strips (`FrobCat.Iso`) does not record field structure.
  Retiring them needs the Kummer data of `‡F_v` (MR21).
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace LogLink

open NumberField PadicLogVolume MeasureTheory PadicField
open Iut.Reconstruction Iut.Multiradial.PrimeStrip
open scoped Valued

/-! ### The logarithm on the deep units (any complete discretely valued field) -/

section Deep

variable {k : Type*} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))]
  [CompleteSpace k] [CharZero k] {p : ℕ} (hp : p.Prime) (hpk : ‖(p : k)‖ < 1)
include hp hpk

/-- `‖log(1 + a)‖ = ‖a‖` for `‖a‖ ≤ ‖2p‖`. -/
theorem norm_padicLog_one_add_eq {a : k} (ha : ‖a‖ ≤ ‖2 * (p : k)‖) :
    ‖padicLog (1 + a)‖ = ‖a‖ :=
  Iut.LogLink.norm_padicLog_one_add hp hpk ha

/-- **The logarithm is an isometry on the deep units** `{‖u − 1‖ ≤ ‖2p‖}`. -/
theorem norm_padicLog_sub_padicLog {x y : k} (hx : ‖x - 1‖ ≤ ‖2 * (p : k)‖)
    (hy : ‖y - 1‖ ≤ ‖2 * (p : k)‖) : ‖padicLog x - padicLog y‖ = ‖x - y‖ := by
  have h2 := norm_two_mul_lt_one hpk
  have hy1 : ‖y - 1‖ < 1 := hy.trans_lt h2
  have hy0 : ‖y‖ = 1 := norm_eq_one_of_norm_sub_one_lt hy1
  have hyne : y ≠ 0 := by rintro rfl; simp at hy0
  have hxy : ‖x - y‖ ≤ ‖2 * (p : k)‖ := by
    rw [show x - y = (x - 1) + -(y - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rwa [norm_neg]))
  have ha : ‖x * y⁻¹ - 1‖ = ‖x - y‖ := by
    rw [show x * y⁻¹ - 1 = (x - y) * y⁻¹ by field_simp, norm_mul, norm_inv, hy0, inv_one,
      mul_one]
  have hxy1 : ‖x * y⁻¹ - 1‖ < 1 := ha ▸ hxy.trans_lt h2
  have hsplit : padicLog x = padicLog (x * y⁻¹) + padicLog y := by
    rw [← padicLog_mul hp hpk hxy1 hy1, inv_mul_cancel_right₀ hyne]
  rw [hsplit, add_sub_cancel_right, show x * y⁻¹ = 1 + (x * y⁻¹ - 1) by ring,
    norm_padicLog_one_add_eq hp hpk (ha ▸ hxy), ha]

/-- **The logarithm maps a closed ball of deep units onto the closed ball of the same radius**
around the logarithm of its centre. -/
theorem padicLog_image_closedBall {c : k} (hc : ‖c - 1‖ ≤ ‖2 * (p : k)‖) {r : ℝ}
    (hr : r ≤ ‖2 * (p : k)‖) :
    padicLog '' Metric.closedBall c r = Metric.closedBall (padicLog c) r := by
  have hdeep : ∀ x ∈ Metric.closedBall c r, ‖x - 1‖ ≤ ‖2 * (p : k)‖ := fun x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    rw [show x - 1 = (x - c) + (c - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hx.trans hr) hc)
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_padicLog_sub_padicLog hp hpk (hdeep x hx) hc]
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    exact hx
  · intro hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hlc : ‖padicLog c‖ ≤ ‖2 * (p : k)‖ := by
      rw [show c = 1 + (c - 1) by ring, norm_padicLog_one_add_eq hp hpk hc]
      simpa using hc
    have hy' : ‖y‖ ≤ ‖2 * (p : k)‖ := by
      rw [show y = (y - padicLog c) + padicLog c by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy.trans hr) hlc)
    obtain ⟨a, ha, hlog⟩ := exists_padicLog_eq hp hpk hy'
    have hx : ‖(1 + a) - 1‖ ≤ ‖2 * (p : k)‖ := by simpa using ha
    refine ⟨1 + a, ?_, hlog⟩
    rw [Metric.mem_closedBall, dist_eq_norm, ← norm_padicLog_sub_padicLog hp hpk hx hc, hlog]
    exact hy

/-- **The logarithm preserves the Haar measure of closed balls of deep units**, for every
translation-invariant measure. -/
theorem measure_padicLog_image_closedBall [MeasurableSpace k] [BorelSpace k] (μ : Measure k)
    [μ.IsAddLeftInvariant] {c : k} (hc : ‖c - 1‖ ≤ ‖2 * (p : k)‖) {r : ℝ}
    (hr : r ≤ ‖2 * (p : k)‖) :
    μ (padicLog '' Metric.closedBall c r) = μ (Metric.closedBall c r) := by
  rw [padicLog_image_closedBall hp hpk hc hr]
  have h : Metric.closedBall c r =
      (fun x => (padicLog c - c) + x) ⁻¹' Metric.closedBall (padicLog c) r := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm]
    rw [show padicLog c - c + x - padicLog c = x - c by ring]
  rw [h, measure_preimage_add]

end Deep

/-! ### `K_v` and the units of the domain of the log-link -/

section Kv

variable {D : InitialThetaData.{0}} (v : Vnon D)

attribute [local instance] padicAlg

theorem finiteDimensional_Kv : FiniteDimensional ℚ_[pv D v] (Kv D v) :=
  LocalConstruct.finite_padicAlgebra (p := pv D v) rfl

attribute [local instance] finiteDimensional_Kv isAlgebraic_padicAlg

/-- `‖p‖ < 1` in `K_v`. -/
theorem norm_pv_lt_one : ‖((pv D v : ℕ) : Kv D v)‖ < 1 :=
  norm_p_lt_one (p := pv D v) hball_auto

/-- **`ι : K_v → \bar{ℚ}_p`** (`PrimeStrip.iota`), with image `L_v`. -/
abbrev iotaV : Kv D v →ₐ[ℚ_[pv D v]] PadicAlgCl (pv D v) := iota (pv D v) (Kv D v)

theorem Lv_eq_fieldRange : Lv D v = (iotaV v).fieldRange := rfl

/-- **A unit `u ∈ O^×_{K_v}` as an element of the domain `O^{×μ}_{\bar{ℚ}_p}` of the log-link.** -/
def unitOfKv (u : unitGroup (pv D v) (Kv D v)) : OxMuBar (pv D v) :=
  QuotientGroup.mk ((MulEquiv.subgroupCongr (unitsOneBar_eq (pv D v))).symm
    (unitsΩOf (iotaV v) u))

/-- **The log-link maps `u ∈ O^×_{K_v}` to `ι(log u)`**, read through the Kummer isomorphism
`log(†F)_v ≅ C_v` of the codomain. -/
theorem logRingEquiv_logLinkUnits_unitOfKv (P : FStrip D) (u : unitGroup (pv D v) (Kv D v)) :
    logRingEquiv (pv D v) (logLinkUnits P v (unitOfKv v u)) =
      iotaV v (logU hball_auto u).toAdd := by
  rw [unitOfKv, logRingEquiv_logLinkUnits, MulEquiv.apply_symm_apply, logΩ_algHom]

/-- **On principal units of `K_v` the log-link is the `p`-adic logarithm of `K_v`.** -/
theorem logRingEquiv_logLinkUnits_principal (P : FStrip D) {w : Kv D v} (hw : ‖w - 1‖ < 1) :
    logRingEquiv (pv D v) (logLinkUnits P v (unitOfKv v (principalToUnitGroup hball_auto hw))) =
      iotaV v (padicLog w) := by
  rw [logRingEquiv_logLinkUnits_unitOfKv, logU_principalToUnitGroup]

/-- **The model's tautological local log-link at `K_v` is the genuine log-link** (shell #15
consumes `logLink`): for a principal unit `w` of `K_v`, `Iut.LogLink.LocalLogLink.taut.toFun w`,
mapped by `ι`, is the image of `w` under the log-link `logLinkUnits P v`, read through
`log(†F)_v ≅ C_v`. -/
theorem taut_toFun_eq_logLink (P : FStrip D) {w : Kv D v} (hw : ‖w - 1‖ < 1) :
    iotaV v ((Iut.LogLink.LocalLogLink.taut (k := Kv D v)).toFun w) =
      logRingEquiv (pv D v) (logLinkUnits P v (unitOfKv v (principalToUnitGroup hball_auto hw))) :=
  (logRingEquiv_logLinkUnits_principal v P hw).symm

/-! ### Proposition 1.2 (iii): compatibility with log-volumes -/

/-- **IUT III, Proposition 1.2 (iii) at `v ∈ V^non`** (compatibility of the log-link with the
radial log-volumes): for a closed ball `A = B(c, r)` of deep units of `K_v`
(`‖c − 1‖ ≤ ‖2p‖`, `r ≤ ‖2p‖`), the log-link maps every `w ∈ A` to `ι(log w)` (read through
`log(†F)_v ≅ C_v`), `log` maps `A` onto the ball `B(log c, r)` of the codomain, and `A` and its
image have the same Haar measure, for every translation-invariant measure on `K_v`. -/
theorem logLink_prop12_iii (P : FStrip D) {c : Kv D v}
    (hc : ‖c - 1‖ ≤ ‖2 * ((pv D v : ℕ) : Kv D v)‖) {r : ℝ}
    (hr : r ≤ ‖2 * ((pv D v : ℕ) : Kv D v)‖) [MeasurableSpace (Kv D v)] [BorelSpace (Kv D v)]
    (μ : Measure (Kv D v)) [μ.IsAddLeftInvariant] :
    (∀ w ∈ Metric.closedBall c r, ∃ hw : ‖w - 1‖ < 1,
        logRingEquiv (pv D v)
            (logLinkUnits P v (unitOfKv v (principalToUnitGroup hball_auto hw))) =
          iotaV v (padicLog w)) ∧
      padicLog '' Metric.closedBall c r = Metric.closedBall (padicLog c) r ∧
      μ (padicLog '' Metric.closedBall c r) = μ (Metric.closedBall c r) := by
  have hp := (Fact.out : (pv D v).Prime)
  have hpk := norm_pv_lt_one v
  refine ⟨fun w hw => ?_, padicLog_image_closedBall hp hpk hc hr,
    measure_padicLog_image_closedBall hp hpk μ hc hr⟩
  have hw1 : ‖w - 1‖ < 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [show w - 1 = (w - c) + (c - 1) by ring]
    exact ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hw.trans hr) hc)).trans_lt
      (norm_two_mul_lt_one hpk)
  exact ⟨hw1, logRingEquiv_logLinkUnits_principal v P hw1⟩

/-! ### Proposition 1.2 (iv): the log-link is not compatible with the Kummer structures -/

/-- The log-link maps `1` to `0`. -/
@[simp] theorem logLinkUnits_one (P : FStrip D) : logLinkUnits P v 1 = 0 := by
  apply (logRingEquiv (pv D v)).injective
  rw [map_zero, logRingEquiv_apply]
  change logEquivMu _ _ (logUnits _ (Additive.ofMul 1)) = 0
  rw [ofMul_one, map_zero, map_zero]

/-- **No monoid homomorphism `O^{×μ} → log(†F)_v` agrees with the log-link** (the log-link is
not a restriction of a Kummer embedding of the units into the field of the codomain). -/
theorem not_exists_monoidHom_eq_logLinkUnits (P : FStrip D) :
    ¬ ∃ κ : OxMuBar (pv D v) →* logLinkField P v, ∀ x, κ x = logLinkUnits P v x := by
  rintro ⟨κ, hκ⟩
  have h := hκ 1
  rw [map_one, logLinkUnits_one] at h
  exact one_ne_zero h

/-- `0 < ‖2p‖ < 1` in `\bar{ℚ}_p`. -/
theorem norm_two_mul_pv_padicAlgCl :
    0 < ‖(2 * (pv D v : PadicAlgCl (pv D v)))‖ ∧ ‖(2 * (pv D v : PadicAlgCl (pv D v)))‖ < 1 := by
  have hp := (Fact.out : (pv D v).Prime)
  have h : (2 * (pv D v : PadicAlgCl (pv D v))) = ((2 * (pv D v : ℚ_[pv D v]) : ℚ_[pv D v]) :
      PadicAlgCl (pv D v)) := by
    push_cast; rfl
  rw [h, PadicAlgCl.norm_extends]
  constructor
  · exact norm_pos_iff.2 (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 hp.ne_zero))
  · rw [norm_mul, Padic.norm_p]
    calc ‖(2 : ℚ_[pv D v])‖ * (pv D v : ℝ)⁻¹ ≤ 1 * (pv D v : ℝ)⁻¹ := by
          gcongr
          exact_mod_cast Padic.norm_int_le_one 2
      _ < 1 := by
          rw [one_mul]
          exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

/-- **IUT III, Proposition 1.2 (iv) at `v ∈ V^non`** (the log-link is not compatible with the
Kummer isomorphisms): the log-link is not induced by a homomorphism of the multiplicative
structures (it maps `1` to `0`); and there is a unit `u ∈ O^×_{K_v}` of the domain which the
log-link maps to `2p` in the codomain, read through `log(†F)_v ≅ C_v`. This element is nonzero
of norm `< 1` and is fixed by every ring endomorphism `κ` of `\bar{ℚ}_p`: under no Kummer-type
identification of the codomain is the image of this unit a unit. -/
theorem logLink_prop12_iv (P : FStrip D) :
    (¬ ∃ κ : OxMuBar (pv D v) →* logLinkField P v, ∀ x, κ x = logLinkUnits P v x) ∧
      ∃ u : unitGroup (pv D v) (Kv D v),
        logRingEquiv (pv D v) (logLinkUnits P v (unitOfKv v u)) =
            2 * (pv D v : PadicAlgCl (pv D v)) ∧
          ∀ κ : PadicAlgCl (pv D v) →+* PadicAlgCl (pv D v),
            κ (logRingEquiv (pv D v) (logLinkUnits P v (unitOfKv v u))) ≠ 0 ∧
              ‖κ (logRingEquiv (pv D v) (logLinkUnits P v (unitOfKv v u)))‖ < 1 := by
  refine ⟨not_exists_monoidHom_eq_logLinkUnits v P, ?_⟩
  have hp := (Fact.out : (pv D v).Prime)
  have hpk := norm_pv_lt_one v
  obtain ⟨a, ha, hlog⟩ :=
    exists_padicLog_eq hp hpk (y := 2 * ((pv D v : ℕ) : Kv D v)) le_rfl
  have hw : ‖(1 + a) - 1‖ < 1 := by
    rw [add_sub_cancel_left]
    exact ha.trans_lt (norm_two_mul_lt_one hpk)
  have hval : logRingEquiv (pv D v)
      (logLinkUnits P v (unitOfKv v (principalToUnitGroup hball_auto hw))) =
        2 * (pv D v : PadicAlgCl (pv D v)) := by
    rw [logRingEquiv_logLinkUnits_principal, hlog, map_mul, map_ofNat, map_natCast]
  refine ⟨_, hval, fun κ => ?_⟩
  rw [hval, map_mul, map_ofNat, map_natCast]
  obtain ⟨h0, h1⟩ := norm_two_mul_pv_padicAlgCl (D := D) v
  exact ⟨norm_pos_iff.1 h0, h1⟩

/-! ### Proposition 1.2 (viii), (ix): mono-analytic log-shells and log-volumes -/

open Iut.Reconstruction.PadicSub in
attribute [local instance] finiteDimensional_Lv_rigid in
/-- **IUT III, Proposition 1.2 (viii) at `v ∈ V^non`** (Kummer isomorphisms of log-shells,
`log(D^⊢_v) ≅ log(F^{⊢×μ}_v) ≅ log(F_v)`): the log-shell `𝓘(G_v)` constructed from the
topological group `G_v` alone ([AbsTopIII], Proposition 5.8 (ii); `monoLogShell`) is carried by
`galoisMonoLog` onto the log-shell of `log(†F)_v` (`logLinkShell P v`, `(p*)⁻¹ ⊗ O^×_{K_v}` in
the field `k∼ = ℚ ⊗ O^{×μ}` of the log-link), which is carried by the Kummer isomorphism
`log(†F)_v ≅ C_v` onto the holomorphic log-shell `ι(𝓘_{K_v}) ⊆ \bar{ℚ}_p`. -/
theorem logLink_prop12_viii (P : FStrip D) :
    galoisMonoLog (p := pv D v) (ContinuousMulEquiv.refl (Gv D v)) '' monoLogShell (Gv D v) =
        logLinkShell P v ∧
      logRingEquiv (pv D v) '' logLinkShell P v = iotaV v '' logShell (Kv D v) (pv D v) := by
  constructor
  · rw [prop12_vi_mono D v]
    congr 1
    exact IntermediateField.fieldRange_val (Lv D v)
  · exact image_logShellTilde_algHom (iotaV v)

/-- **The log-shell of `log(†F)_v`, read in `K_v`, is `𝓘_{K_v}`.** -/
theorem preimage_logLinkShell (P : FStrip D) :
    iotaV v ⁻¹' (logRingEquiv (pv D v) '' logLinkShell P v) = logShell (Kv D v) (pv D v) := by
  rw [(logLink_prop12_viii v P).2]
  exact Set.preimage_image_eq _ (iotaV v).toRingHom.injective

/-- `K_v` as a subfield of `\bar{ℚ}_p` through `ι`. -/
@[reducible] def algKv : Algebra (Kv D v) (PadicAlgCl (pv D v)) := (iotaV v).toRingHom.toAlgebra

attribute [local instance] algKv

instance : IsScalarTower ℚ_[pv D v] (Kv D v) (PadicAlgCl (pv D v)) :=
  IsScalarTower.of_algebraMap_eq fun x => ((iotaV v).commutes x).symm

instance : Algebra.IsAlgebraic (Kv D v) (PadicAlgCl (pv D v)) :=
  Algebra.IsAlgebraic.tower_top (K := ℚ_[pv D v]) (Kv D v)

instance : IsGalois (Kv D v) (PadicAlgCl (pv D v)) :=
  haveI : IsAlgClosure (Kv D v) (PadicAlgCl (pv D v)) := ⟨inferInstance, inferInstance⟩
  inferInstance

/-- **`G_v = Gal(\bar{ℚ}_p / L_v) ≅ Gal(\bar{ℚ}_p / K_v)`** (`K_v` acting through `ι`). -/
def gvEquivKv : Gv D v ≃ₜ* (PadicAlgCl (pv D v) ≃ₐ[Kv D v] PadicAlgCl (pv D v)) :=
  HemiGenuine.galConj (RingEquiv.refl _) fun y => by
    constructor
    · rintro ⟨l, hl⟩
      have hm : (l : PadicAlgCl (pv D v)) ∈ (iotaV v).fieldRange := l.2
      obtain ⟨c, hc⟩ := AlgHom.mem_fieldRange.1 hm
      refine ⟨c, ?_⟩
      rw [← hl]
      exact hc
    · rintro ⟨c, hc⟩
      exact ⟨⟨iotaV v c, c, rfl⟩, hc⟩

/-- **IUT III, Proposition 1.2 (ix) at `v ∈ V^non`** (mono-analytic log-volumes): the
normalised Haar log-volume `log(μ(𝓘)/μ(𝒪_{K_v})) / [K_v : ℚ_p]` of the log-shell of
`log(†F)_v`, read in `K_v` through `log(†F)_v ≅ C_v` and `ι`, is the number `monoLogVol G_v`
computed from the topological group `G_v` alone ([AbsTopIII], Proposition 5.8 (iii)), for every
Haar measure on `K_v`. -/
theorem logLink_prop12_ix (P : FStrip D) [MeasurableSpace (Kv D v)] [BorelSpace (Kv D v)]
    (μ : Measure (Kv D v)) [μ.IsAddLeftInvariant] (h0 : μ (Metric.closedBall 0 1) ≠ 0)
    (hfin : μ (Metric.closedBall 0 1) ≠ ⊤) :
    Real.log ((μ (iotaV v ⁻¹' (logRingEquiv (pv D v) '' logLinkShell P v))).toReal /
        (μ (Metric.closedBall 0 1)).toReal) / Module.finrank ℚ_[pv D v] (Kv D v) =
      monoLogVol (Gv D v) := by
  rw [preimage_logLinkShell, monoLogVol_congr (gvEquivKv v), monoLogVol_gal (p := pv D v)]
  exact logVolume_logShell_completionAt (p := pv D v) rfl μ h0 hfin

end Kv

/-! ### The vertical line of log-links and upper semi-compatibility -/

section Column

variable {D : InitialThetaData.{0}}

/-- **The vertical line of tautological log-links** `†F →log log(†F) →log log(log(†F)) → ⋯`
(IUT III, Definition 1.1 (iii), Definition 1.4: a vertical line of the log-theta-lattice, with
the identity isomorphisms `log(F_n) ≅ F_{n+1}`). -/
def logIter (P : FStrip D) : ℕ → FStrip D
  | 0 => P
  | n + 1 => logLink (logIter P n)

/-- The log-link `F_n →log F_{n+1}` of the vertical line (the identity of `log(F_n)`). -/
def logIterLink (P : FStrip D) (n : ℕ) : LogLinkHom (logIter P n) (logIter P (n + 1)) :=
  FStrip.Iso.refl _

/-- **The `D`-prime-strip is the same at every level of the vertical line** (IUT III,
Proposition 1.2 (i), iterated; the vertical coricity of `D` in Theorem 1.5 (i)): every level
`logIter P n` has the `D`-prime-strip of `P`, on the nose (true by construction: `logLink_toD`,
`rfl`). -/
theorem logIter_toD (P : FStrip D) : ∀ n, (logIter P n).toD = P.toD
  | 0 => rfl
  | n + 1 => (logLink_toD (logIter P n)).trans (logIter_toD P n)

attribute [local instance] padicAlg finiteDimensional_Kv isAlgebraic_padicAlg

/-- **The iterates of the log-links at `v ∈ V^non`**, read in `\bar{ℚ}_p` through the Kummer
isomorphisms `log(F_n)_v ≅ C_v`: level `0` is `ι(O^×_{K_v})`; level `n + 1` consists of the
images under the log-link `F_n →log F_{n+1}` of the units of the domain lying in level `n`. -/
def logIterSet (P : FStrip D) (v : Vnon D) : ℕ → Set (PadicAlgCl (pv D v))
  | 0 => Set.range fun u : unitGroup (pv D v) (Kv D v) => iotaV v ((u : (Kv D v)ˣ) : Kv D v)
  | n + 1 => {y | ∃ u : unitsOneBar (pv D v),
      ((u : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v)) ∈ logIterSet P v n ∧
        y = logRingEquiv (pv D v) (logLinkUnits (logIter P n) v (QuotientGroup.mk u))}

/-- `log(O^×_{K_v}) ⊆ 𝓘_{K_v}`. -/
theorem logU_mem_logShell (v : Vnon D) (u : unitGroup (pv D v) (Kv D v)) :
    (logU hball_auto u).toAdd ∈ logShell (Kv D v) (pv D v) := by
  rw [logShell_eq_range_logU hball_auto]
  refine ⟨u ^ pStar (pv D v), ?_⟩
  rw [map_pow, toAdd_pow, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  have hp := (Fact.out : (pv D v).Prime)
  rw [Nat.cast_ne_zero, pStar]
  split_ifs
  · norm_num
  · exact hp.ne_zero

/-- **The log-link maps a unit of the domain lying in `ι(K_v)` into `ι(𝓘_{K_v})`.** -/
theorem logLinkUnits_mem_logShell (Q : FStrip D) (v : Vnon D) (u : unitsOneBar (pv D v))
    {c : Kv D v} (hc : iotaV v c = ((u : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v))) :
    logRingEquiv (pv D v) (logLinkUnits Q v (QuotientGroup.mk u)) ∈
      iotaV v '' logShell (Kv D v) (pv D v) := by
  have hu : nrm (pv D v) (PadicAlgCl (pv D v))
      ((u : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v)) = 1 :=
    (MulEquiv.subgroupCongr (unitsOneBar_eq (pv D v)) u).2
  have hc1 : nrm (pv D v) (Kv D v) c = 1 := by
    rw [← nrm_map (iotaV v), hc, hu]
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc1
    exact zero_ne_one hc1
  set c' : unitGroup (pv D v) (Kv D v) := ⟨Units.mk0 c hc0, hc1⟩
  have hc' : unitOfKv v c' = QuotientGroup.mk u := by
    rw [unitOfKv]
    congr 1
    apply (MulEquiv.subgroupCongr (unitsOneBar_eq (pv D v))).injective
    rw [MulEquiv.apply_symm_apply]
    apply Subtype.ext
    apply Units.ext
    exact hc
  rw [← hc', logRingEquiv_logLinkUnits_unitOfKv]
  exact ⟨_, logU_mem_logShell v c', rfl⟩

/-- **Upper semi-compatibility for the genuine log-links** (IUT III, Proposition 3.5 (ii)(a);
Theorem 3.11 (ii), (Ind3); cf. the model's `Iut.LogLink.LogColumn.upperSemiCompat`): the units
`O^×_{K_v}` and all their images under the iterated log-links of the vertical line lie in the
log-shell `ι(𝓘_{K_v})`. -/
theorem logIterSet_subset_logShell (P : FStrip D) (v : Vnon D) (n : ℕ) :
    logIterSet P v n ⊆ iotaV v '' logShell (Kv D v) (pv D v) := by
  induction n with
  | zero =>
    rintro _ ⟨u, rfl⟩
    refine ⟨_, closedBall_subset_logShell (p := pv D v) (Fact.out) (norm_pv_lt_one v) ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hball_auto _).2 u.2.le
  | succ n ih =>
    rintro y ⟨u, hu, rfl⟩
    obtain ⟨c, -, hc⟩ := ih hu
    exact logLinkUnits_mem_logShell (logIter P n) v u hc

end Column

end LogLink

end Multiradial

end Iut
