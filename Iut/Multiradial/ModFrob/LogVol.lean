/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.ModFrob.Haar
import Iut.Multiradial.LogLink.Prop12Borel

/-!
# Log-link compatibility of the local log-volumes (IUT III, Prop 3.9 (iv), one factor; WP-MOD)

IUT III, Proposition 3.9 (iv) (`references/iut3.txt` l.6750–6757): "(b) At the level of the
`ℚ`-spans of log-shells `I^ℚ((−))` that arise from the various `F`-prime-strips involved, the
log-volumes of (a) indexed by `(n, m)` are compatible — in the sense discussed in Propositions
1.2, (iii); 1.3, (iii) — with the corresponding log-volumes indexed by `(n, m − 1)`, relative to
the log-link `n,m−1HT ⟶ n,mHT`."

**`logVol_padicLog_image`** states this for the normalised Haar log-volume `logVol` of
`ModFrob/Haar.lean` on one local field `K_v`, `v ∈ V^non` (the log-volume that computes the global
degrees of `F^⊛_mod`, `deg_eq_logVol`): for every `F`-prime-strip `P` and every Borel set `A` of
deep units `{‖x − 1‖ ≤ ‖2p‖}`, the log-link of `P` maps `A` to `ι(log A)` and
`logVol (log A) = logVol A`. It is a **corollary (restatement in this normalisation)** of WP-L's
`LogLink.logLink_prop12_iii_borel` (IUT III, Prop 1.2 (iii)); it holds for every `F`-prime-strip
alike, so it does not distinguish the vertices of a column. The version for the packet log-volumes
of the one-label packets (`j = 0`) is `Kummer.packetVol_logLink` (`Kummer/PacketLogLink.lean`,
WP-P39); for product regions of packets with several labels it is `Kummer.packetVol_logLink_multi`
(`Kummer/PacketLogLinkMulti.lean`, WP-P39b; the log-link does not act on a tensor product of
factors, so it is applied factor by factor, IUT III Rem 3.9.4 (v)).
-/

noncomputable section

namespace Iut.Multiradial.ModFrob

open MeasureTheory Metric NumberField Iut.HodgeTheater Iut.Multiradial.PrimeStrip
  Iut.Multiradial.LogLink Iut.Reconstruction PadicLogVolume PadicField

variable {D : InitialThetaData.{0}}

attribute [local instance] padicAlg finiteDimensional_Kv

/-- **IUT III, Prop 3.9 (iv)(b) for the local log-volume `logVol` at `v ∈ V^non`** (one factor;
a restatement of WP-L's `logLink_prop12_iii_borel` for the Haar measure): the log-link of every
`F`-prime-strip maps a Borel set `A` of deep units to `ι(log A)`, and
`logVol (log A) = logVol A`. -/
theorem logVol_padicLog_image (P : FStrip D) (w : FinitePlace (Fmod D))
    [MeasurableSpace (Kfin D w)] [BorelSpace (Kfin D w)] {A : Set (Kfin D w)}
    (hA : MeasurableSet A) (hAS : A ⊆ closedBall 1 ‖2 * ((pv D w : ℕ) : Kfin D w)‖) :
    (∀ x ∈ A, ∃ hx : ‖x - 1‖ < 1,
        logRingEquiv (pv D w)
            (logLinkUnits P w (unitOfKv w (principalToUnitGroup hball_auto hx))) =
          iotaV w (padicLog x)) ∧
      logVol (Kfin D w) (padicLog '' A) = logVol (Kfin D w) A := by
  have hfin : (Measure.addHaar : Measure (Kfin D w)) (closedBall 0 1) ≠ ⊤ :=
    addHaar_closedBall_ne_top (Kfin D w) 1
  obtain ⟨h1, h2, -⟩ := logLink_prop12_iii_borel P (v := w) Measure.addHaar hfin hA hAS
  refine ⟨h1, ?_⟩
  unfold logVol
  rw [h2]

end Iut.Multiradial.ModFrob
