/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.Thm311ii
import Iut.Multiradial.LogShell.PacketHaar
import Iut.Multiradial.ModFrob.LogVol

/-!
# IUT III, Prop 3.9 (iv) for the one-label tensor packets at `V^non` (WP-P39)

IUT III, Proposition 3.9 (`references/iut3.txt` l.6738–6757):

"(iv) (log-link Compatibility) Let `{n,mHT^{Θ±ellNF}}_{n,m∈ℤ}` be a collection of distinct
`Θ^{±ell}NF`-Hodge theaters [relative to the given initial `Θ`-data] — which we think of as
arising from an LGP-Gaussian log-theta-lattice [cf. Definition 3.8, (iii)]. Then [cf. also the
discussion of Remark 3.9.4 below]:

(a) For `n, m ∈ ℤ`, the log-volumes constructed in (i), (ii), (iii) above determine log-volumes on
the various `I^ℚ((−))` that appear in the construction of the local/global LGP- / lgp-monoids /
Frobenioids that appear in the `F^⊩`-prime-strips `n,mF^⊩_LGP`, `n,mF^⊩_lgp` constructed in
Proposition 3.7, (iii), (iv), relative to the log-link `n,m−1HT^{Θ±ellNF} ⟶ n,mHT^{Θ±ellNF}`.

(b) At the level of the `ℚ`-spans of log-shells `I^ℚ((−))` that arise from the various
`F`-prime-strips involved, the log-volumes of (a) indexed by `(n, m)` are compatible — in the sense
discussed in Propositions 1.2, (iii); 1.3, (iii) — with the corresponding log-volumes indexed by
`(n, m − 1)`, relative to the log-link `n,m−1HT^{Θ±ellNF} ⟶ n,mHT^{Θ±ellNF}`."

Proof in the paper: "The various assertions of Proposition 3.9 follow immediately from the
definitions and the references quoted in the statements of these assertions." Theorem 3.11 (ii)
uses (iv) in its last sentence: "as one varies `m ∈ ℤ`, the isomorphisms of (a) are [precisely!]
compatible, relative to the log-links of the `n`-th column [...], with the respective log-volumes
[cf. Proposition 3.9, (iv)]".

## What is proved here (no named hypothesis)

For the **coric capsule `j` with one label** (`(j : ℕ) = 0`; the packets `I^ℚ(S^±_1; −)`), the
packet log-volume `packetVol` of WP-A3 at the input `Prc(n,∘D⊢_T)`, the Kummer isomorphism of
packets `kumPacket` of WP-ii, and the log-link of an `F`-prime-strip `P` of WP-L:

* **`packetVol_logLink`**: for a Borel set `A` of deep units `{‖x − 1‖ ≤ ‖2p‖}` of `K_v`
  (`v = c 0 ∣ p`) and model regions `S`, `S'` whose summand projections are `E(log A)` and `E(A)`
  (`E : K_v ≅ ⊗_{t ∈ Fin 1} K_{c t}`, `LogShell.oneFactorEquiv`), the log-link of `P` maps each
  `x ∈ A` to `ι(log x)`, and
  `packetVol (kumPacket S) = packetVol (kumPacket S') = logVol_v(A) / [K_v : ℚ_p]`.
  So the log-link `A ↦ log A` preserves the packet log-volumes, which is the compatibility of (b)
  "in the sense of Prop 1.2 (iii)". Inputs: WP-L's `logLink_prop12_iii_borel` through WP-MOD's
  `logVol_padicLog_image` (Prop 1.2 (iii) for the Haar measure of `K_v`), and
  `LogShell.componentVol_oneFactorEquiv` (packet log-volume `= logVol_v / [K_v : ℚ_p]`, proved in
  `LogShell/PacketHaar.lean`). Such regions exist (`exists_packetProj_eq`).
* `thm311_ii_a_packetLogLink`: the same at the vertex `(n, m)` of WP-Λ's log-theta-lattice, for the
  `F`-prime-strip with label `t` of `ht D (n, m)`.

**What these statements depend on.** The log-link enters only through its action on the deep units
of one factor `K_v` (WP-L's `logLinkUnits` of the strip, read through the chosen Kummer
identification). The statement holds for every `F`-prime-strip alike (the independence of the strip
holds by definition of `logLinkUnits`), so it does not distinguish the
vertices of a column: all vertices of WP-Λ's lattice carry the same model local fields. The packet
side is the coric packet at `Prc(n,∘D⊢_T)` read through `kumPacket`, which is the identity on each
factor **by construction** (WP-ii).

## Not done

* Packets with two or more labels (`j ≥ 1`) here: the log-link is not additive, so it does not act
  on a tensor product `⊗_t K_{c t}`. The text's mechanism (Rem 3.9.4 (v), product measure spaces)
  is formalised for product regions in `Kummer/PacketLogLinkMulti.lean` (WP-P39b,
  `packetVol_logLink_multi`).
* (iv)(a) for the global Frobenioids `F^⊩_LGP`, `F^⊩_lgp` (Prop 3.7 (iii), (iv)): not constructed;
  the log-volume on the ambient realified product of Prop 3.7 (v) is `ModFrob/LgpVol.lean`.
* `V^arc`.
-/

noncomputable section

namespace Iut.Multiradial

open MeasureTheory Metric NumberField Iut.LocalConstruct Iut.HodgeTheater Iut.Multiradial.LogShell
  Iut.Multiradial.PrimeStrip Iut.Multiradial.ModFrob Iut.Reconstruction PadicLogVolume PadicField
open scoped TensorProduct

namespace LogShell.LinAutFamily

variable {R : Type*} [CommRing R] {V : Type*} {F : V → Type*}
  [∀ v, AddCommGroup (F v)] [∀ v, Module R (F v)] {ι : Type*}

/-- **The summand projections `⊗_t ⊕_v F_v → ⊗_t F_{c t}` are surjective** (a section is the tensor
product of the inclusions of the summands). -/
theorem packetProj_surjective (c : ι → V) :
    Function.Surjective (packetProj (F := F) R c) := by
  classical
  intro y
  refine ⟨PiTensorProduct.map (fun t => LinearMap.single R F (c t)) y, ?_⟩
  rw [packetProj, ← LinearMap.comp_apply, ← PiTensorProduct.map_comp]
  simp only [LinearMap.proj_comp_single_same, PiTensorProduct.map_id, LinearMap.id_apply]

end LogShell.LinAutFamily

namespace Kummer

variable {D : InitialThetaData.{0}}

/-- The capsule `j` has one label when `(j : ℕ) = 0`. -/
theorem subsingleton_fin {j : Fin (lstar D + 1)} (hj : (j : ℕ) = 0) :
    Subsingleton (Fin ((j : ℕ) + 1)) :=
  ⟨fun a b => Fin.ext (by omega)⟩

/-- **`K_v` is the factor `K_v` of the concrete packets, as `ℚ_p`-algebras** (`v ∣ p`; WP-A3's
`factorEquiv`, which is the quotient map `factorMk`, a ring isomorphism). -/
def kvFactorAlgEquiv {p : Nat.Primes} (v : Vp D p) :
    letI : Algebra ℚ_[p] (Kv D v.1) := padicAlgebra (p := p) v.2
    Kv D v.1 ≃ₐ[ℚ_[p]] Factor D.Kt p (placeOf v.1) :=
  letI : Algebra ℚ_[p] (Kv D v.1) := padicAlgebra (p := p) v.2
  AlgEquiv.ofLinearEquiv (factorEquiv v) (map_one (factorMk p (placeOf v.1)))
    (map_mul (factorMk p (placeOf v.1)))

/-- **`E_c : K_v ≅ ⊗_{t ∈ Fin 1} K_{c t}`** for the one-label capsule `j` and the summand `c`
(`v = c 0`), as `ℚ_p`-algebras: `kvFactorAlgEquiv` followed by `LogShell.oneFactorAlgEquiv`. -/
def capsuleEquiv {j : Fin (lstar D + 1)} (hj : (j : ℕ) = 0) {p : Nat.Primes}
    (c : Fin (j + 1) → Vp D p) :
    letI : Algebra ℚ_[p] (Kv D (c 0).1) := padicAlgebra (p := p) (c 0).2
    Kv D (c 0).1 ≃ₐ[ℚ_[p]] Tensor D.Kt (.finite p) (fun t => placeOf (c t).1) :=
  letI : Algebra ℚ_[p] (Kv D (c 0).1) := padicAlgebra (p := p) (c 0).2
  (kvFactorAlgEquiv (c 0)).trans
    (@oneFactorAlgEquiv D.Kt _ _ p _ _ (subsingleton_fin hj) 0 (fun t => placeOf (c t).1)).symm

/-- **The packet log-volume of the one-label capsule is `logVol_v / [K_v : ℚ_p]`**
(`LogShell.componentVol_image_algEquiv` for `E_c`). -/
theorem componentVol_capsuleEquiv {j : Fin (lstar D + 1)} (hj : (j : ℕ) = 0) {p : Nat.Primes}
    (c : Fin (j + 1) → Vp D p) [MeasurableSpace (Kv D (c 0).1)] [BorelSpace (Kv D (c 0).1)]
    (T : Set (Kv D (c 0).1)) :
    componentVol (.finite p) (fun t => placeOf (c t).1) (capsuleEquiv hj c '' T) =
      letI : Algebra ℚ_[p] (Kv D (c 0).1) := padicAlgebra (p := p) (c 0).2
      logVol (Kv D (c 0).1) T / Module.finrank ℚ_[p] (Kv D (c 0).1) := by
  letI : Algebra ℚ_[p] (Kv D (c 0).1) := padicAlgebra (p := p) (c 0).2
  haveI : FiniteDimensional ℚ_[p] (Kv D (c 0).1) := finite_padicAlgebra (c 0).2
  haveI : ContinuousSMul ℚ_[p] (Kv D (c 0).1) :=
    continuousSMul_of_algebraMap ℚ_[p] _ (continuous_padicEmb (c 0).2)
  exact componentVol_image_algEquiv (capsuleEquiv hj c) T

/-- Regions with a prescribed summand projection exist (`packetProj_surjective`). -/
theorem exists_packetProj_eq {j : Fin (lstar D + 1)} {p : Nat.Primes} (c : Fin (j + 1) → Vp D p)
    (T : Set (⨂[ℚ_[p]] t : Fin (j + 1), Factor D.Kt p (placeOf (c t).1))) :
    ∃ S : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)),
      LinAutFamily.packetProj ℚ_[p] c '' S = T := by
  classical
  exact ⟨LinAutFamily.packetProj ℚ_[p] c ⁻¹' T,
    Set.image_preimage_eq T (LinAutFamily.packetProj_surjective c)⟩

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv

/-- **IUT III, Proposition 3.9 (iv)(b) for the one-label packets at `V^non`**: for every
`F`-prime-strip `P`, every Borel set `A` of deep units of `K_v` (`v = c 0 ∣ p`) and model regions
`S`, `S'` of the capsule `j` (`(j : ℕ) = 0`) with summand projections `E(log A)`, `E(A)`, the
log-link of `P` maps every `x ∈ A` to `ι(log x)`, and the packet log-volumes at `Prc(n,∘D⊢_T)` of
the Kummer images of `S` and `S'` agree; both equal `logVol_v(A) / [K_v : ℚ_p]`. -/
theorem packetVol_logLink (P : FStrip D) (n : ℤ) {j : Fin (lstar D + 1)} (hj : (j : ℕ) = 0)
    {p : Nat.Primes} (c : Fin (j + 1) → Vp D p)
    [MeasurableSpace (Kv D (c 0).1)] [BorelSpace (Kv D (c 0).1)]
    {A : Set (Kv D (c 0).1)} (hA : MeasurableSet A)
    (hAS : A ⊆ closedBall 1 ‖2 * ((pv D (c 0).1 : ℕ) : Kv D (c 0).1)‖)
    (S S' : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)))
    (hS : LinAutFamily.packetProj ℚ_[p] c '' S = capsuleEquiv hj c '' (padicLog '' A))
    (hS' : LinAutFamily.packetProj ℚ_[p] c '' S' = capsuleEquiv hj c '' A) :
    (∀ x ∈ A, ∃ hx : ‖x - 1‖ < 1,
        LogLink.logRingEquiv (pv D (c 0).1)
            (LogLink.logLinkUnits P (c 0).1
              (LogLink.unitOfKv (c 0).1 (principalToUnitGroup hball_auto hx))) =
          LogLink.iotaV (c 0).1 (padicLog x)) ∧
      packetVol (coricProc D n) j p c (kumPacket n j p '' S) =
        packetVol (coricProc D n) j p c (kumPacket n j p '' S') ∧
      packetVol (coricProc D n) j p c (kumPacket n j p '' S') =
        letI : Algebra ℚ_[p] (Kv D (c 0).1) := padicAlgebra (p := p) (c 0).2
        logVol (Kv D (c 0).1) A / Module.finrank ℚ_[p] (Kv D (c 0).1) := by
  obtain ⟨h1, h2⟩ := logVol_padicLog_image P (c 0).1 hA hAS
  have hv := componentVol_capsuleEquiv hj c
  refine ⟨h1, ?_, ?_⟩
  · rw [packetVol_kumPacket, packetVol_kumPacket, hS, hS', hv, hv, h2]
  · rw [packetVol_kumPacket, hS', hv]

variable (D) in
/-- **Theorem 3.11 (ii)(a), the last sentence ("compatible, relative to the log-links of the `n`-th
column, with the respective log-volumes [cf. Proposition 3.9, (iv)]"), for the one-label packets at
`V^non`**, at the vertex `(n, m)` of WP-Λ's log-theta-lattice: `packetVol_logLink` for the
`F`-prime-strip with label `t` of `ht D (n, m)`. It holds for every strip alike (module
docstring). -/
theorem thm311_ii_a_packetLogLink (n m : ℤ) (t : ZMod D.ℓ) {j : Fin (lstar D + 1)}
    (hj : (j : ℕ) = 0) {p : Nat.Primes} (c : Fin (j + 1) → Vp D p)
    [MeasurableSpace (Kv D (c 0).1)] [BorelSpace (Kv D (c 0).1)]
    {A : Set (Kv D (c 0).1)} (hA : MeasurableSet A)
    (hAS : A ⊆ closedBall 1 ‖2 * ((pv D (c 0).1 : ℕ) : Kv D (c 0).1)‖)
    (S S' : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)))
    (hS : LinAutFamily.packetProj ℚ_[p] c '' S = capsuleEquiv hj c '' (padicLog '' A))
    (hS' : LinAutFamily.packetProj ℚ_[p] c '' S' = capsuleEquiv hj c '' A) :
    (∀ x ∈ A, ∃ hx : ‖x - 1‖ < 1,
        LogLink.logRingEquiv (pv D (c 0).1)
            (LogLink.logLinkUnits ((ht D (n, m)).FT (labelAt (ht D (n, m)) t)) (c 0).1
              (LogLink.unitOfKv (c 0).1 (principalToUnitGroup hball_auto hx))) =
          LogLink.iotaV (c 0).1 (padicLog x)) ∧
      packetVol (coricProc D n) j p c (kumPacket n j p '' S) =
        packetVol (coricProc D n) j p c (kumPacket n j p '' S') :=
  (packetVol_logLink _ n hj c hA hAS S S' hS hS').imp_right And.left

end Kummer

end Iut.Multiradial
