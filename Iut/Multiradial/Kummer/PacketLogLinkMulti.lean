/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.PacketLogLink
import Iut.Multiradial.LogShell.PacketProduct

/-!
# IUT III, Prop 3.9 (iv)(b) for packets with several labels at `V^non` (WP-P39b)

IUT III, Proposition 3.9 (iv)(b) (`references/iut3.txt` l.6750–6756): "At the level of the
`ℚ`-spans of log-shells `I^ℚ((−))` that arise from the various `F`-prime-strips involved, the
log-volumes of (a) indexed by `(n, m)` are compatible — in the sense discussed in Propositions 1.2,
(iii); 1.3, (iii) — with the corresponding log-volumes indexed by `(n, m − 1)`, relative to the
log-link `n,m−1HT ⟶ n,mHT`."

The log-link is not additive, so it does not act on a tensor product `⊗_t K_{c t}`. The paper's
mechanism for packets with several labels is IUT III, Remark 3.9.4 (v) (l.7263–7307): the packet
`k_{i_A} = ⊗_{α∈A} k_{i_α}` "may be regarded as a product measure space of [finite extensions of]
"`k`" as in (iii), (iv), so one may extend (iii), (iv) to `k_{i_A}` by applying (iii), (iv) to each
factor of this product measure space", and, "for each `α ∈ A`, the natural structure of `k_{i_A}`
as a `k_{i_α}`-algebra determines natural `ℝ_{>0}`-equivariant isomorphisms of monoids
`R^ss(k_{i_α})^{⊗ d_α} ⥲ R^ss(k_{i_A})` [...] the log-link compatibility of log-volumes [...] for
[...] `R^ss(k_{i_A})` [...] may be understood, for any `α ∈ A`, as the [functorially induced!]
`d_α`-th tensor power of the log-link compatibility of log-volumes for [...] `R^ss(k_{i_α})`". Here
`(iii)` is Remark 3.9.4 (iii), i.e. Prop 1.2 (iii) for one field `k`: "`μ_k(S) = μ_k(log_k(S))`".

## What is formalised (proved, no named hypothesis)

Capsule `j` of the coric procession `Prc(n,∘D⊢_T)` (any `j`, so `j + 1 ≥ 1` labels), summand
`c : Fin (j + 1) → V_p`, label `α`, `v = c α`. The packet `T = ⊗_t K_{c t}` is a `K_v`-algebra
through the factor `α` (`kvTensorAlgHom`, Mathlib's `PiTensorProduct.singleAlgHom`).

* `exists_kvCoords`: there are `d` and a `ℚ_p`-linear isomorphism `Φ : K_v^d ≅ T` that is
  `K_v`-linear for this structure, with `[K_v : ℚ_p] · d = [T : ℚ_p]` (coordinates of a basis; so
  `d = d_α` of the text). `Φ` is **chosen** (a basis); it is not canonical.
* **`packetVol_logLink_multi`** (Prop 3.9 (iv)(b) for the packets of capsule `j`, in the form of
  Rem 3.9.4 (v)): for **every** `ℚ_p`-linear isomorphism `Φ : K_v^σ ≅ T` (in particular every `Φ`
  of `exists_kvCoords`), every family `A_i` (`i ∈ σ`) of Borel sets of deep units
  `{‖x − 1‖ ≤ ‖2p‖}` of `K_v`, and model regions `S`, `S'` whose summand projections are the
  product regions `Φ(∏_i log A_i)` and `Φ(∏_i A_i)`: the log-link of the `F`-prime-strip `P` maps
  every `x ∈ A_i` to `ι(log x)`, and the packet log-volumes at `Prc(n,∘D⊢_T)` of the Kummer images
  of `S` and `S'` agree. Inputs: WP-L's `logLink_prop12_iii_borel` (Prop 1.2 (iii), factor by
  factor) and `LogShell.componentVol_image_pi_congr` (the packet's Haar measure on product regions
  is `κ_Φ · ∏ μ_v(A_i)`, uniqueness of Haar measure, `LogShell/PacketProduct.lean`).
* `packetVol_logLink_multi_eq`: the common value is
  `componentVol (Φ(O_v^σ)) + (Σ_i logVol_v(A_i)) / [T : ℚ_p]` when every `A_i` has positive
  measure (`LogShell.componentVol_image_pi`).
* `thm311_ii_a_packetLogLinkMulti`: the same at the vertex `(n, m)` of WP-Λ's lattice, for the
  `F`-prime-strip with label `t` of `ht D (n, m)`; added to `Thm311ii` (`Thm311.lean`).

**What these statements depend on.** The packet side depends only on the concrete packet `T` (the
number field and the places `c t ∣ p`), on `Φ`, and on `kumPacket`, which is the identity on each
factor **by construction** (WP-ii). The log-link enters only through WP-L's `logLinkUnits` of the
strip at the place `v = c α`, which **by definition** does not depend on the strip (WP-L,
`LogLink/Prop12Borel.lean`, `TODO(MR26)`). So the statement is the same for every `F`-prime-strip
and every vertex `(n, m)`: it does **not** distinguish the vertices of a column. The log-link of
the label `α` is applied in every coordinate `i ∈ σ`; the other labels `β ≠ α` enter only through
`Φ` (the text's "for any `α ∈ A`").

**Deviations from the text.** The text's statement is about the realified semi-simplifications
`R^ss(−)` (isomorphisms of monoids compatible with the log-volume maps). Here only the induced
statement on the product regions `Φ(∏ A_i)` (the image of `Sub(K_v)^σ → Sub(T)`) is formalised:
equality of log-volumes, and the formula above. `R^ss` itself is not formalised. The
`α`-independent variant over `ℚ_p` (`R^ss(ℚ_p)^{⊗ d_A}`) is not stated (the generic
`componentVol_image_pi_congr` applies with `k = ℚ_p`, but Prop 1.2 (iii) for `ℚ_p` is not
instantiated). `V^arc` is not treated.
-/

noncomputable section

namespace Iut.Multiradial

open MeasureTheory Metric NumberField Iut.LocalConstruct Iut.HodgeTheater Iut.Multiradial.LogShell
  Iut.Multiradial.PrimeStrip Iut.Multiradial.ModFrob Iut.Reconstruction PadicLogVolume PadicField
open scoped TensorProduct

namespace Kummer

variable {D : InitialThetaData.{0}}

/-- **The packet `⊗_t K_{c t}` as a `K_v`-algebra through the factor `α`** (`v = c α`):
`x ↦ 1 ⊗ ⋯ ⊗ x ⊗ ⋯ ⊗ 1` after `K_v ≅ K_{c α}` (`kvFactorAlgEquiv`). -/
def kvTensorAlgHom {j : Fin (lstar D + 1)} {p : Nat.Primes} (c : Fin (j + 1) → Vp D p)
    (α : Fin (j + 1)) :
    letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
    Kv D (c α).1 →ₐ[ℚ_[p]] Tensor D.Kt (.finite p) (fun t => placeOf (c t).1) :=
  letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
  (factorAlgHom p (fun t => placeOf (c t).1) α).comp (kvFactorAlgEquiv (c α)).toAlgHom

/-- **Coordinates of the packet over the factor `K_v`**: a `ℚ_p`-linear isomorphism
`Φ : K_v^d ≅ ⊗_t K_{c t}` which is `K_v`-linear for `kvTensorAlgHom`, with
`[K_v : ℚ_p] · d = [T : ℚ_p]`. -/
theorem exists_kvCoords {j : Fin (lstar D + 1)} {p : Nat.Primes} (c : Fin (j + 1) → Vp D p)
    (α : Fin (j + 1)) :
    letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
    ∃ (d : ℕ) (Φ : (Fin d → Kv D (c α).1) ≃ₗ[ℚ_[p]]
        Tensor D.Kt (.finite p) (fun t => placeOf (c t).1)),
      (∀ (x : Kv D (c α).1) (y : Fin d → Kv D (c α).1), Φ (x • y) = kvTensorAlgHom c α x * Φ y) ∧
      Module.finrank ℚ_[p] (Kv D (c α).1) * d =
        Module.finrank ℚ_[p] (Tensor D.Kt (.finite p) (fun t => placeOf (c t).1)) := by
  letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
  haveI : FiniteDimensional ℚ_[p] (Kv D (c α).1) := finite_padicAlgebra (c α).2
  exact exists_semilinear_coords (kvTensorAlgHom c α)

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv

/-- Prop 1.2 (iii) for the Haar measure of `K_v`, read for `Measure.addHaar` (WP-L's
`logLink_prop12_iii_borel`). -/
theorem addHaar_padicLog_image (P : FStrip D) (w : Vnon D)
    [MeasurableSpace (Kv D w)] [BorelSpace (Kv D w)] {A : Set (Kv D w)}
    (hA : MeasurableSet A) (hAS : A ⊆ closedBall 1 ‖2 * ((pv D w : ℕ) : Kv D w)‖) :
    (∀ x ∈ A, ∃ hx : ‖x - 1‖ < 1,
        LogLink.logRingEquiv (pv D w)
            (LogLink.logLinkUnits P w (LogLink.unitOfKv w (principalToUnitGroup hball_auto hx))) =
          LogLink.iotaV w (padicLog x)) ∧
      (Measure.addHaar : Measure (Kv D w)) (padicLog '' A) = Measure.addHaar A := by
  obtain ⟨h1, h2, -⟩ := LogLink.logLink_prop12_iii_borel w P Measure.addHaar
    (addHaar_closedBall_ne_top (Kv D w) 1) hA hAS
  exact ⟨h1, h2⟩

/-- **IUT III, Proposition 3.9 (iv)(b) for the packets of capsule `j` at `V^non`, any number of
labels** (in the form of Rem 3.9.4 (v): the `σ`-th tensor power of Prop 1.2 (iii) for the factor
`K_v`, `v = c α`): for every `F`-prime-strip `P`, every `ℚ_p`-linear isomorphism
`Φ : K_v^σ ≅ ⊗_t K_{c t}`, every family `A_i` of Borel sets of deep units of `K_v` and model
regions `S`, `S'` with summand projections `Φ(∏ log A_i)`, `Φ(∏ A_i)`: the log-link of `P` maps
every `x ∈ A_i` to `ι(log x)`, and the packet log-volumes at `Prc(n,∘D⊢_T)` of the Kummer images of
`S` and `S'` agree. -/
theorem packetVol_logLink_multi (P : FStrip D) (n : ℤ) {j : Fin (lstar D + 1)} {p : Nat.Primes}
    (c : Fin (j + 1) → Vp D p) (α : Fin (j + 1)) {σ : Type} [Fintype σ]
    [MeasurableSpace (Kv D (c α).1)] [BorelSpace (Kv D (c α).1)]
    (Φ : letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
      (σ → Kv D (c α).1) ≃ₗ[ℚ_[p]] Tensor D.Kt (.finite p) (fun t => placeOf (c t).1))
    {A : σ → Set (Kv D (c α).1)} (hA : ∀ i, MeasurableSet (A i))
    (hAS : ∀ i, A i ⊆ closedBall 1 ‖2 * ((pv D (c α).1 : ℕ) : Kv D (c α).1)‖)
    (S S' : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)))
    (hS : LinAutFamily.packetProj ℚ_[p] c '' S = Φ '' Set.univ.pi fun i => padicLog '' A i)
    (hS' : LinAutFamily.packetProj ℚ_[p] c '' S' = Φ '' Set.univ.pi A) :
    (∀ i, ∀ x ∈ A i, ∃ hx : ‖x - 1‖ < 1,
        LogLink.logRingEquiv (pv D (c α).1)
            (LogLink.logLinkUnits P (c α).1
              (LogLink.unitOfKv (c α).1 (principalToUnitGroup hball_auto hx))) =
          LogLink.iotaV (c α).1 (padicLog x)) ∧
      packetVol (coricProc D n) j p c (kumPacket n j p '' S) =
        packetVol (coricProc D n) j p c (kumPacket n j p '' S') := by
  letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
  haveI : FiniteDimensional ℚ_[p] (Kv D (c α).1) := finite_padicAlgebra (c α).2
  haveI : ContinuousSMul ℚ_[p] (Kv D (c α).1) :=
    continuousSMul_of_algebraMap ℚ_[p] _ (continuous_padicEmb (c α).2)
  refine ⟨fun i => (addHaar_padicLog_image P (c α).1 (hA i) (hAS i)).1, ?_⟩
  rw [packetVol_kumPacket, packetVol_kumPacket, hS, hS']
  exact componentVol_image_pi_congr Φ A (fun i => padicLog '' A i)
    (fun i => (addHaar_padicLog_image P (c α).1 (hA i) (hAS i)).2)

/-- **The common value in `packetVol_logLink_multi`**: if every `A_i ⊆ K_v` has positive Haar
measure, the packet log-volume of the Kummer image of `S'` is
`componentVol (Φ(O_v^σ)) + (Σ_i logVol_v(A_i)) / [T : ℚ_p]` (`LogShell.componentVol_image_pi`). -/
theorem packetVol_logLink_multi_eq (n : ℤ) {j : Fin (lstar D + 1)} {p : Nat.Primes}
    (c : Fin (j + 1) → Vp D p) (α : Fin (j + 1)) {σ : Type} [Fintype σ]
    [MeasurableSpace (Kv D (c α).1)] [BorelSpace (Kv D (c α).1)]
    (Φ : letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
      (σ → Kv D (c α).1) ≃ₗ[ℚ_[p]] Tensor D.Kt (.finite p) (fun t => placeOf (c t).1))
    {A : σ → Set (Kv D (c α).1)} (h0 : ∀ i, (Measure.addHaar : Measure (Kv D (c α).1)) (A i) ≠ 0)
    (hAS : ∀ i, A i ⊆ closedBall 1 ‖2 * ((pv D (c α).1 : ℕ) : Kv D (c α).1)‖)
    (S' : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)))
    (hS' : LinAutFamily.packetProj ℚ_[p] c '' S' = Φ '' Set.univ.pi A) :
    packetVol (coricProc D n) j p c (kumPacket n j p '' S') =
      componentVol (.finite p) (fun t => placeOf (c t).1)
          (Φ '' Set.univ.pi fun _ => closedBall 0 1) +
        (∑ i, logVol (Kv D (c α).1) (A i)) /
          Module.finrank ℚ_[p] (Tensor D.Kt (.finite p) (fun t => placeOf (c t).1)) := by
  letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
  haveI : FiniteDimensional ℚ_[p] (Kv D (c α).1) := finite_padicAlgebra (c α).2
  haveI : ContinuousSMul ℚ_[p] (Kv D (c α).1) :=
    continuousSMul_of_algebraMap ℚ_[p] _ (continuous_padicEmb (c α).2)
  have htop : ∀ i, (Measure.addHaar : Measure (Kv D (c α).1)) (A i) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top (isCompact_closedBall (1 : Kv D (c α).1) _).measure_lt_top.ne
      (measure_mono (hAS i))
  rw [packetVol_kumPacket, hS']
  exact componentVol_image_pi Φ A h0 htop

variable (D) in
/-- **Theorem 3.11 (ii)(a), the last sentence ("compatible, relative to the log-links of the `n`-th
column, with the respective log-volumes [cf. Proposition 3.9, (iv)]"), for the packets of every
capsule `j` at `V^non`**, at the vertex `(n, m)` of WP-Λ's log-theta-lattice:
`packetVol_logLink_multi` for the `F`-prime-strip with label `t` of `ht D (n, m)`. It holds for
every strip alike (module docstring). -/
theorem thm311_ii_a_packetLogLinkMulti (n m : ℤ) (t : ZMod D.ℓ) {j : Fin (lstar D + 1)}
    {p : Nat.Primes} (c : Fin (j + 1) → Vp D p) (α : Fin (j + 1)) {σ : Type} [Fintype σ]
    [MeasurableSpace (Kv D (c α).1)] [BorelSpace (Kv D (c α).1)]
    (Φ : letI : Algebra ℚ_[p] (Kv D (c α).1) := padicAlgebra (p := p) (c α).2
      (σ → Kv D (c α).1) ≃ₗ[ℚ_[p]] Tensor D.Kt (.finite p) (fun t => placeOf (c t).1))
    {A : σ → Set (Kv D (c α).1)} (hA : ∀ i, MeasurableSet (A i))
    (hAS : ∀ i, A i ⊆ closedBall 1 ‖2 * ((pv D (c α).1 : ℕ) : Kv D (c α).1)‖)
    (S S' : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)))
    (hS : LinAutFamily.packetProj ℚ_[p] c '' S = Φ '' Set.univ.pi fun i => padicLog '' A i)
    (hS' : LinAutFamily.packetProj ℚ_[p] c '' S' = Φ '' Set.univ.pi A) :
    (∀ i, ∀ x ∈ A i, ∃ hx : ‖x - 1‖ < 1,
        LogLink.logRingEquiv (pv D (c α).1)
            (LogLink.logLinkUnits ((ht D (n, m)).FT (labelAt (ht D (n, m)) t)) (c α).1
              (LogLink.unitOfKv (c α).1 (principalToUnitGroup hball_auto hx))) =
          LogLink.iotaV (c α).1 (padicLog x)) ∧
      packetVol (coricProc D n) j p c (kumPacket n j p '' S) =
        packetVol (coricProc D n) j p c (kumPacket n j p '' S') :=
  packetVol_logLink_multi _ n c α Φ hA hAS S S' hS hS'

end Kummer

end Iut.Multiradial
