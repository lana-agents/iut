/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Concrete.LocalConstruct.ThetaAdmissible
import Iut.Multiradial.LogShell.TensorPacket
import Iut.Multiradial.ModFrob.HaarModulus

/-!
# Packet log-volumes vs Haar log-volumes of `K_v` (IUT III, Prop 3.9 (i), (iii); WP-P39)

IUT III, Proposition 3.9 (i) (`references/iut3.txt` l.6608–6640): "the `p_{v_ℚ}`-adic log-volume
on each of the direct summand `p_{v_ℚ}`-adic fields of `I^ℚ(^αF_{v_ℚ})`, `I^ℚ(^AF_{v_ℚ})`, and
`I^ℚ(^{A,α}F_v)` [...] determines [cf. [AbsTopIII], Proposition 5.7, (i)] log-volumes [...]
such that
the log-volume of each of the "local holomorphic" integral structures of Proposition 3.1, (ii) [...]
is equal to zero. Here, we assume that these log-volumes are normalized so that multiplication of
an element of `M(−)` by `p_v` corresponds to adding the quantity `−log(p_v) ∈ ℝ`; we shall refer to
this normalization as the packet-normalization."

There are two local log-volumes in the library at `v ∈ V^non`:

* WP-A3's packet log-volume `componentVol (.finite p) c` on the concrete packets
  `⊗_{t} K_{c t}` (`Concrete/LocalConstruct/Volume.lean`): Haar measure of the packet, normalised by
  the maximal order `(R_I)^∼` (the integral closure of `ℤ_p`), divided by the `ℚ_p`-dimension.
  This is the text's packet normalisation. `packetVol` of `TensorPacket` is `componentVol` of
  the readings (`LogShell/TensorPacket.lean`).
* WP-MOD's `ModFrob.logVol` on the completion `K_v`: Haar measure of `K_v` normalised by `O_{K_v}`
  (`ModFrob/Haar.lean`). This is the one that computes the global degrees of `F^⊛_mod`
  (`deg_eq_logVol_weight`, with `c_v = 1`, `ModFrob/HaarModulus.lean`).

This file identifies them on the packets with **one** label (`ι` a subsingleton, e.g. the capsule
`j = 0`, i.e. `S^±_1`):

## Main results (proved, no named hypothesis)

* **`image_closedBall_algEquiv`**, **`componentVol_image_algEquiv`** (generic): for any
  `ℚ_p`-algebra isomorphism `E : L ≅ ⊗_t K_{c t}` from a proper ultrametric normed field `L`
  (finite-dimensional over `ℚ_p`, continuous scalar action), `E(O_L) = (R_I)^∼` and
  `componentVol (E(S)) = logVol_L(S) / [L : ℚ_p]`. The results below are instances.
* `oneFactorAlgEquiv`: `⊗_{t ∈ ι} K_{c t} ≅ K_{c i₀}` as `ℚ_p`-algebras (Mathlib's
  `PiTensorProduct.subsingletonEquiv` is multiplicative). `oneFactorEquiv`: the composite
  `E : K_v ≅ ⊗_{t ∈ ι} K_{c t}` with WP-A3's `completionAlgEquivFactor`, for the place
  `v = c i₀ ∣ p`.
* **`image_closedBall_oneFactorEquiv`**: `E(O_{K_v}) = (R_I)^∼`. The maximal order of the
  one-factor packet is the unit ball of `K_v`. `⊆`: `E(O_{K_v})` is a bounded `ℤ_p`-subalgebra,
  hence finitely generated (WP-A3's `fg_of_subset_closedBall`), so its elements are integral. `⊇`:
  `E⁻¹((R_I)^∼)` is a bounded subring of `K_v`, so it lies in `O_{K_v}`.
* **`componentVol_oneFactorEquiv`**: for every `S ⊆ K_v`,
  `componentVol (E(S)) = logVol_v(S) / [K_v : ℚ_p]`.
  So the packet log-volume of the one-factor packet is `[K_v : ℚ_p]⁻¹` times the Haar log-volume
  of `ModFrob/Haar.lean`. Both are normalised by `O_{K_v}`; the factor `[K_v : ℚ_p]⁻¹` is the
  packet normalisation.
* `componentVol_oneFactorEquiv_smul`: `componentVol (E(x · O_{K_v})) = log ‖x‖_v / [K_v : ℚ_p]`
  (with `c_v = 1`).
* **`norm_prime_eq`** (corollary: the local degree formula for Mathlib's normalised norm):
  `‖p‖_v = p^{-[K_v : ℚ_p]}`. Since `‖p‖_v = N(v)^{-e_v} = p^{-e_v f_v}` for Mathlib's norm, this
  amounts to `e_v f_v = [K_v : ℚ_p]` (that equation itself is not stated in Lean). Obtained by
  comparing the scaling laws of the two normalisations (`componentVol_prime_preimage'` and
  `logVol_adicCompletion`).

**Inputs used.** Only the number field, the place `v ∣ p` and the concrete packets of
`Concrete/LocalConstruct`. Nothing from the D-data or from IUT. The D-instances and Prop 3.9 (iv)
for the one-label packets are in `Kummer/PacketLogLink.lean`; the degree with packet log-volumes is
`ModFrob/PacketDeg.lean`.

## Not done

* Packets with several labels: there the packet `⊗_t K_{c t}` is not a field, so the comparison
  with the Haar log-volume of one `K_v` does not apply. Product regions `Φ(∏ A_i)` for a
  `ℚ_p`-linear `Φ : k^σ ≅ ⊗_t K_{c t}` are treated in `LogShell/PacketProduct.lean` (WP-P39b); the
  regions `⊗_t (x_t O_{c t})` are not computed.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.LogShell

open MeasureTheory Metric NumberField Iut.LocalConstruct Iut.Multiradial.ModFrob
open scoped TensorProduct Pointwise

section OneFactor

variable {K : Type} [Field K] [NumberField K] (p : Nat.Primes) {ι : Type} [Fintype ι]
  [Subsingleton ι] (i₀ : ι) (c : ι → Iut.Place K)

/-- **A one-label packet is its factor**: `⊗_{t ∈ ι} K_{c t} ≅ K_{c i₀}` as `ℚ_p`-algebras
(`ι` a subsingleton). -/
def oneFactorAlgEquiv : Tensor K (.finite p) c ≃ₐ[ℚ_[p]] Factor K p (c i₀) :=
  AlgEquiv.ofLinearEquiv
    (PiTensorProduct.subsingletonEquiv (R := ℚ_[p]) (s := fun t => Factor K p (c t)) i₀)
    (by
      rw [PiTensorProduct.one_def, PiTensorProduct.subsingletonEquiv_apply_tprod]
      rfl)
    (by
      intro x y
      induction x using PiTensorProduct.induction_on with
      | smul_tprod r f =>
        induction y using PiTensorProduct.induction_on with
        | smul_tprod s g =>
          rw [smul_mul_smul_comm, PiTensorProduct.tprod_mul_tprod, map_smul, map_smul, map_smul,
            PiTensorProduct.subsingletonEquiv_apply_tprod,
            PiTensorProduct.subsingletonEquiv_apply_tprod,
            PiTensorProduct.subsingletonEquiv_apply_tprod, smul_mul_smul_comm]
          rfl
        | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
      | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul])

variable {c} (h : IsOver K p (c i₀))

/-- **`E : K_v ≅ ⊗_{t ∈ ι} K_{c t}`**, `v = c i₀ ∣ p`, as `ℚ_p`-algebras (`ℚ_p`-structure of `K_v`:
`padicAlgebra`). -/
def oneFactorEquiv :
    letI := padicAlgebra h.residueChar_finPart
    completionAt K (finPart K (c i₀)) ≃ₐ[ℚ_[p]] Tensor K (.finite p) c :=
  letI := padicAlgebra h.residueChar_finPart
  (completionAlgEquivFactor p (c i₀) h).trans (oneFactorAlgEquiv p i₀ c).symm

end OneFactor

/-! ### Any `ℚ_p`-algebra isomorphism of an ultrametric field onto a packet -/

section AlgEquiv

variable {K : Type} [Field K] [NumberField K] (p : Nat.Primes) {ι : Type} [Fintype ι]
  {c : ι → Iut.Place K} {L : Type*} [NormedField L] [IsUltrametricDist L] [ProperSpace L]
  [Algebra ℚ_[p] L] [FiniteDimensional ℚ_[p] L] [ContinuousSMul ℚ_[p] L]

/-- `‖r‖ ≤ 1` for `r ∈ ℤ_p` in an ultrametric `ℚ_p`-algebra (density of `ℕ` in `ℤ_p`). -/
lemma norm_algebraMap_padicInt_le_one (r : ℤ_[p]) : ‖algebraMap ℚ_[p] L (r : ℚ_[p])‖ ≤ 1 := by
  have hcont : Continuous fun r : ℚ_[p] => algebraMap ℚ_[p] L r := by
    simp_rw [Algebra.algebraMap_eq_smul_one]
    exact continuous_id.smul continuous_const
  have hcl : IsClosed {r : ℤ_[p] | ‖algebraMap ℚ_[p] L (r : ℚ_[p])‖ ≤ 1} :=
    isClosed_le (hcont.comp continuous_subtype_val).norm continuous_const
  refine PadicInt.denseRange_natCast.induction_on r hcl fun n => ?_
  change ‖algebraMap ℚ_[p] L (((n : ℤ_[p]) : ℚ_[p]))‖ ≤ 1
  rw [PadicInt.coe_natCast, map_natCast]
  exact IsUltrametricDist.norm_natCast_le_one _ n

variable {p} (E : L ≃ₐ[ℚ_[p]] Tensor K (.finite p) c)

/-- `E(O_L)` as a `ℤ_p`-subalgebra of the packet. -/
def unitBallSubalgebra : Subalgebra ℤ_[p] (Tensor K (.finite p) c) where
  carrier := E '' closedBall 0 1
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a * b, ?_, map_mul _ a b⟩
    rw [mem_closedBall_zero_iff] at ha hb ⊢
    rw [norm_mul]
    exact mul_le_one₀ ha (norm_nonneg _) hb
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨a + b, ?_, map_add _ a b⟩
    rw [mem_closedBall_zero_iff] at ha hb ⊢
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  algebraMap_mem' := by
    intro r
    refine ⟨algebraMap ℚ_[p] L (r : ℚ_[p]), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact norm_algebraMap_padicInt_le_one p r
    · rw [AlgEquiv.commutes, algebraMap_padicInt_apply]

/-- **The maximal order of the packet is the image of the unit ball**: `E(O_L) = (R_I)^∼`, for any
`ℚ_p`-algebra isomorphism `E` of an ultrametric proper field `L` onto a packet. `⊆`: `E(O_L)` is a
bounded `ℤ_p`-subalgebra, hence finitely generated (`fg_of_subset_closedBall`). `⊇`: `E⁻¹((R_I)^∼)`
is a bounded subring of `L`, so it lies in `O_L`. -/
theorem image_closedBall_algEquiv : E '' closedBall 0 1 = integral p c := by
  have hE : Continuous E := LinearMap.continuous_of_finiteDimensional E.toLinearMap
  have hE' : Continuous E.symm := LinearMap.continuous_of_finiteDimensional E.symm.toLinearMap
  apply Set.Subset.antisymm
  · have hcpt : IsCompact (E '' closedBall 0 1) := (isCompact_closedBall _ _).image hE
    obtain ⟨M, hM⟩ := (isBounded_iff_subset_closedBall 0).1 hcpt.isBounded
    have hfg : (unitBallSubalgebra E).toSubmodule.FG := fg_of_subset_closedBall p c _ M hM
    intro y hy
    exact IsIntegral.of_mem_of_fg (unitBallSubalgebra E) hfg y hy
  · intro y hy
    have hcpt : IsCompact (E.symm '' integral p c) := (isCompact_integral p c).image hE'
    obtain ⟨M, hM⟩ := (isBounded_iff_forall_norm_le).1 hcpt.isBounded
    refine ⟨E.symm y, ?_, E.apply_symm_apply y⟩
    rw [mem_closedBall_zero_iff]
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt M hlt
    have hpow : y ^ n ∈ integral p c := Subalgebra.pow_mem _ hy n
    have := hM _ ⟨y ^ n, hpow, rfl⟩
    rw [map_pow, norm_pow] at this
    exact absurd this (not_le.2 hn)

variable [MeasurableSpace L] [BorelSpace L]

/-- **The packet log-volume is the Haar log-volume of `L` divided by `[L : ℚ_p]`**:
`componentVol (E(S)) = logVol_L(S) / [L : ℚ_p]` for every `S ⊆ L`. -/
theorem componentVol_image_algEquiv (S : Set L) :
    componentVol (.finite p) c (E '' S) = logVol L S / Module.finrank ℚ_[p] L := by
  have hE : Continuous E := LinearMap.continuous_of_finiteDimensional E.toLinearMap
  have hE' : Continuous E.symm := LinearMap.continuous_of_finiteDimensional E.symm.toLinearMap
  let F : L ≃L[ℚ_[p]] Tensor K (.finite p) c :=
    { E.toLinearEquiv with continuous_toFun := hE, continuous_invFun := hE' }
  let ν : Measure L := (haar (.finite p) c).map F.symm
  have hνU : ∀ U, ν U = haar (.finite p) c (E '' U) := by
    intro U
    change Measure.map F.symm.toHomeomorph.toMeasurableEquiv (haar (.finite p) c) U = _
    rw [MeasurableEquiv.map_apply]
    congr 1
    exact (F.toLinearEquiv.image_eq_preimage_symm U).symm
  have hν : ν = Measure.addHaarScalarFactor ν Measure.addHaar • Measure.addHaar :=
    Measure.isAddLeftInvariant_eq_smul ν Measure.addHaar
  set k := Measure.addHaarScalarFactor ν Measure.addHaar
  have himg : ∀ U, haar (.finite p) c (E '' U) =
      (k : ENNReal) * (Measure.addHaar : Measure L) U := by
    intro U
    rw [← hνU, hν]
    rfl
  have hI : integralAt (.finite p) c = E '' closedBall 0 1 := (image_closedBall_algEquiv E).symm
  have hk : (k : ℝ) ≠ 0 := by
    intro hk0
    have hpos := haar_integralAt_pos (vQ := .finite p) (c := c)
    rw [hI, himg, show (k : ENNReal) = 0 by exact_mod_cast hk0, zero_mul] at hpos
    exact lt_irrefl _ hpos
  have hdim : Module.finrank (baseField (.finite p)) (Tensor K (.finite p) c) =
      Module.finrank ℚ_[p] L :=
    E.toLinearEquiv.finrank_eq.symm
  unfold componentVol logVol
  rw [hI, himg, himg, hdim, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    mul_div_mul_left _ _ hk]

end AlgEquiv

/-! ### The one-label packets -/

section OneFactor

variable {K : Type} [Field K] [NumberField K] (p : Nat.Primes) {ι : Type} [Fintype ι]
  [Subsingleton ι] (i₀ : ι) {c : ι → Iut.Place K} (h : IsOver K p (c i₀))

/-- **The maximal order of a one-label packet is the unit ball of `K_v`**:
`E(O_{K_v}) = (R_I)^∼`. -/
theorem image_closedBall_oneFactorEquiv :
    letI := padicAlgebra h.residueChar_finPart
    oneFactorEquiv p i₀ h '' closedBall 0 1 = integral p c := by
  letI := padicAlgebra h.residueChar_finPart
  haveI := finite_padicAlgebra h.residueChar_finPart
  haveI : ContinuousSMul ℚ_[p] (completionAt K (finPart K (c i₀))) :=
    continuousSMul_of_algebraMap ℚ_[p] _ (continuous_padicEmb h.residueChar_finPart)
  exact image_closedBall_algEquiv _

variable [MeasurableSpace (completionAt K (finPart K (c i₀)))]
  [BorelSpace (completionAt K (finPart K (c i₀)))]

/-- **The packet log-volume of a one-label packet is the Haar log-volume of `K_v` divided by
`[K_v : ℚ_p]`**: `componentVol (E(S)) = logVol_v(S) / [K_v : ℚ_p]` for every `S ⊆ K_v`. -/
theorem componentVol_oneFactorEquiv (S : Set (completionAt K (finPart K (c i₀)))) :
    letI := padicAlgebra h.residueChar_finPart
    componentVol (.finite p) c (oneFactorEquiv p i₀ h '' S) =
      logVol (completionAt K (finPart K (c i₀))) S /
        Module.finrank ℚ_[p] (completionAt K (finPart K (c i₀))) := by
  letI := padicAlgebra h.residueChar_finPart
  haveI := finite_padicAlgebra h.residueChar_finPart
  haveI : ContinuousSMul ℚ_[p] (completionAt K (finPart K (c i₀))) :=
    continuousSMul_of_algebraMap ℚ_[p] _ (continuous_padicEmb h.residueChar_finPart)
  exact componentVol_image_algEquiv _ S

/-- `componentVol (E(x · O_{K_v})) = log ‖x‖_v / [K_v : ℚ_p]` (Mathlib's normalised `‖·‖_v`;
`c_v = 1`, `logVol_adicCompletion`). -/
theorem componentVol_oneFactorEquiv_smul (x : (completionAt K (finPart K (c i₀)))ˣ) :
    letI := padicAlgebra h.residueChar_finPart
    componentVol (.finite p) c
        (oneFactorEquiv p i₀ h '' ((x : completionAt K (finPart K (c i₀))) • closedBall 0 1)) =
      Real.log ‖(x : completionAt K (finPart K (c i₀)))‖ /
        Module.finrank ℚ_[p] (completionAt K (finPart K (c i₀))) := by
  rw [componentVol_oneFactorEquiv, logVol_adicCompletion]

omit [Fintype ι] [MeasurableSpace (completionAt K (finPart K (c i₀)))]
  [BorelSpace (completionAt K (finPart K (c i₀)))] in
/-- **The local degree formula for Mathlib's normalised norm**: `‖p‖_v = p^{-[K_v : ℚ_p]}` (i.e.
`e_v f_v = [K_v : ℚ_p]`). Obtained by comparing the scaling law of the packet normalisation
(`componentVol_prime_preimage'`, `μ^log(p⁻¹ U) = μ^log(U) + log p`) with the Haar modulus
`Δ = ‖·‖_v` of `K_v` (`logVol_adicCompletion`) via `componentVol_oneFactorEquiv`. -/
theorem norm_prime_eq [Finite ι] :
    letI := padicAlgebra h.residueChar_finPart
    ‖((p : ℕ) : completionAt K (finPart K (c i₀)))‖ =
      (p : ℝ) ^ (-(Module.finrank ℚ_[p] (completionAt K (finPart K (c i₀))) : ℤ)) := by
  haveI := Fintype.ofFinite ι
  letI := padicAlgebra h.residueChar_finPart
  haveI := finite_padicAlgebra h.residueChar_finPart
  set E := oneFactorEquiv p i₀ h
  have hc : ∀ t, IsOver K p (c t) := fun t => Subsingleton.elim i₀ t ▸ h
  have hp0 : ((p : ℕ) : completionAt K (finPart K (c i₀))) ≠ 0 :=
    Nat.cast_ne_zero.2 p.2.ne_zero
  set u : (completionAt K (finPart K (c i₀)))ˣ := (Units.mk0 _ hp0)⁻¹ with hu
  have hu' : (u : completionAt K (finPart K (c i₀))) = ((p : ℕ) : completionAt K _)⁻¹ := by
    rw [hu, Units.val_inv_eq_inv_val, Units.val_mk0]
  have hset : (fun x => ((p : ℕ) : Tensor K (.finite p) c) * x) ⁻¹' integralAt (.finite p) c =
      E '' ((u : completionAt K (finPart K (c i₀))) • closedBall 0 1) := by
    rw [integralAt_finite, ← image_closedBall_oneFactorEquiv p i₀ h]
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨E.symm y, ⟨x, hx, ?_⟩, E.apply_symm_apply y⟩
      have hx' : x = ((p : ℕ) : completionAt K _) * E.symm y := by
        have hxy' : E x = ((p : ℕ) : Tensor K (.finite p) c) * y := hxy
        rw [← map_natCast E.symm, ← map_mul, ← hxy', E.symm_apply_apply]
      change (u : completionAt K (finPart K (c i₀))) * x = E.symm y
      rw [hu', hx', ← mul_assoc, inv_mul_cancel₀ hp0, one_mul]
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨x, hx, ?_⟩
      have key : E x = ((p : ℕ) : Tensor K (.finite p) c) * E ((u : completionAt K _) * x) := by
        rw [← map_natCast E, ← map_mul, hu', ← mul_assoc, mul_inv_cancel₀ hp0, one_mul]
      exact key
  have h1 := componentVol_prime_preimage' p hc _ (measurableSet_integralAt (.finite p) c)
    (haar_integralAt_pos (vQ := .finite p) (c := c)).ne'
    (haar_integralAt_lt_top (vQ := .finite p) (c := c)).ne
  letI : MeasurableSpace (completionAt K (finPart K (c i₀))) := borel _
  haveI : BorelSpace (completionAt K (finPart K (c i₀))) := ⟨rfl⟩
  rw [componentVol_integral, zero_add, hset, componentVol_oneFactorEquiv_smul, hu', norm_inv,
    Real.log_inv] at h1
  have hd : (0 : ℝ) < Module.finrank ℚ_[p] (completionAt K (finPart K (c i₀))) := by
    haveI : Nontrivial (completionAt K (finPart K (c i₀))) := inferInstance
    exact_mod_cast Module.finrank_pos
  have hlog : Real.log ‖((p : ℕ) : completionAt K (finPart K (c i₀)))‖ =
      Real.log ((p : ℝ) ^ (-(Module.finrank ℚ_[p] (completionAt K (finPart K (c i₀))) : ℤ))) := by
    rw [Real.log_zpow, div_eq_iff hd.ne'] at *
    push_cast
    linarith
  have hp : (0 : ℝ) < p := by exact_mod_cast p.2.pos
  exact Real.log_injOn_pos (norm_pos_iff.2 hp0) (zpow_pos hp _) hlog

end OneFactor

end Iut.Multiradial.LogShell
