/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Concrete.Ind1Invariance
import Iut.Concrete.LocalConstruct.LogShell
import Iut.Concrete.LocalConstruct.Volume
import Iut.Multiradial.LogShell.KummerAction
import Iut.Multiradial.LogShell.Packet
import Iut.Multiradial.LogShell.TensorFrame

/-!
# The tensor packets of the capsules of a procession and their log-volumes (MR30 WP-A3)

IUT III, Proposition 3.2, Proposition 3.9 (i), Theorem 3.11 (i)(a). For an input procession `P`
of `D^⊢`-prime-strips (`Input D`), a capsule `j ≤ ℓ*` and a rational prime `p`, the **tensor
packet**

`I^ℚ(P_j)_p = ⊗_{t ≤ j} ⊕_{v ∣ p} 𝓘^ℚ(P_{j,t,v})`

is built from the capsule alone: every constituent `P_{j,t,v}` is a category equivalent to
`B(G_v)⁰`, and the packet is the contracted product of the families of identifications
`P_{j,t,v} ≌ B(G_v)⁰` with the model packet `⊗_{ℚ_p, t} ⊕_{v ∣ p} K_v` over `∏_{t,v} Aut(G_v)`
(`LogShell/TensorFrame.lean`). Here `Aut(G_v)` acts on `K_v` through the Kummer identification
`𝒪^×(G_v) ⊗ ℚ ≅ K_v` (`kummerAct`, `LogShell/KummerAction.lean`). This action is `ℚ_p`-linear and
preserves the log-shell `𝓘_{K_v}`. The model factor is the factor `K_v` of the concrete packets
(`LocalConstruct.Factor`), so the concrete log-volume `componentVol` applies.

## Main definitions

* `Vp D p`: the places `v ∈ V^non` over `p` (through the section `v ↦ v̲` of the initial Θ-data);
* `kvAct D v σ`: the action of `σ ∈ Aut(G_v)` on `K_v`, and **`factorAct p v σ`**: on the factor
  `LocalConstruct.Factor K p v`, `ℚ_p`-linearly (`factorFamily D p`, a `LinAutFamily`);
* **`TensorPacket P j p`**: the tensor packet of the capsule `j` of `P` at `p`;
* **`tensorPacketFunctor D : Input D ⥤ Type`**: `P ↦ ∏_{j ≤ ℓ*} ∏_p I^ℚ(P_j)_p`, functorial in
  isomorphisms of processions (label permutations included);
* **`packetVol P j p c S`**: the log-volume of a region `S` of the packet in the summand
  `⊗_t K_{c t}` given by a choice `c` of a place `c t ∣ p` for every label (the concrete
  `componentVol`, normalised by `μ^log(R_I^∼) = 0`), read through any identifications.

## Main results

* `componentVol_image_of_preserves`: a `ℚ_p`-linear automorphism of a concrete packet that
  preserves a set of positive finite Haar measure preserves all log-volumes;
  `image_tensorLogShell_congr`: tensor products of factor maps preserving the factor log-shells
  preserve the tensor product of the log-shells `⊗_t 𝓘_{c t}` (`LocalConstruct.tensorLogShell`);
* **`packetVol_eq`**: the log-volume of a region does not depend on the identifications used to
  read it. This is the mono-analytic invariance of the log-volume of IUT III, Proposition 3.9 (i),
  for the indeterminacies of the identifications `P_{j,t,v} ≌ B(G_v)⁰`. These indeterminacies
  include all of `Aut(G_v)`, not only the automorphisms induced by `Aut(K_v)`;
* **`TensorPacket.modelEquiv`**: the packet is the model packet `⊗_{ℚ_p, t} ⊕_{v ∣ p} K_v`, read
  through any identifications (a bijection; reconstruction and rigidity of `B(G_v)⁰`, and the
  triviality of the action of inner automorphisms on `K_v`, `kvAct_inner`);
* **`packetVol_map`**: the log-volume is natural in isomorphisms of processions (with the
  relabelling `c ↦ c ∘ π⁻¹` of the summands). Together with `packetVol_eq`, this is the
  functoriality of the log-volumes required by Theorem 3.11 (i)(a).

## Not done here

* The action of `Ism(P_{j,t,v})` on the packets: `IsmOn` (`LogShell/Ism.lean`) acts on the log-shell
  inside `k∼(G_v) = ℚ ⊗ O^{×μ}(G_v)`, and its transport to `K_v` is not formalised. The (Ind2)
  action on the log-shells of the capsules in `k∼` (not on the `K_v`-factors of `TensorPacket`) is
  `capsuleShells_map_smul` (`LogShell/Packet.lean`).
* The archimedean packets (from `ArcLogShell`, WP-A2) and the weighted sum over the summands `c`
  (`LocalTheory.processionVol` of the concrete container).
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open CategoryTheory NumberField MeasureTheory Iut.Frobenioid Iut.Reconstruction
  Iut.Multiradial.Theater Iut.Multiradial.PrimeStrip Iut.LocalConstruct
open scoped TensorProduct

/-! ### Log-volumes of concrete packets under linear automorphisms -/

section ConcreteVolume

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] (p : Nat.Primes)
  (c : ι → Iut.Place K)

/-- **A `ℚ_p`-linear automorphism of a concrete packet preserving a set `T` of positive finite
Haar measure preserves all normalised log-volumes** (its modulus is `1`). -/
theorem componentVol_image_of_preserves
    (E : Tensor K (.finite p) c ≃ₗ[ℚ_[p]] Tensor K (.finite p) c) (T : Set (Tensor K (.finite p) c))
    (hT0 : haar (.finite p) c T ≠ 0) (hTfin : haar (.finite p) c T ≠ ⊤) (hE : E '' T = T)
    (S : Set (Tensor K (.finite p) c)) :
    componentVol (.finite p) c (E '' S) = componentVol (.finite p) c S := by
  have hcont : Continuous E := LinearMap.continuous_of_finiteDimensional E.toLinearMap
  have hcont' : Continuous E.symm :=
    LinearMap.continuous_of_finiteDimensional E.symm.toLinearMap
  let L : Tensor K (.finite p) c ≃L[ℚ_[p]] Tensor K (.finite p) c :=
    { E with continuous_toFun := hcont, continuous_invFun := hcont' }
  let ν : Measure (Tensor K (.finite p) c) := (haar (.finite p) c).map L.symm
  have hν : ν = Measure.addHaarScalarFactor ν (haar (.finite p) c) • haar (.finite p) c :=
    Measure.isAddLeftInvariant_eq_smul ν (haar (.finite p) c)
  set k := Measure.addHaarScalarFactor ν (haar (.finite p) c)
  have himg : ∀ U : Set (Tensor K (.finite p) c),
      haar (.finite p) c (E '' U) = (k : ENNReal) * haar (.finite p) c U := by
    intro U
    have h1 : ν U = haar (.finite p) c (E '' U) := by
      change Measure.map L.symm.toHomeomorph.toMeasurableEquiv (haar (.finite p) c) U = _
      rw [MeasurableEquiv.map_apply]
      congr 1
      exact (E.image_eq_preimage_symm U).symm
    rw [← h1, hν]
    rfl
  have hk : (k : ENNReal) = 1 := by
    have h := himg T
    rw [hE] at h
    have h' : (k : ENNReal) * haar (.finite p) c T = 1 * haar (.finite p) c T := by
      rw [one_mul]; exact h.symm
    exact (ENNReal.mul_left_inj hT0 hTfin).1 h'
  unfold componentVol
  rw [himg, hk, one_mul]

variable {p c}

/-- **Tensor products of factor maps preserving the factor log-shells preserve the elementary
tensors of log-shells.** -/
theorem image_logShellSet_congr (f : ∀ t, Factor K p (c t) ≃ₗ[ℚ_[p]] Factor K p (c t))
    (hf : ∀ t y, f t y ∈ factorLogShell p (c t) ↔ y ∈ factorLogShell p (c t)) :
    ∀ x ∈ logShellSet p c, PiTensorProduct.congr f x ∈ logShellSet p c := by
  rintro _ ⟨a, rfl⟩
  refine ⟨fun t => ⟨f t (a t), (hf t _).2 (a t).2⟩, ?_⟩
  change PiTensorProduct.tprod ℚ_[p] (fun t => f t (a t)) =
    PiTensorProduct.congr f (PiTensorProduct.tprod ℚ_[p] fun t => (a t : Factor K p (c t)))
  rw [PiTensorProduct.congr_tprod]

theorem congr_mem_tensorLogShell (f : ∀ t, Factor K p (c t) ≃ₗ[ℚ_[p]] Factor K p (c t))
    (hf : ∀ t y, f t y ∈ factorLogShell p (c t) ↔ y ∈ factorLogShell p (c t))
    {x : Tensor K (.finite p) c} (hx : x ∈ tensorLogShell p c) :
    PiTensorProduct.congr f x ∈ tensorLogShell p c := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span (image_logShellSet_congr f hf y hy)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [padicInt_smul_def, LinearEquiv.map_smul, ← padicInt_smul_def]
    exact Submodule.smul_mem _ r hy

/-- **The tensor product of the log-shells is preserved.** -/
theorem image_tensorLogShell_congr (f : ∀ t, Factor K p (c t) ≃ₗ[ℚ_[p]] Factor K p (c t))
    (hf : ∀ t y, f t y ∈ factorLogShell p (c t) ↔ y ∈ factorLogShell p (c t)) :
    PiTensorProduct.congr f '' tensorLogShell p c = tensorLogShell p c := by
  refine Set.Subset.antisymm ?_ fun x hx => ⟨(PiTensorProduct.congr f).symm x, ?_, by simp⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact congr_mem_tensorLogShell f hf hx
  · have hf' : ∀ t y, (f t).symm y ∈ factorLogShell p (c t) ↔ y ∈ factorLogShell p (c t) :=
      fun t y => by rw [← hf t, LinearEquiv.apply_symm_apply]
    have := congr_mem_tensorLogShell (fun t => (f t).symm) hf' hx
    exact this

variable (p c) in
theorem haar_tensorLogShell_ne_zero : haar (.finite p) c (tensorLogShell p c) ≠ 0 :=
  (lt_of_lt_of_le ((isOpen_order p c).measure_pos _ (order_nonempty p c))
    (measure_mono (order_subset_tensorLogShell p c))).ne'

variable (p c) in
theorem haar_tensorLogShell_ne_top : haar (.finite p) c (tensorLogShell p c) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (tensorLogShell_subset_logShell p c))
    (isCompact_logShell p c).measure_lt_top).ne

/-- **Tensor products of factor maps preserving the factor log-shells preserve log-volumes.** -/
theorem componentVol_image_congr (f : ∀ t, Factor K p (c t) ≃ₗ[ℚ_[p]] Factor K p (c t))
    (hf : ∀ t y, f t y ∈ factorLogShell p (c t) ↔ y ∈ factorLogShell p (c t))
    (S : Set (Tensor K (.finite p) c)) :
    componentVol (.finite p) c (PiTensorProduct.congr f '' S) = componentVol (.finite p) c S :=
  componentVol_image_of_preserves p c _ _ (haar_tensorLogShell_ne_zero p c)
    (haar_tensorLogShell_ne_top p c) (image_tensorLogShell_congr f hf) S

end ConcreteVolume

/-! ### The action of `Aut(G_v)` on `K_v` and on the factors -/

section Factor

variable (D : InitialThetaData.{0})

/-- The places `v ∈ V^non` over the rational prime `p` (the residue characteristic of the place
`v̲` of `K` over `v`). -/
abbrev Vp (p : Nat.Primes) : Type := {v : Vnon D // residueChar (D.V.sectFin v) = (p : ℕ)}

variable {D}

/-- The place `v̲` of `K` of a place `v ∈ V^non`. -/
abbrev placeOf (v : Vnon D) : Iut.Place D.Kt := Iut.Place.finite (D.V.sectFin v)

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv isAlgebraic_padicAlg LogLink.algKv

/-- **The action of `σ ∈ Aut(G_v)` on `K_v`** through the Kummer identification
`𝒪^×(G_v) ⊗ ℚ ≅ K_v` (`G_v ≅ Gal(\bar{ℚ}_p/K_v)` by `LogLink.gvEquivKv`). -/
def kvAct (v : Vnon D) (σ : Gv D v ≃ₜ* Gv D v) : Kv D v ≃+ Kv D v :=
  kummerAct (pv D v) (LogLink.gvEquivKv v) σ

theorem kvAct_refl (v : Vnon D) (x : Kv D v) :
    kvAct v (ContinuousMulEquiv.refl (Gv D v)) x = x :=
  kummerAct_refl _ x

theorem kvAct_trans (v : Vnon D) (σ τ : Gv D v ≃ₜ* Gv D v) (x : Kv D v) :
    kvAct v (σ.trans τ) x = kvAct v τ (kvAct v σ x) :=
  kummerAct_trans _ σ τ x

/-- **The action preserves the log-shell `𝓘_{K_v}`.** -/
theorem kvAct_mem_logShell_iff (v : Vnon D) (σ : Gv D v ≃ₜ* Gv D v) (x : Kv D v) :
    kvAct v σ x ∈ Iut.logShell (Kv D v) (pv D v) ↔ x ∈ Iut.logShell (Kv D v) (pv D v) :=
  kummerAct_mem_logShell_iff _ σ x

theorem norm_pv_lt_one (v : Vnon D) : ‖((pv D v : ℕ) : Kv D v)‖ < 1 :=
  norm_natCast_lt_one_completion (p := ⟨pv D v, (factPrime_pv D v).out⟩) rfl

variable {p : Nat.Primes}

theorem isOver_placeOf (v : Vp D p) : IsOver D.Kt p (placeOf v.1) :=
  (isOver_finite_iff p _).2 v.2

/-- **The action of `σ ∈ Aut(G_v)` on `K_v` is `ℚ_p`-linear** (for the `ℚ_p`-structure
`LocalConstruct.padicAlgebra` of the completion), since it preserves the log-shell. -/
def kvActLin (v : Vp D p) (σ : Gv D v.1 ≃ₜ* Gv D v.1) :
    letI := padicAlgebra (p := p) v.2
    Kv D v.1 ≃ₗ[ℚ_[p]] Kv D v.1 :=
  letI := padicAlgebra (p := p) v.2
  kummerActLin (p := pv D v.1) (q := p) (continuous_padicEmb v.2)
    (norm_natCast_lt_one_completion v.2)
    (norm_pv_lt_one v.1) (LogLink.gvEquivKv v.1) σ

theorem kvActLin_apply (v : Vp D p) (σ : Gv D v.1 ≃ₜ* Gv D v.1) (x : Kv D v.1) :
    kvActLin v σ x = kvAct v.1 σ x := rfl

/-- `K_v` is the factor of the concrete packets at `v̲ ∣ p`. -/
def factorEquiv (v : Vp D p) :
    letI := padicAlgebra (p := p) v.2
    Kv D v.1 ≃ₗ[ℚ_[p]] Factor D.Kt p (placeOf v.1) :=
  letI := padicAlgebra (p := p) v.2
  LinearEquiv.ofBijective (factorMkₗ p (placeOf v.1) (isOver_placeOf v))
    ⟨factorMk_injective p _ (isOver_placeOf v), factorMk_surjective p _⟩

theorem factorEquiv_apply (v : Vp D p) (x : Kv D v.1) :
    factorEquiv v x = factorMk p (placeOf v.1) x := rfl

/-- **The action of `σ ∈ Aut(G_v)` on the factor `K_v` of the concrete packets** (`ℚ_p`-linear). -/
def factorAct (v : Vp D p) (σ : Gv D v.1 ≃ₜ* Gv D v.1) :
    Factor D.Kt p (placeOf v.1) ≃ₗ[ℚ_[p]] Factor D.Kt p (placeOf v.1) :=
  letI := padicAlgebra (p := p) v.2
  ((factorEquiv v).symm.trans (kvActLin v σ)).trans (factorEquiv v)

theorem factorAct_factorMk (v : Vp D p) (σ : Gv D v.1 ≃ₜ* Gv D v.1) (x : Kv D v.1) :
    factorAct v σ (factorMk p (placeOf v.1) x) = factorMk p (placeOf v.1) (kvAct v.1 σ x) := by
  letI := padicAlgebra (p := p) v.2
  change factorEquiv v (kvActLin v σ ((factorEquiv v).symm (factorEquiv v x))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- **The action on the factor preserves the factor log-shell.** -/
theorem factorAct_mem_iff (v : Vp D p) (σ : Gv D v.1 ≃ₜ* Gv D v.1)
    (y : Factor D.Kt p (placeOf v.1)) :
    factorAct v σ y ∈ factorLogShell p (placeOf v.1) ↔ y ∈ factorLogShell p (placeOf v.1) := by
  obtain ⟨x, rfl⟩ := factorMk_surjective p (placeOf v.1) y
  have hinj := factorMk_injective p _ (isOver_placeOf v)
  have key : ∀ z : Kv D v.1,
      factorMk p (placeOf v.1) z ∈ factorLogShell p (placeOf v.1) ↔
        z ∈ Iut.logShell (Kv D v.1) (pv D v.1) := by
    intro z
    have hp : (p : ℕ) = pv D v.1 := v.2.symm
    rw [factorLogShell, hinj.mem_set_image]
    exact Iff.of_eq (congrArg (fun q : ℕ => z ∈ Iut.logShell (Kv D v.1) q) hp)
  rw [factorAct_factorMk, key, key, kvAct_mem_logShell_iff]

/-- **Inner automorphisms act trivially on `K_v`** (they act trivially on `𝒪^×(G_v)`). -/
theorem kvAct_inner (v : Vnon D) (σ : Gv D v ≃ₜ* Gv D v) (γ : Gv D v)
    (hσ : ∀ g, σ g = γ * g * γ⁻¹) (x : Kv D v) : kvAct v σ x = x := by
  change monoLogEquiv (p := pv D v) (LogLink.gvEquivKv v)
    (unitsQEquiv σ ((monoLogEquiv (p := pv D v) (LogLink.gvEquivKv v)).symm x)) = x
  rw [unitsQEquiv_inner σ γ hσ, AddEquiv.apply_symm_apply]

theorem factorAct_inner (v : Vp D p) (σ : Gv D v.1 ≃ₜ* Gv D v.1) (γ : Gv D v.1)
    (hσ : ∀ g, σ g = γ * g * γ⁻¹) (y : Factor D.Kt p (placeOf v.1)) : factorAct v σ y = y := by
  obtain ⟨x, rfl⟩ := factorMk_surjective p (placeOf v.1) y
  rw [factorAct_factorMk, kvAct_inner v.1 σ γ hσ]

variable (D p) in
/-- **The functorial `ℚ_p`-linear action of `∏_{v ∣ p} Aut(G_v)` on the factors `K_v`.** -/
def factorFamily :
    LinAutFamily ℚ_[p] (fun v : Vp D p => Gv D v.1) (fun v => Factor D.Kt p (placeOf v.1)) where
  act v σ := factorAct v σ
  act_refl v y := by
    obtain ⟨x, rfl⟩ := factorMk_surjective p (placeOf v.1) y
    rw [factorAct_factorMk, kvAct_refl]
  act_trans v σ τ y := by
    obtain ⟨x, rfl⟩ := factorMk_surjective p (placeOf v.1) y
    rw [factorAct_factorMk, factorAct_factorMk, factorAct_factorMk, kvAct_trans]

end Factor

/-! ### The tensor packets of a procession -/

section Packets

variable {D : InitialThetaData.{0}}

/-- The constituents `P_{j,t,v}` (`v ∣ p`) of the capsule `j` of a procession. -/
abbrev capsuleCat (P : Input D) (j : Fin (lstar D + 1)) (p : Nat.Primes) (t : Fin (j + 1))
    (v : Vp D p) : Type :=
  ((P.obj j t).non.comp v.1).C

/-- **The tensor packet `⊗_{t ≤ j} ⊕_{v ∣ p} 𝓘^ℚ(P_{j,t,v})` of the capsule `j` of `P` at `p`**
(IUT III, Proposition 3.2): the contracted product of the identifications
`P_{j,t,v} ≌ B(G_v)⁰` with `⊗_{ℚ_p, t} ⊕_{v ∣ p} K_v` over `∏_{t,v} Aut(G_v)`. -/
def TensorPacket (P : Input D) (j : Fin (lstar D + 1)) (p : Nat.Primes) : Type :=
  Packet (factorFamily D p) (capsuleCat P j p)

/-- The class of `isoAt f j s` at `v`. -/
abbrev isoAtClass {P Q : Input D} (f : P ⟶ Q) (j : Fin (lstar D + 1)) (p : Nat.Primes)
    (s : Fin (j + 1)) (v : Vp D p) :
    CatIsom (capsuleCat P j p ((Procession.Hom.perm f j).symm s) v) (capsuleCat Q j p s v) :=
  ((Procession.Hom.isoAt f j s).hom :
    (P.obj j ((Procession.Hom.perm f j).symm s)).IsoClass (Q.obj j s)).1 v.1

/-- Transport of the packet of the capsule `j` along an isomorphism of processions. -/
def TensorPacket.map {P Q : Input D} (f : P ⟶ Q) (j : Fin (lstar D + 1)) (p : Nat.Primes) :
    TensorPacket P j p → TensorPacket Q j p :=
  Packet.map (Procession.Hom.perm f j) (isoAtClass f j p)

variable (D) in
/-- **The tensor packets of an input procession** (IUT III, Theorem 3.11 (i)(a)):
`P ↦ ∏_{j ≤ ℓ*} ∏_p ⊗_{t ≤ j} ⊕_{v ∣ p} 𝓘^ℚ(P_{j,t,v})`, a functor on the input groupoid
(isomorphisms of processions, label permutations included). -/
def tensorPacketFunctor : Input D ⥤ Type where
  obj P := ∀ (j : Fin (lstar D + 1)) (p : Nat.Primes), TensorPacket P j p
  map f := TypeCat.ofHom fun x j p => TensorPacket.map f j p (x j p)
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro x
    funext j p
    change Packet.map _ _ (x j p) = x j p
    refine Packet.map_id' (A := factorFamily D p) (X := capsuleCat P j p) _ (fun s v => ?_) (x j p)
    change ((Procession.Hom.isoAt (𝟙 P) j s).hom : (P.obj j s).IsoClass (P.obj j s)).1 v.1 = _
    rw [Procession.Hom.isoAt_id]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    funext j p
    change Packet.map _ _ (x j p) = Packet.map _ _ (Packet.map _ _ (x j p))
    refine Packet.map_comp (A := factorFamily D p) _ _ _ _ _ (fun s v => ?_) (x j p)
    change ((Procession.Hom.isoAt (f ≫ g) j s).hom : _).1 v.1 = _
    rw [Procession.Hom.isoAt_comp]
    rfl

theorem tensorPacketFunctor_map_apply {P Q : Input D} (f : P ⟶ Q)
    (x : (tensorPacketFunctor D).obj P) (j : Fin (lstar D + 1)) (p : Nat.Primes) :
    (tensorPacketFunctor D).map f x j p = TensorPacket.map f j p (x j p) := rfl

/-- **The tensor packet of the capsule is the model packet `⊗_{ℚ_p, t} ⊕_{v ∣ p} K_v`, read
through any identifications** `e_{t,v} : P_{j,t,v} ≌ B(G_v)⁰` (the analogue of `tautEquiv` of
`LogShell/NonArch.lean` for the packets; reconstruction of `B(G_v)⁰`, [Mzk2], Proposition 3.2,
and rigidity, both proved for the profinite `G_v`). -/
def TensorPacket.modelEquiv (P : Input D) (j : Fin (lstar D + 1)) (p : Nat.Primes)
    (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p)) :
    (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) ≃ TensorPacket P j p :=
  Packet.modelEquiv (A := factorFamily D p) (fun _ => orbitEquivRecon_of_profinite)
    (fun _ => hasONSBasis_of_profinite) (fun _ => Theater.isONSComplete_of_compact)
    (fun σ hσ x => (factorFamily D p).packetAct_of_forall σ (fun t v y => by
      obtain ⟨γ, hγ⟩ := hσ t v
      exact factorAct_inner v (σ t v) γ hγ y) x) e

theorem TensorPacket.modelEquiv_apply (P : Input D) (j : Fin (lstar D + 1)) (p : Nat.Primes)
    (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p))
    (x : ⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) :
    TensorPacket.modelEquiv P j p e x = Packet.mk e x := rfl

/-! ### Log-volumes -/

/-- Some identifications of the constituents of the capsule (they exist; the log-volume does not
depend on them, `packetVol_eq`). -/
def someFrames (P : Input D) (j : Fin (lstar D + 1)) (p : Nat.Primes) :
    Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p) :=
  fun t v => ((P.obj j t).non.comp v.1).equiv_model.some

/-- **The log-volume of a region `S` of the tensor packet in the summand `⊗_t K_{c t}`**
(IUT III, Proposition 3.9 (i)): the normalised log-volume `componentVol` of the projection of the
reading of `S` to the summand of the choice `c` of a place `c t ∣ p` for every label. -/
def packetVol (P : Input D) (j : Fin (lstar D + 1)) (p : Nat.Primes) (c : Fin (j + 1) → Vp D p)
    (S : Set (TensorPacket P j p)) : ℝ :=
  componentVol (.finite p) (fun t => placeOf (c t).1)
    (LinAutFamily.packetProj ℚ_[p] c '' Packet.reading (someFrames P j p) S)

/-- **The log-volume does not depend on the identifications** used to read the region: for any
family of identifications `e_{t,v} : P_{j,t,v} ≌ B(G_v)⁰`, the log-volume is the concrete
log-volume of the reading through `e`. -/
theorem packetVol_eq (P : Input D) (j : Fin (lstar D + 1)) (p : Nat.Primes)
    (c : Fin (j + 1) → Vp D p) (S : Set (TensorPacket P j p))
    (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p)) :
    packetVol P j p c S = componentVol (.finite p) (fun t => placeOf (c t).1)
      (LinAutFamily.packetProj ℚ_[p] c '' Packet.reading e S) := by
  obtain ⟨σ, hσ⟩ := Packet.exists_proj_reading_eq (A := factorFamily D p)
    (fun _ => orbitEquivRecon_of_profinite) (someFrames P j p) e
  rw [hσ c S, packetVol]
  exact (componentVol_image_congr (fun t => factorAct (c t) (σ t (c t)))
    (fun t => factorAct_mem_iff (c t) (σ t (c t))) _).symm

theorem packetProj_reindex {j : ℕ} (p : Nat.Primes) (c : Fin (j + 1) → Vp D p)
    (π : Fin (j + 1) ≃ Fin (j + 1))
    (z : ⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) :
    LinAutFamily.packetProj ℚ_[p] (c ∘ π.symm)
        (PiTensorProduct.reindex ℚ_[p] (fun _ => ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) π z) =
      packetReindex (.finite p) (fun t => placeOf (c t).1) π
        (LinAutFamily.packetProj ℚ_[p] c z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod r x =>
    rw [map_smul, map_smul, map_smul, map_smul, PiTensorProduct.reindex_tprod]
    simp only [LinAutFamily.packetProj, PiTensorProduct.map_tprod]
    rw [packetReindex_tprod]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]
    rfl

/-- **The log-volume is natural in isomorphisms of processions**: an isomorphism `f : P ⟶ Q`
with label bijection `π` of the capsule `j` maps a region of the packet of `P` to a region of the
packet of `Q` of the same log-volume, the summand `c` going to the summand `c ∘ π⁻¹`. -/
theorem packetVol_map {P Q : Input D} (f : P ⟶ Q) (j : Fin (lstar D + 1)) (p : Nat.Primes)
    (c : Fin (j + 1) → Vp D p) (S : Set (TensorPacket P j p)) :
    packetVol Q j p (c ∘ (Procession.Hom.perm f j).symm) (TensorPacket.map f j p '' S) =
      packetVol P j p c S := by
  have h : Packet.reading (A := factorFamily D p)
      (fun s v => (isoAtClass f j p s v).out.symm.trans
        (someFrames P j p ((Procession.Hom.perm f j).symm s) v)) (TensorPacket.map f j p '' S) =
      PiTensorProduct.reindex ℚ_[p] (fun _ => ∀ v : Vp D p, Factor D.Kt p (placeOf v.1))
        (Procession.Hom.perm f j) '' Packet.reading (someFrames P j p) S :=
    Packet.reading_mapEquiv _ _ _ S
  have hR : LinAutFamily.packetProj ℚ_[p] (c ∘ (Procession.Hom.perm f j).symm) ''
      (PiTensorProduct.reindex ℚ_[p] (fun _ => ∀ v : Vp D p, Factor D.Kt p (placeOf v.1))
        (Procession.Hom.perm f j) '' Packet.reading (someFrames P j p) S) =
      packetReindex (.finite p) (fun t => placeOf (c t).1) (Procession.Hom.perm f j) ''
        (LinAutFamily.packetProj ℚ_[p] c '' Packet.reading (someFrames P j p) S) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun z _ => packetProj_reindex p c _ z
  rw [packetVol_eq Q j p _ _ (fun s v => (isoAtClass f j p s v).out.symm.trans
    (someFrames P j p ((Procession.Hom.perm f j).symm s) v))]
  erw [h]
  rw [hR]
  exact componentVol_image_packetReindex (.finite p) (fun t => placeOf (c t).1)
    (Procession.Hom.perm f j) _

end Packets

end Iut.Multiradial.LogShell
