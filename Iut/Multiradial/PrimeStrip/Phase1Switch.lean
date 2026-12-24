/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.DeltaCharEt
import Iut.Multiradial.PrimeStrip.PivBadH3

/-!
# Phase I switch for the MR9 `FieldLift` chain (`AbsTopIIICor110h`)

`Plans/MR30Phase1.md`, §3.1 row #12, §4 WP-S and §5. The chain
`FieldLift ⇐ FieldLiftNF ⇐ FieldLiftEt ⇔ FieldLiftEtAlg ⇐ …` (waves 2–10) reduces the restriction
`Aut(F_v) → Aut(F^⊢_v)` (`vdashRes`) to the *local* [AbsTopIII] Thm 1.9 (e) / Cor 1.10 (h) for
`π₁(X̲_v)`: a published, pre-IUT theorem (Mochizuki, *Topics in absolute anabelian geometry III*,
J. Math. Sci. Univ. Tokyo 22 (2015)). For Phase I it is taken as **one** named assumption,

* `AbsTopIIICor110h D v := FieldLiftEtAlg D v` (`scripts/debts.txt`): every automorphism of
  `π₁(X̲_v)` is compatible with a field automorphism of `\bar{ℚ} ⊆ \bar{ℚ}_p`.

The reductions below are proved; they only re-wire existing ones.

* `fieldLiftEt_of_absTopIIICor110h`, `fieldLift_of_absTopIIICor110h` (continuity is automatic,
  `fieldLiftEt_iff_fieldLiftEtAlg`; at `V^bad` along `TempAutExtends`);
* **`pFixedLift_of_absTopIIICor110h`** (every `v ∈ V^non`, with `TempAutExtends` at `V^bad`) and
  **`tauLift_of_absTopIIICor110h`** (`v ∉ V^bad`);
* **`deltaCharacteristic_of_deltaCharacteristicEt`** (new, proved): [AbsAnab] Lemma 1.3.8 for
  `Π_v` follows from the profinite statement `DeltaCharacteristicEt` at every `v`; at `V^bad`
  (tempered `Π_v`) along `TempAutExtends`, since `Π_v → G_v` factors through `tempToEtale`
  (`map_ker_comp_eq`). `DeltaCharacteristicEt` is itself a conclusion of `GkHomRankAt` and
  `DeltaHomRankEt` (`deltaCharacteristicEt_of_homRank`, wave 10).
* **`resInputs_of_absTopIIICor110h_good`** (`v ∉ V^bad`: from `AbsTopIIICor110h` and
  `DeltaCharacteristicEt` only; H3 is proved there) and **`resInputs_of_bad`** (`v ∈ V^bad`);
  **`resInputs_phase1`** for all `v ∈ V^non`, hence `vdashResPhase1` and the input
  `∀ v : Vnon D, ResInputs D v` of `FStrip.vdashClass`, `FStrip.rlfClass` and
  `ThetaHT.isoToD_bijective` (`resInputs_phase1_all`).

**What is not obtained from `AbsTopIIICor110h`.** At `v ∈ V^bad`, `TauLift D v` asks the lift of
`σ ∈ Aut(Π_v)` to map `q̲_v` into its `μ_{2l}`-orbit. This is IUT I, Example 3.2 (vi)(f) (the
étale theta function, [EtTh] Cor 2.8), an IUT-internal claim, not a consequence of the field
statement (a field automorphism of `\bar{ℚ}_p` need not fix `q̲_v`). It stays a hypothesis of
`resInputs_of_bad`, to be proved in WP-B1/WP-H2 (plan §3.2). `TauLiftBad.lean` reduces it
exactly to `FieldLiftFixesJ` (the field automorphism attached to `σ` fixes `j(E_v)`);
proved there only when `ι(j(E_v)) ∈ ℚ_p` (`tauLift_bad_of_mem_padic_phase1`). The other inputs at
`V^bad` (`PivCountable`, `PivGalSurj`, `TempAutExtends`) are rows #7, #8 of plan §3.1.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open NumberField Iut.Frobenioid

/-! ### Kernels along a comparison map -/

section Generic

variable {P Q G : Type*} [Group P] [TopologicalSpace P] [Group Q] [TopologicalSpace Q] [Group G]

/-- If the automorphisms of `Q` preserve `ker φ` and every automorphism of `P` extends to `Q`
along `f`, then the automorphisms of `P` preserve `ker (φ ∘ f)`. -/
theorem map_ker_comp_eq (φ : Q →* G) (f : P →* Q)
    (hφ : ∀ (α : Q ≃ₜ* Q) (q : Q), φ (α q) = 1 ↔ φ q = 1)
    (hf : ∀ σ : P ≃ₜ* P, ∃ σ' : Q ≃ₜ* Q, ∀ g, f (σ g) = σ' (f g)) (α : P ≃ₜ* P) :
    (φ.comp f).ker.map (α : P →* P) = (φ.comp f).ker := by
  have key : ∀ (β : P ≃ₜ* P) (g : P), φ (f (β g)) = 1 ↔ φ (f g) = 1 := fun β g => by
    obtain ⟨β', hβ'⟩ := hf β
    rw [hβ']
    exact hφ β' (f g)
  ext g
  simp only [Subgroup.mem_map, MonoidHom.mem_ker, MonoidHom.comp_apply]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (key α x).2 hx
  · intro hg
    refine ⟨α.symm g, (key α (α.symm g)).1 ?_, α.apply_symm_apply g⟩
    rwa [α.apply_symm_apply]

/-- The automorphisms of `Q` preserve `ker φ` if they preserve the fibre of `1`. -/
theorem map_ker_eq_of_iff (φ : Q →* G) (hφ : ∀ (α : Q ≃ₜ* Q) (q : Q), φ (α q) = 1 ↔ φ q = 1)
    (α : Q ≃ₜ* Q) : φ.ker.map (α : Q →* Q) = φ.ker :=
  map_ker_comp_eq φ (MonoidHom.id Q) hφ (fun σ => ⟨σ, fun _ => rfl⟩) α

end Generic

section AtV

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

/-! ### The Phase I assumption -/

/-- **[AbsTopIII] Thm 1.9 (e) / Cor 1.10 (h) at `v` (Phase I assumption, plan §3.1 #12)**: every
automorphism of the profinite `π₁(X̲_v)` is compatible with a field automorphism of
`\bar{ℚ} ⊆ \bar{ℚ}_p` (`FieldLiftEtAlg D v`). Mochizuki, *Topics in absolute anabelian geometry
III*, J. Math. Sci. Univ. Tokyo 22 (2015), Thm 1.9 (e) (mono-anabelian reconstruction of
`\bar{k}_{NF}`) with Cor 1.10 (h); a published, pre-IUT theorem. Named debt
(`scripts/debts.txt`); discharging it is Phase II work (MR9 local, with MR6/MR7;
partial reductions in `LocalOpenBridge.lean`, `LocalNFStage.lean`, `DeltaCharEt.lean`). -/
def AbsTopIIICor110h : Prop := FieldLiftEtAlg D v

/-- The profinite statement with continuity (continuity is automatic). -/
theorem fieldLiftEt_of_absTopIIICor110h (h : AbsTopIIICor110h D v) : FieldLiftEt D v :=
  (fieldLiftEt_iff_fieldLiftEtAlg D v).2 h

/-- `FieldLiftNF D v` (`\bar{ℚ}` with its topology from `Π_v`), along `TempAutExtends` at
`V^bad`. -/
theorem fieldLiftNF_of_absTopIIICor110h (hext : v ∈ D.VBad → TempAutExtends (Xv D v))
    (h : AbsTopIIICor110h D v) : FieldLiftNF D v := by
  by_cases hv : v ∈ D.VBad
  · exact fieldLiftNF_of_fieldLiftEt_bad D v hv (hext hv) (fieldLiftEt_of_absTopIIICor110h D v h)
  · exact (fieldLiftNF_iff_fieldLiftEt D v hv).2 (fieldLiftEt_of_absTopIIICor110h D v h)

/-- **[AbsTopIII] Cor 1.10 (h) at `v`** (`FieldLift D v`: continuous automorphisms of
`\bar{ℚ}_p`), along `TempAutExtends` at `V^bad`. -/
theorem fieldLift_of_absTopIIICor110h (hext : v ∈ D.VBad → TempAutExtends (Xv D v))
    (h : AbsTopIIICor110h D v) : FieldLift D v :=
  fieldLift_of_fieldLiftNF D v (fieldLiftNF_of_absTopIIICor110h D v hext h)

/-- **`PFixedLift` at every `v ∈ V^non`** (IUT I, Ex 3.3 (iii)) from the Phase I assumption, with
`TempAutExtends` at `V^bad`. -/
theorem pFixedLift_of_absTopIIICor110h (hext : v ∈ D.VBad → TempAutExtends (Xv D v))
    (h : AbsTopIIICor110h D v) : PFixedLift D v :=
  pFixedLift_of_fieldLiftEt D v hext (fieldLiftEt_of_absTopIIICor110h D v h)

/-- **`TauLift` at `v ∉ V^bad`** from the Phase I assumption. (At `V^bad` it is IUT I,
Ex 3.2 (vi)(f), not a consequence; see the module docstring.) -/
theorem tauLift_of_absTopIIICor110h (hv : v ∉ D.VBad) (h : AbsTopIIICor110h D v) :
    TauLift D v :=
  tauLift_of_fieldLiftEt D v hv (fieldLiftEt_of_absTopIIICor110h D v h)

/-! ### [AbsAnab] Lemma 1.3.8 for `Π_v` from the profinite statement -/

/-- `Π_v` and `Π_v → G_v` at `v ∈ V^bad`: the tempered `π₁^{tp}(X̲_v)` with `piTempToGX`. -/
lemma piData_of_mem (hv : v ∈ D.VBad) :
    letI := padicAlg D v
    haveI := isAlgebraic_padicAlg D v
    piData D v = ⟨⟨(Xv D v).temperedPi1⟩, piTempToGX (Xv D v) (pv D v),
      continuous_piTempToGX (Xv D v) (pv D v)⟩ := by
  unfold piData
  exact if_pos hv

/-- **`DeltaCharacteristic D v` from `DeltaCharacteristicEt D v`** at every `v`: at `v ∉ V^bad`
`Π_v = π₁(X̲_v)` and `ker(Π_v → G_v) = ker piConstX`; at `v ∈ V^bad` the map `Π_v → G_v` is
`π₁^{tp}(X̲_v) → π₁(X̲_v) → G_v`, and the automorphisms of `π₁^{tp}(X̲_v)` extend along
`tempToEtale` (`TempAutExtends`). -/
theorem deltaCharacteristic_of_deltaCharacteristicEt
    (hext : v ∈ D.VBad → TempAutExtends (Xv D v)) (h : DeltaCharacteristicEt D v) :
    DeltaCharacteristic D v := by
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  have hφ : ∀ (α : (Xv D v).genuinePi1 ≃ₜ* (Xv D v).genuinePi1) (q : (Xv D v).genuinePi1),
      piToGX (Xv D v) (pv D v) (α q) = 1 ↔ piToGX (Xv D v) (pv D v) q = 1 := fun α q =>
    (piToGX_eq_one_iff (pv D v) (Xv D v) (α q)).trans
      ((h α q).trans (piToGX_eq_one_iff (pv D v) (Xv D v) q).symm)
  by_cases hv : v ∈ D.VBad
  · have key := map_ker_comp_eq (piToGX (Xv D v) (pv D v)) (Xv D v).tempToEtale hφ (hext hv)
    exact map_ker_eq_of_piData_eq D v
      ⟨⟨(Xv D v).temperedPi1⟩, piTempToGX (Xv D v) (pv D v),
        continuous_piTempToGX (Xv D v) (pv D v)⟩
      (piData D v) (piData_of_mem D v hv).symm key
  · exact map_ker_eq_of_piData_eq D v
      ⟨⟨(Xv D v).genuinePi1⟩, piToGX (Xv D v) (pv D v), continuous_piToGX (Xv D v) (pv D v)⟩
      (piData D v) (piData_of_not_mem D v hv).symm (map_ker_eq_of_iff _ hφ)

/-! ### The inputs `ResInputs` of `vdashRes` -/

/-- **`ResInputs` at `v ∉ V^bad`** from the Phase I assumption and `DeltaCharacteristicEt`
(H3 is proved there, `piToGQuotient_of_not_mem_VBad`). -/
theorem resInputs_of_absTopIIICor110h_good (hv : v ∉ D.VBad) (h : AbsTopIIICor110h D v)
    (hΔ : DeltaCharacteristicEt D v) : ResInputs D v :=
  resInputs_of_good D v hv (deltaCharacteristic_of_deltaCharacteristicEt D v (absurd · hv) hΔ)
    (piToGQuotient_of_not_mem_VBad D v hv) (pFixedLift_of_absTopIIICor110h D v (absurd · hv) h)

/-- **`ResInputs` at `v ∈ V^bad`** from `DeltaCharacteristicEt`, `TempAutExtends`, the inputs
`PivCountable`, `PivGalSurj` of H3, and `TauLift` (IUT I, Ex 3.2 (vi)(f); still
an input here, see the module docstring). -/
theorem resInputs_of_bad (hv : v ∈ D.VBad) (hΔ : DeltaCharacteristicEt D v)
    (hext : TempAutExtends (Xv D v)) (hc : PivCountable D v) (hs : PivGalSurj D v)
    (ht : TauLift D v) : ResInputs D v :=
  ⟨deltaCharacteristic_of_deltaCharacteristicEt D v (fun _ => hext) hΔ,
    piToGQuotient_of_pivCountable D v hv hc hs, fun _ => hc, ht⟩

/-- **`ResInputs` at every `v ∈ V^non`** in Phase I form: the assumption `AbsTopIIICor110h`,
[AbsAnab] Lemma 1.3.8 for `π₁(X̲_v)` (`DeltaCharacteristicEt`), and at `v ∈ V^bad` the tempered
inputs and `TauLift`. -/
theorem resInputs_phase1 (h : AbsTopIIICor110h D v) (hΔ : DeltaCharacteristicEt D v)
    (hbad : v ∈ D.VBad → TempAutExtends (Xv D v) ∧ PivCountable D v ∧ PivGalSurj D v ∧
      TauLift D v) : ResInputs D v := by
  by_cases hv : v ∈ D.VBad
  · obtain ⟨hext, hc, hs, ht⟩ := hbad hv
    exact resInputs_of_bad D v hv hΔ hext hc hs ht
  · exact resInputs_of_absTopIIICor110h_good D v hv h hΔ

/-- `resInputs_phase1` with `DeltaCharacteristicEt` replaced by its arithmetic inputs
(`deltaCharacteristicEt_of_homRank`: local class field theory and [AbsAnab] Lemma 1.1.5). -/
theorem resInputs_phase1_of_homRank (h : AbsTopIIICor110h D v) (hG : GkHomRankAt D v)
    (hP : DeltaHomRankEt D v)
    (hbad : v ∈ D.VBad → TempAutExtends (Xv D v) ∧ PivCountable D v ∧ PivGalSurj D v ∧
      TauLift D v) : ResInputs D v :=
  resInputs_phase1 D v h (deltaCharacteristicEt_of_homRank D v hG hP) hbad

/-- **The input of `FStrip.vdashClass`, `FStrip.rlfClass` and `ThetaHT.isoToD_bijective`** at all
`v ∈ V^non`, in Phase I form. -/
theorem resInputs_phase1_all (h : ∀ v : Vnon D, AbsTopIIICor110h D v)
    (hΔ : ∀ v : Vnon D, DeltaCharacteristicEt D v)
    (hbad : ∀ v : Vnon D, v ∈ D.VBad → TempAutExtends (Xv D v) ∧ PivCountable D v ∧
      PivGalSurj D v ∧ TauLift D v) (v : Vnon D) : ResInputs D v :=
  resInputs_phase1 D v (h v) (hΔ v) (hbad v)

variable {D v}

/-- **The restriction `Aut(F_v) → Aut(F^⊢_v)` at `v ∉ V^bad`** (IUT I, Ex 3.3 (iii)(d), (e)), from
the Phase I assumption and `DeltaCharacteristicEt`. -/
def vdashResPhase1 (hv : v ∉ D.VBad) (h : AbsTopIIICor110h D v) (hΔ : DeltaCharacteristicEt D v)
    (a : FrobCat.IsoClass (cvFrob D v) (cvFrob D v)) :
    SplitFrobCat.IsoClass (fVdashModel D v) (fVdashModel D v) :=
  vdashRes (resInputs_of_absTopIIICor110h_good D v hv h hΔ) a

theorem vdashResPhase1_isRes (hv : v ∉ D.VBad) (h : AbsTopIIICor110h D v)
    (hΔ : DeltaCharacteristicEt D v) (a : FrobCat.IsoClass (cvFrob D v) (cvFrob D v)) :
    IsRes a (vdashResPhase1 hv h hΔ a) :=
  vdashRes_isRes _ a

/-- **Functoriality** of `vdashResPhase1`. -/
theorem vdashResPhase1_trans (hv : v ∉ D.VBad) (h : AbsTopIIICor110h D v)
    (hΔ : DeltaCharacteristicEt D v) (a a' : FrobCat.IsoClass (cvFrob D v) (cvFrob D v)) :
    vdashResPhase1 hv h hΔ (a.trans a') =
      (vdashResPhase1 hv h hΔ a).trans (vdashResPhase1 hv h hΔ a') :=
  vdashRes_trans _ a a'

end AtV

end PrimeStrip

end Multiradial

end Iut
