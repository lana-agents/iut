/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.Ism

/-!
# Kummer identification of `O^{×μ}(G_v)`, `𝓘(G_v)` and `Ism(G_v)` (MR30 Phase I, WP-A1)

IUT III, Proposition 1.2 (vi), (viii) at the tautological `D^⊢`-strip. The objects of
`LogShell/Ism.lean` are constructed from the topological group `G_v` alone. For
`G_v = Gal(\bar{ℚ}_p / L_v)` itself, local class field theory identifies them with the
field-theoretic objects of `PrimeStrip/Mu.lean`, `PrimeStrip/Kummer.lean` and
`LogLink/Local.lean`:

* `oxMuGalEquiv p k Ω : O^{×μ}(G_k) ≃* O^{×μ}_Ω` for `G_k = Gal(Ω/k)` (e.g. `G_v`), from
  `unitsBarEquiv` (the colimit of the local reciprocity maps along the transfer,
  `UnitsColimitGalois.lean`); the lattice of an open subgroup `U ⊆ G_k` corresponds to the units
  fixed by `U` (`mem_latticeG_iff_fixed`);
* **`image_monoShell'`**: `ℚ ⊗ oxMuGalEquiv` maps the group-theoretic log-shell `𝓘(G_k)` onto
  the log-shell `(p*)⁻¹ ⊗ O^×_k` of `k∼ = ℚ ⊗ O^{×μ}_Ω`;
* **`kummerTaut'`, `kummerTaut'_injective`, `range_kummerTaut'`**: the log-shell `𝓘(D^⊢_v)` of
  the tautological `D^⊢`-strip (`LogShellV'`) is mapped injectively onto `ι(𝓘_{K_v}) ⊆ \bar{ℚ}_p`
  (through `log_k`, IUT III, Proposition 1.2 (viii); `LogLink.logLink_prop12_viii`);
* **`mem_IsmG_iff_Ism`**: under `O^{×μ}(G_v) ≅ O^{×μ}_{\bar{ℚ}_p}` (`oxMuGalBar`, i.e. followed by
  `LogLink.oxMuEquiv`), the group-theoretic `Ism(G_v)` (`IsmG`) is exactly the field-theoretic
  `Ism(G_v) = PrimeStrip.IsmV D v = PrimeStrip.Ism p L_v` (IUT II, Example 1.8 (iv)), i.e. the (Ind2)-group of
  `Main.lean` (`Ind2`) is the `Ism`-indeterminacy of `LogShell/Ism.lean` (`IsmOn`) at the
  tautological strip.
-/

noncomputable section

/-! ### Units of `fld U` are the images of `O^×(U)` -/

namespace Iut.Reconstruction

open PadicField IntermediateField MonoidHom

variable {p : ℕ} [hp : Fact p.Prime]
variable {k : Type*} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
variable {Ω : Type*} [Field Ω] [Algebra k Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] k Ω]
  [IsAlgClosed Ω] [IsGalois k Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]

theorem unitsMap_mem_fld (i : OpenIdx (Ω ≃ₐ[k] Ω)) (x : abUnits (sg i)) :
    ((unitsMap p i x : Ωˣ) : Ω) ∈ fld i := by
  obtain ⟨y, hy⟩ : ∃ y : fld i, ((unitsMap p i x : Ωˣ) : Ω) = y := ⟨_, rfl⟩
  rw [hy]
  exact y.2

/-- **Every unit of `E_U` comes from `O^×(U)`** (local class field theory for `E_U`). -/
theorem exists_unitsMap_eq (i : OpenIdx (Ω ≃ₐ[k] Ω)) (u : unitsΩ p Ω)
    (hu : ((u : Ωˣ) : Ω) ∈ fld i) : ∃ x : abUnits (sg i), unitsMap p i x = u := by
  set a : unitGroup p (fld i) := ⟨Units.mk0 ⟨_, hu⟩ fun h0 => (u : Ωˣ).ne_zero
      (congrArg Subtype.val h0), by
    rw [mem_unitGroup]
    change nrm p (fld i) ⟨_, hu⟩ = 1
    rw [← nrm_map (IsScalarTower.toAlgHom ℚ_[p] (fld i) Ω)]
    exact u.2⟩
  refine ⟨(abUnitsEquiv (galEquiv i)).symm (unitsAbEquiv p (fld i) Ω a), ?_⟩
  apply Subtype.ext
  apply Units.ext
  change (((((unitsAbEquiv p (fld i) Ω).symm (abUnitsEquiv (galEquiv i)
    ((abUnitsEquiv (galEquiv i)).symm (unitsAbEquiv p (fld i) Ω a))) :
    unitGroup p (fld i)) : (fld i)ˣ) : fld i) : Ω) = ((u : Ωˣ) : Ω)
  rw [MulEquiv.apply_symm_apply, MulEquiv.symm_apply_apply]
  rfl

end Iut.Reconstruction

namespace Iut.Multiradial.LogShell

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip
open scoped TensorProduct

/-! ### `O^{×μ}(G_k)` and `𝓘(G_k)` for `G_k = Gal(Ω/k)` -/

section Galois

variable {p : ℕ} [hp : Fact p.Prime]
variable {k : Type} [Field k] [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k]
variable {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra ℚ_[p] Ω] [IsScalarTower ℚ_[p] k Ω]
  [IsAlgClosed Ω] [IsGalois k Ω] [Algebra.IsAlgebraic ℚ_[p] Ω]

variable (p k Ω) in
/-- **`O^{×μ}(G_k) ≅ O^{×μ}_Ω`** (local class field theory, `unitsBarEquiv`). -/
def oxMuGalEquiv : OxMuG (Ω ≃ₐ[k] Ω) ≃* unitsMu p Ω :=
  LogLink.torsionQuotCongr (unitsBarEquiv p k Ω)

theorem oxMuGalEquiv_mk (z : unitsBar (Ω ≃ₐ[k] Ω)) :
    oxMuGalEquiv p k Ω (QuotientGroup.mk z) = QuotientGroup.mk (unitsBarEquiv p k Ω z) :=
  QuotientGroup.congr_mk _ _ _ (LogLink.map_torsion_eq _) z

/-- **The lattice of `U` is the image of the units fixed by `U`.** -/
theorem mem_latticeG_iff_fixed (i : OpenIdx (Ω ≃ₐ[k] Ω)) (a : OxMuG (Ω ≃ₐ[k] Ω)) :
    a ∈ latticeG (Ω ≃ₐ[k] Ω) i ↔
      ∃ u : unitsΩ p Ω, (∀ σ ∈ sg i, σ ((u : Ωˣ) : Ω) = u) ∧
        QuotientGroup.mk u = oxMuGalEquiv p k Ω a := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyz⟩ := Subgroup.mem_map.1 hz
    have hz' : z = ⟨toBar _ i ((⟨y, hy⟩ : abUnits (sg i)) : AbFam _ i),
        (mem_unitsBar_iff (p := p) _).2 ⟨i, y, hy, rfl⟩⟩ :=
      Subtype.ext hyz.symm
    refine ⟨unitsMap p i ⟨y, hy⟩, fun σ hσ => ?_, ?_⟩
    · have hm := unitsMap_mem_fld (p := p) i ⟨y, hy⟩
      rw [fld, IntermediateField.mem_fixedField_iff] at hm
      exact hm σ hσ
    · rw [oxMuGalEquiv_mk, hz', unitsBarEquiv_toBar]
  · rintro ⟨u, hu, hua⟩
    have hfld : ((u : Ωˣ) : Ω) ∈ fld i := by
      rw [fld, IntermediateField.mem_fixedField_iff]
      exact hu
    obtain ⟨x, hx⟩ := exists_unitsMap_eq i u hfld
    refine ⟨⟨toBar _ i x, (mem_unitsBar_iff (p := p) _).2 ⟨i, x, x.2, rfl⟩⟩,
      Subgroup.mem_map_of_mem _ x.2, ?_⟩
    apply (oxMuGalEquiv p k Ω).injective
    rw [oxMuGalEquiv_mk, unitsBarEquiv_toBar, hx, hua]

omit [FiniteDimensional ℚ_[p] k] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ_[p] Ω] in
theorem fixed_top_iff (y : Ω) :
    (∀ σ ∈ sg (topIdx (Ω ≃ₐ[k] Ω)), σ y = y) ↔
      y ∈ (IsScalarTower.toAlgHom ℚ_[p] k Ω).fieldRange := by
  rw [AlgHom.mem_fieldRange]
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) y).2
      fun σ => h σ (mem_sg_topIdx σ)
    exact ⟨l, hl⟩
  · rintro ⟨l, rfl⟩ σ _
    exact σ.commutes l

variable (p k Ω) in
/-- `ℚ ⊗ oxMuGalEquiv`. -/
def tildeGalEquiv : KTildeG (Ω ≃ₐ[k] Ω) ≃ₗ[ℤ] kTilde p Ω :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (oxMuGalEquiv p k Ω).toAdditive.toIntLinearEquiv

theorem tildeGalEquiv_tmul (c : ℚ) (a : OxMuG (Ω ≃ₐ[k] Ω)) :
    tildeGalEquiv p k Ω (c ⊗ₜ Additive.ofMul a) =
      c ⊗ₜ Additive.ofMul (oxMuGalEquiv p k Ω a) := rfl

/-- **The group-theoretic log-shell `𝓘(G_k) ⊆ k∼(G_k)` is the log-shell
`(p*)⁻¹ ⊗ O^×_k ⊆ k∼ = ℚ ⊗ O^{×μ}_Ω`** ([AbsTopIII], Definition 5.4 (iii), Proposition 5.8). -/
theorem image_monoShell' :
    tildeGalEquiv p k Ω '' monoShell' (Ω ≃ₐ[k] Ω) =
      logShellTilde p (IsScalarTower.toAlgHom ℚ_[p] k Ω).fieldRange := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨u, hu, hua⟩ := (mem_latticeG_iff_fixed (p := p) _ a).1 ha
    refine ⟨_, ⟨u, (fixed_top_iff _).1 hu, rfl⟩, ?_⟩
    rw [tildeGalEquiv_tmul, recPStar_gal p, hua]
  · rintro ⟨b, ⟨u, hu, rfl⟩, rfl⟩
    have ha : (oxMuGalEquiv p k Ω).symm (QuotientGroup.mk u) ∈
        latticeG (Ω ≃ₐ[k] Ω) (topIdx _) :=
      (mem_latticeG_iff_fixed (p := p) _ _).2 ⟨u, (fixed_top_iff _).2 hu, by simp⟩
    refine ⟨_, ⟨_, ha, rfl⟩, ?_⟩
    rw [tildeGalEquiv_tmul, recPStar_gal p, MulEquiv.apply_symm_apply]

end Galois

/-! ### `Ism(G_K)` for `K ⊆ \bar{ℚ}_p` -/

section Ism

variable {p : ℕ} [hp : Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] K]

/-- `O^{×μ}(G_K) ≅ O^{×μ}_{\bar{ℚ}_p}` in the form of `PrimeStrip/Mu.lean`. -/
def oxMuGalBar : OxMuG (PAdicGalois.GK p K) ≃* OxMuBar p :=
  (oxMuGalEquiv p K (PadicAlgCl p)).trans (LogLink.oxMuEquiv p).symm

/-- **`oxMuGalBar` is `G_K`-equivariant** (`unitsBarEquiv_barConj`). -/
theorem oxMuGalBar_conj (σ : PAdicGalois.GK p K) (a : OxMuG (PAdicGalois.GK p K)) :
    oxMuGalBar K (oxMuMap (conjCont σ) a) = σ • oxMuGalBar K a := by
  apply (LogLink.oxMuEquiv p).injective
  rw [LogLink.oxMuEquiv_smul p K]
  simp only [oxMuGalBar, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  induction a using QuotientGroup.induction_on with
  | H z =>
    rw [oxMuMap_mk, oxMuGalEquiv_mk, oxMuGalEquiv_mk]
    have hz : unitsBarMap (conjCont σ) z =
        ⟨barConj _ σ z, (map_barConj_unitsBar σ).le ⟨z, z.2, rfl⟩⟩ := Subtype.ext rfl
    rw [hz, unitsBarEquiv_barConj]
    rfl

theorem mem_latticeH_iff (H : Subgroup (PAdicGalois.GK p K)) (x : OxMuBar p) :
    x ∈ latticeH p K H ↔
      ∃ u : unitsΩ p (PadicAlgCl p), (∀ σ ∈ H, σ ((u : (PadicAlgCl p)ˣ) : PadicAlgCl p) = u) ∧
        QuotientGroup.mk u = LogLink.oxMuEquiv p x := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨MulEquiv.subgroupCongr (LogLink.unitsOneBar_eq p) w, fun σ hσ => ?_, ?_⟩
    · exact congrArg (fun y : unitsOneBar p => ((y : (PadicAlgCl p)ˣ) : PadicAlgCl p)) (hw σ hσ)
    · exact (LogLink.oxMuEquiv_mk p w).symm
  · rintro ⟨u, hu, hux⟩
    refine ⟨(MulEquiv.subgroupCongr (LogLink.unitsOneBar_eq p)).symm u,
      fun σ hσ => Subtype.ext (Units.ext (hu σ hσ)), ?_⟩
    apply (LogLink.oxMuEquiv p).injective
    change LogLink.oxMuEquiv p (QuotientGroup.mk _) = _
    rw [LogLink.oxMuEquiv_mk, MulEquiv.apply_symm_apply, hux]

theorem mem_latticeG_iff_latticeH (i : OpenIdx (PAdicGalois.GK p K))
    (a : OxMuG (PAdicGalois.GK p K)) :
    a ∈ latticeG (PAdicGalois.GK p K) i ↔ oxMuGalBar K a ∈ latticeH p K (sg i) := by
  rw [mem_latticeG_iff_fixed (p := p), mem_latticeH_iff]
  simp only [oxMuGalBar, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

theorem mem_Ism_iff (ι : OxMuBar p ≃* OxMuBar p) :
    ι ∈ PrimeStrip.Ism p K ↔ (∀ (σ : PAdicGalois.GK p K) x, ι (σ • x) = σ • ι x) ∧
      ∀ H : Subgroup (PAdicGalois.GK p K), IsOpen (H : Set (PAdicGalois.GK p K)) →
        ∀ x, x ∈ latticeH p K H ↔ ι x ∈ latticeH p K H :=
  Iff.rfl

/-- **The group-theoretic `Ism(G_K)` is the field-theoretic `Ism(G_K)`** (IUT II, Example 1.8
(iv)): `β ∈ IsmG G_K` iff its transport `oxMuGalBar ∘ β ∘ oxMuGalBar⁻¹` to `O^{×μ}_{\bar{ℚ}_p}`
lies in `PrimeStrip.Ism p K` (for `K = L_v`, this is `PrimeStrip.IsmV D v`). -/
theorem mem_IsmG_iff_Ism (β : OxMuG (PAdicGalois.GK p K) ≃* OxMuG (PAdicGalois.GK p K)) :
    β ∈ IsmG (PAdicGalois.GK p K) ↔
      (oxMuGalBar K).symm.trans (β.trans (oxMuGalBar K)) ∈ PrimeStrip.Ism p K := by
  have e1 : ∀ a, ((oxMuGalBar K).symm.trans (β.trans (oxMuGalBar K))) (oxMuGalBar K a) =
      oxMuGalBar K (β a) := fun a => by
    change oxMuGalBar K (β ((oxMuGalBar K).symm (oxMuGalBar K a))) = _
    rw [MulEquiv.symm_apply_apply]
  rw [mem_Ism_iff]
  constructor
  · intro h
    refine ⟨fun σ x => ?_, fun H hH x => ?_⟩
    · obtain ⟨a, rfl⟩ := (oxMuGalBar K).surjective x
      rw [← oxMuGalBar_conj, e1, e1, (mem_IsmG.1 h).1, oxMuGalBar_conj]
    · let i : OpenIdx (PAdicGalois.GK p K) := OrderDual.toDual ⟨H, hH⟩
      obtain ⟨a, rfl⟩ := (oxMuGalBar K).surjective x
      rw [e1]
      have h1 := mem_latticeG_iff_latticeH K i a
      have h2 := mem_latticeG_iff_latticeH K i (β a)
      exact h1.symm.trans (((mem_IsmG.1 h).2 i a).trans h2)
  · intro h
    refine ⟨fun σ a => ?_, fun i a => ?_⟩
    · apply (oxMuGalBar K).injective
      have := h.1 σ (oxMuGalBar K a)
      rw [← oxMuGalBar_conj, e1, e1] at this
      rw [this, oxMuGalBar_conj]
    · have := h.2 (sg i) (isOpen_sg i) (oxMuGalBar K a)
      rw [e1] at this
      rw [mem_latticeG_iff_latticeH, mem_latticeG_iff_latticeH]
      exact this

end Ism

/-! ### The tautological `D^⊢`-strip -/

section Taut

variable {D : InitialThetaData.{0}} (v : Vnon D)

attribute [local instance] finiteDimensional_Lv_rigid

/-- **The Kummer identification of the log-shell `𝓘(D^⊢_v) ⊆ k∼(D^⊢_v)` of the tautological
strip with the holomorphic log-shell** (IUT III, Proposition 1.2 (viii)). -/
def kummerTaut' (s : LogShellV' ((DVdashStrip.ofThetaData D).non.comp v)) :
    PadicAlgCl (pv D v) :=
  LogLink.logRingEquiv (pv D v)
    (tildeGalEquiv (pv D v) (Lv D v) (PadicAlgCl (pv D v))
      ((tautEquiv' v).symm s : KTildeG (Gv D v)))

theorem kummerTaut'_injective : Function.Injective (kummerTaut' v) := by
  intro s t h
  apply (tautEquiv' v).symm.injective
  apply Subtype.ext
  exact (tildeGalEquiv (pv D v) (Lv D v) (PadicAlgCl (pv D v))).injective
    ((LogLink.logRingEquiv (pv D v)).injective h)

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv isAlgebraic_padicAlg

/-- **The Kummer identification maps `𝓘(D^⊢_v)` onto `ι(𝓘_{K_v})`** (IUT III, Proposition 1.2
(viii); `LogLink.logLink_prop12_viii`, `image_monoShell'`). -/
theorem range_kummerTaut' :
    Set.range (kummerTaut' v) = LogLink.iotaV v '' logShell (Kv D v) (pv D v) := by
  have h := (LogLink.logLink_prop12_viii v (FStrip.ofThetaData D)).2
  have e : LogLink.logLinkShell (FStrip.ofThetaData D) v =
      tildeGalEquiv (pv D v) (Lv D v) (PadicAlgCl (pv D v)) '' monoShell' (Gv D v) := by
    rw [image_monoShell']
    change logShellTilde (pv D v) (Lv D v) = _
    rw [IntermediateField.fieldRange_val]
  rw [← h, e]
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨_, ((tautEquiv' v).symm s).2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨tautEquiv' v ⟨x, hx⟩, by simp only [kummerTaut', Equiv.symm_apply_apply]⟩

end Taut

end Iut.Multiradial.LogShell
