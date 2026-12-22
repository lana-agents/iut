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

* `oxMuGvEquiv v : O^{×μ}(G_v) ≃* O^{×μ}_{\bar{ℚ}_p}` (`unitsBarEquiv`, the colimit of the
  local reciprocity maps along the transfer, `UnitsColimitGalois.lean`); the lattice of an open
  subgroup `U ⊆ G_v` corresponds to the units fixed by `U` (`mem_latticeG_iff_fixed`);
* **`image_monoShell'`**: `ℚ ⊗ oxMuGvEquiv` maps the group-theoretic log-shell `𝓘(G_v)` onto the
  log-shell `(p*)⁻¹ ⊗ O^×_{L_v}` of `k∼ = ℚ ⊗ O^{×μ}_{\bar{ℚ}_p}`;
* **`kummerTaut'`, `kummerTaut'_injective`, `range_kummerTaut'`**: the log-shell `𝓘(D^⊢_v)` of
  the tautological `D^⊢`-strip (`LogShellV'`) is mapped injectively onto `ι(𝓘_{K_v}) ⊆ \bar{ℚ}_p`
  (through `log_k`, IUT III, Proposition 1.2 (viii); `LogLink.logLink_prop12_viii`);
* **`mem_IsmG_iff_IsmV`**: under `O^{×μ}(G_v) ≅ O^{×μ}_{\bar{ℚ}_p}` (`oxMuGvEquiv` followed by
  `LogLink.oxMuEquiv`), the group-theoretic `Ism(G_v)` (`IsmG`) is exactly the field-theoretic
  `Ism(G_v) = PrimeStrip.IsmV D v` (IUT II, Example 1.8 (iv)), i.e. the (Ind2)-group of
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

section Kummer

variable {D : InitialThetaData.{0}} (v : Vnon D)

attribute [local instance] finiteDimensional_Lv_rigid

/-- **`O^{×μ}(G_v) ≅ O^{×μ}_{\bar{ℚ}_p}`** (local class field theory, `unitsBarEquiv`). -/
def oxMuGvEquiv : OxMuG (Gv D v) ≃* unitsMu (pv D v) (PadicAlgCl (pv D v)) :=
  LogLink.torsionQuotCongr (unitsBarEquiv (pv D v) (Lv D v) (PadicAlgCl (pv D v)))

theorem oxMuGvEquiv_mk (z : unitsBar (Gv D v)) :
    oxMuGvEquiv v (QuotientGroup.mk z) =
      QuotientGroup.mk (unitsBarEquiv (pv D v) (Lv D v) (PadicAlgCl (pv D v)) z) :=
  QuotientGroup.congr_mk _ _ _ (LogLink.map_torsion_eq _) z

/-- **The lattice of `U` is the image of the units fixed by `U`.** -/
theorem mem_latticeG_iff_fixed (i : OpenIdx (Gv D v)) (a : OxMuG (Gv D v)) :
    a ∈ latticeG (Gv D v) i ↔
      ∃ u : unitsΩ (pv D v) (PadicAlgCl (pv D v)),
        (∀ σ ∈ sg i, σ ((u : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v)) = u) ∧
          QuotientGroup.mk u = oxMuGvEquiv v a := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, hyz⟩ := Subgroup.mem_map.1 hz
    have hz' : z = ⟨toBar _ i ((⟨y, hy⟩ : abUnits (sg i)) : AbFam _ i),
        (mem_unitsBar_iff (p := pv D v) _).2 ⟨i, y, hy, rfl⟩⟩ :=
      Subtype.ext hyz.symm
    refine ⟨unitsMap (pv D v) i ⟨y, hy⟩, fun σ hσ => ?_, ?_⟩
    · have hm := unitsMap_mem_fld i ⟨y, hy⟩
      rw [fld, IntermediateField.mem_fixedField_iff] at hm
      exact hm σ hσ
    · rw [oxMuGvEquiv_mk, hz', unitsBarEquiv_toBar]
  · rintro ⟨u, hu, hua⟩
    have hfld : ((u : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v)) ∈ fld i := by
      rw [fld, IntermediateField.mem_fixedField_iff]
      exact hu
    obtain ⟨x, hx⟩ := exists_unitsMap_eq i u hfld
    refine ⟨⟨toBar _ i x, (mem_unitsBar_iff (p := pv D v) _).2 ⟨i, x, x.2, rfl⟩⟩,
      Subgroup.mem_map_of_mem _ x.2, ?_⟩
    apply (oxMuGvEquiv v).injective
    rw [oxMuGvEquiv_mk, unitsBarEquiv_toBar, hx, hua]

theorem fixed_iff_mem_Lv (y : PadicAlgCl (pv D v)) :
    (∀ σ ∈ sg (topIdx (Gv D v)), σ y = y) ↔ y ∈ Lv D v := by
  constructor
  · intro h
    obtain ⟨l, hl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := Lv D v) y).2
      fun σ => h σ (mem_sg_topIdx σ)
    rw [← hl]
    exact l.2
  · intro hy σ _
    exact σ.commutes ⟨y, hy⟩

/-- `ℚ ⊗ oxMuGvEquiv`. -/
def tildeGvEquiv : KTildeG (Gv D v) ≃ₗ[ℤ] kTilde (pv D v) (PadicAlgCl (pv D v)) :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (oxMuGvEquiv v).toAdditive.toIntLinearEquiv

theorem tildeGvEquiv_tmul (c : ℚ) (a : OxMuG (Gv D v)) :
    tildeGvEquiv v (c ⊗ₜ Additive.ofMul a) = c ⊗ₜ Additive.ofMul (oxMuGvEquiv v a) := rfl

theorem recPStar_Gv : recPStar (Gv D v) = pStar (pv D v) :=
  recPStar_gal (pv D v)

/-- **The group-theoretic log-shell `𝓘(G_v) ⊆ k∼(G_v)` is the log-shell
`(p*)⁻¹ ⊗ O^×_{L_v} ⊆ k∼`.** -/
theorem image_monoShell' :
    tildeGvEquiv v '' monoShell' (Gv D v) = logShellTilde (pv D v) (Lv D v) := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    obtain ⟨u, hu, hua⟩ := (mem_latticeG_iff_fixed v _ a).1 ha
    refine ⟨_, ⟨u, (fixed_iff_mem_Lv v _).1 hu, rfl⟩, ?_⟩
    rw [tildeGvEquiv_tmul, recPStar_Gv, hua]
  · rintro ⟨b, ⟨u, hu, rfl⟩, rfl⟩
    have ha : (oxMuGvEquiv v).symm (QuotientGroup.mk u) ∈ latticeG (Gv D v) (topIdx (Gv D v)) :=
      (mem_latticeG_iff_fixed v _ _).2 ⟨u, (fixed_iff_mem_Lv v _).2 hu, by simp⟩
    refine ⟨_, ⟨_, ha, rfl⟩, ?_⟩
    rw [tildeGvEquiv_tmul, recPStar_Gv, MulEquiv.apply_symm_apply]

/-- **The Kummer identification of the log-shell `𝓘(D^⊢_v) ⊆ k∼(D^⊢_v)` of the tautological
strip with the holomorphic log-shell** (IUT III, Proposition 1.2 (viii)). -/
def kummerTaut' (s : LogShellV' ((DVdashStrip.ofThetaData D).non.comp v)) :
    PadicAlgCl (pv D v) :=
  LogLink.logRingEquiv (pv D v) (tildeGvEquiv v ((tautEquiv' v).symm s : KTildeG (Gv D v)))

theorem kummerTaut'_injective : Function.Injective (kummerTaut' v) := by
  intro s t h
  apply (tautEquiv' v).symm.injective
  apply Subtype.ext
  exact (tildeGvEquiv v).injective ((LogLink.logRingEquiv (pv D v)).injective h)

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv isAlgebraic_padicAlg

/-- **The Kummer identification maps `𝓘(D^⊢_v)` onto `ι(𝓘_{K_v})`** (IUT III, Proposition 1.2
(viii); `LogLink.logLink_prop12_viii`). -/
theorem range_kummerTaut' :
    Set.range (kummerTaut' v) = LogLink.iotaV v '' logShell (Kv D v) (pv D v) := by
  have h := (LogLink.logLink_prop12_viii v (FStrip.ofThetaData D)).2
  have e : LogLink.logLinkShell (FStrip.ofThetaData D) v =
      tildeGvEquiv v '' monoShell' (Gv D v) := (image_monoShell' v).symm
  rw [← h, e]
  ext y
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, ⟨_, ((tautEquiv' v).symm s).2, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨tautEquiv' v ⟨x, hx⟩, by simp only [kummerTaut', Equiv.symm_apply_apply]⟩

/-! ### `Ism(G_v)` -/

/-- `O^{×μ}(G_v) ≅ O^{×μ}_{\bar{ℚ}_p}` in the form of `PrimeStrip/Mu.lean`. -/
def oxMuGvBar : OxMuG (Gv D v) ≃* OxMuBar (pv D v) :=
  (oxMuGvEquiv v).trans (LogLink.oxMuEquiv (pv D v)).symm

/-- **`oxMuGvBar` is `G_v`-equivariant** (`unitsBarEquiv_barConj`). -/
theorem oxMuGvBar_conj (σ : Gv D v) (a : OxMuG (Gv D v)) :
    oxMuGvBar v (oxMuMap (conjCont σ) a) = σ • oxMuGvBar v a := by
  apply (LogLink.oxMuEquiv (pv D v)).injective
  rw [LogLink.oxMuEquiv_smul (pv D v) (Lv D v)]
  simp only [oxMuGvBar, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  induction a using QuotientGroup.induction_on with
  | H z =>
    rw [oxMuMap_mk, oxMuGvEquiv_mk, oxMuGvEquiv_mk]
    have hz : unitsBarMap (conjCont σ) z =
        ⟨barConj _ σ z, (map_barConj_unitsBar σ).le ⟨z, z.2, rfl⟩⟩ := Subtype.ext rfl
    rw [hz, unitsBarEquiv_barConj]
    rfl

theorem mem_latticeH_iff (H : Subgroup (Gv D v)) (x : OxMuBar (pv D v)) :
    x ∈ latticeH (pv D v) (Lv D v) H ↔
      ∃ u : unitsΩ (pv D v) (PadicAlgCl (pv D v)),
        (∀ σ ∈ H, σ ((u : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v)) = u) ∧
          QuotientGroup.mk u = LogLink.oxMuEquiv (pv D v) x := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨MulEquiv.subgroupCongr (LogLink.unitsOneBar_eq (pv D v)) w, fun σ hσ => ?_, ?_⟩
    · have := congrArg (fun y : unitsOneBar (pv D v) =>
        ((y : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v))) (hw σ hσ)
      exact this
    · exact (LogLink.oxMuEquiv_mk (pv D v) w).symm
  · rintro ⟨u, hu, hux⟩
    refine ⟨(MulEquiv.subgroupCongr (LogLink.unitsOneBar_eq (pv D v))).symm u,
      fun σ hσ => Subtype.ext (Units.ext (hu σ hσ)), ?_⟩
    apply (LogLink.oxMuEquiv (pv D v)).injective
    change LogLink.oxMuEquiv (pv D v) (QuotientGroup.mk _) = _
    rw [LogLink.oxMuEquiv_mk, MulEquiv.apply_symm_apply, hux]

theorem mem_latticeG_iff_latticeH (i : OpenIdx (Gv D v)) (a : OxMuG (Gv D v)) :
    a ∈ latticeG (Gv D v) i ↔ oxMuGvBar v a ∈ latticeH (pv D v) (Lv D v) (sg i) := by
  rw [mem_latticeG_iff_fixed, mem_latticeH_iff]
  simp only [oxMuGvBar, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]

theorem mem_IsmV_iff (ι : OxMuBar (pv D v) ≃* OxMuBar (pv D v)) :
    ι ∈ IsmV D v ↔ (∀ (σ : Gv D v) x, ι (σ • x) = σ • ι x) ∧
      ∀ H : Subgroup (Gv D v), IsOpen (H : Set (Gv D v)) →
        ∀ x, x ∈ latticeH (pv D v) (Lv D v) H ↔ ι x ∈ latticeH (pv D v) (Lv D v) H :=
  Iff.rfl

/-- **The group-theoretic `Ism(G_v)` is the field-theoretic `Ism(G_v)`** (IUT II, Example 1.8
(iv)): `β ∈ IsmG G_v` iff its transport `oxMuGvBar ∘ β ∘ oxMuGvBar⁻¹` to `O^{×μ}_{\bar{ℚ}_p}`
lies in `PrimeStrip.IsmV D v`. -/
theorem mem_IsmG_iff_IsmV (β : OxMuG (Gv D v) ≃* OxMuG (Gv D v)) :
    β ∈ IsmG (Gv D v) ↔ (oxMuGvBar v).symm.trans (β.trans (oxMuGvBar v)) ∈ IsmV D v := by
  have e1 : ∀ a, ((oxMuGvBar v).symm.trans (β.trans (oxMuGvBar v))) (oxMuGvBar v a) =
      oxMuGvBar v (β a) := fun a => by
    change oxMuGvBar v (β ((oxMuGvBar v).symm (oxMuGvBar v a))) = _
    rw [MulEquiv.symm_apply_apply]
  rw [mem_IsmV_iff]
  constructor
  · intro h
    refine ⟨fun σ x => ?_, fun H hH x => ?_⟩
    · obtain ⟨a, rfl⟩ := (oxMuGvBar v).surjective x
      rw [← oxMuGvBar_conj, e1, e1, (mem_IsmG.1 h).1, oxMuGvBar_conj]
    · let i : OpenIdx (Gv D v) := OrderDual.toDual ⟨H, hH⟩
      obtain ⟨a, rfl⟩ := (oxMuGvBar v).surjective x
      rw [e1]
      have h1 := mem_latticeG_iff_latticeH v i a
      have h2 := mem_latticeG_iff_latticeH v i (β a)
      exact h1.symm.trans (((mem_IsmG.1 h).2 i a).trans h2)
  · intro h
    refine ⟨fun σ a => ?_, fun i a => ?_⟩
    · apply (oxMuGvBar v).injective
      have := h.1 σ (oxMuGvBar v a)
      rw [← oxMuGvBar_conj, e1, e1] at this
      rw [this, oxMuGvBar_conj]
    · have := h.2 (sg i) (isOpen_sg i) (oxMuGvBar v a)
      rw [e1] at this
      rw [mem_latticeG_iff_latticeH, mem_latticeG_iff_latticeH]
      exact this

end Kummer

end Iut.Multiradial.LogShell
