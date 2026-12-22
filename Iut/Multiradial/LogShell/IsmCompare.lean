/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.Kummer

/-!
# The two field-theoretic `Ism(G_K)` agree (MR30 Phase I, WP-A1)

IUT II, Example 1.8 (iv). The library has two field-theoretic versions of `Ism(G_K)` for
`K ⊆ \bar{ℚ}_p`:

* `PrimeStrip.Ism p K` (`PrimeStrip/Kummer.lean`; `IsmV D v` for `K = L_v`, the local factor of
  the (Ind2)-group `Ind2` of `Main.lean`): automorphisms of `O^{×μ}_{\bar{ℚ}_p}` (`OxMuBar p`)
  commuting with `G_K` and preserving the lattices `Im((O^×)^H)` of the **open subgroups**
  `H ⊆ G_K`;
* `Iut.Reconstruction.Ism p \bar{ℚ}_p K` (`Reconstruction/Local/LogShellGalois.lean`, used in
  `LogLink.prop12_vi_ism` and `LogShell/Kummer.lean`): automorphisms of `unitsMu p \bar{ℚ}_p`
  commuting with `G_K` and preserving the lattices of `O^×_E` of the **finite extensions** `E/K`.

**`mem_Ism_iff_IsmR`**: under `LogLink.oxMuEquiv : OxMuBar p ≃* unitsMu p \bar{ℚ}_p` they are the
same group (Galois correspondence: `H ↦ \bar{ℚ}_p^H`, `E ↦ G_E`, `InfiniteGalois`).

Together with `mem_IsmG_iff_Ism` (`LogShell/Kummer.lean`), the group-theoretic `Ism(G_v)` of
`LogShell/Ism.lean` (whose transport to the strips is `IsmOn`) is identified with
`PrimeStrip.IsmV D v`: `IsmG G_v → Reconstruction.Ism → PrimeStrip.Ism`, each step by conjugation
with an explicit isomorphism (`oxMuGalEquiv`, then `LogLink.oxMuEquiv`). The composite statement
is not written out as a single theorem (an attempt timed out in elaboration at `G_v`).
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.PrimeStrip

section Compare

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- **The lattice of an open subgroup `H` is the lattice of `O^×_E`, `E = \bar{ℚ}_p^H`.** -/
theorem mem_latticeH_iff_lattice (H : Subgroup (PAdicGalois.GK p K)) (x : OxMuBar p) :
    x ∈ latticeH p K H ↔ LogLink.oxMuEquiv p x ∈
      lattice p ((IntermediateField.fixedField H).restrictScalars ℚ_[p]) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨MulEquiv.subgroupCongr (LogLink.unitsOneBar_eq p) w, ?_,
      (LogLink.oxMuEquiv_mk p w).symm⟩
    rw [IntermediateField.mem_restrictScalars ℚ_[p], IntermediateField.mem_fixedField_iff]
    intro σ hσ
    exact congrArg (fun y : unitsOneBar p => ((y : (PadicAlgCl p)ˣ) : PadicAlgCl p)) (hw σ hσ)
  · rintro ⟨u, hu, hux⟩
    rw [IntermediateField.mem_restrictScalars ℚ_[p], IntermediateField.mem_fixedField_iff] at hu
    refine ⟨(MulEquiv.subgroupCongr (LogLink.unitsOneBar_eq p)).symm u,
      fun σ hσ => Subtype.ext (Units.ext (hu σ hσ)), ?_⟩
    apply (LogLink.oxMuEquiv p).injective
    change LogLink.oxMuEquiv p (QuotientGroup.mk _) = _
    rw [LogLink.oxMuEquiv_mk, MulEquiv.apply_symm_apply, hux]

theorem mem_PIsm (ι : OxMuBar p ≃* OxMuBar p) :
    ι ∈ PrimeStrip.Ism p K ↔ (∀ (σ : PAdicGalois.GK p K) x, ι (σ • x) = σ • ι x) ∧
      ∀ H : Subgroup (PAdicGalois.GK p K), IsOpen (H : Set (PAdicGalois.GK p K)) →
        ∀ x, x ∈ latticeH p K H ↔ ι x ∈ latticeH p K H :=
  Iff.rfl

theorem mem_RIsm (β : unitsMu p (PadicAlgCl p) ≃* unitsMu p (PadicAlgCl p)) :
    β ∈ Iut.Reconstruction.Ism p (PadicAlgCl p) K ↔
      (∀ (σ : PAdicGalois.GK p K) a, β (galMu σ a) = galMu σ (β a)) ∧
        ∀ E : IntermediateField K (PadicAlgCl p), FiniteDimensional K E →
          ∀ a, a ∈ lattice p (E.restrictScalars ℚ_[p]) ↔
            β a ∈ lattice p (E.restrictScalars ℚ_[p]) :=
  Iff.rfl

/-- **`PrimeStrip.Ism p K` is `Iut.Reconstruction.Ism p \bar{ℚ}_p K`** (transported along
`LogLink.oxMuEquiv`). -/
theorem mem_Ism_iff_IsmR (ι : OxMuBar p ≃* OxMuBar p) :
    ι ∈ PrimeStrip.Ism p K ↔
      (LogLink.oxMuEquiv p).symm.trans (ι.trans (LogLink.oxMuEquiv p)) ∈
        Iut.Reconstruction.Ism p (PadicAlgCl p) K := by
  have e1 : ∀ x, ((LogLink.oxMuEquiv p).symm.trans (ι.trans (LogLink.oxMuEquiv p)))
      (LogLink.oxMuEquiv p x) = LogLink.oxMuEquiv p (ι x) := fun x => by
    change LogLink.oxMuEquiv p (ι ((LogLink.oxMuEquiv p).symm (LogLink.oxMuEquiv p x))) = _
    rw [MulEquiv.symm_apply_apply]
  rw [mem_PIsm, mem_RIsm]
  constructor
  · intro h
    refine ⟨fun σ a => ?_, fun E hE a => ?_⟩
    · obtain ⟨x, rfl⟩ := (LogLink.oxMuEquiv p).surjective a
      rw [← LogLink.oxMuEquiv_smul p K, e1, e1, h.1, LogLink.oxMuEquiv_smul p K]
    · haveI := hE
      obtain ⟨x, rfl⟩ := (LogLink.oxMuEquiv p).surjective a
      rw [e1]
      have h1 := mem_latticeH_iff_lattice K E.fixingSubgroup x
      have h2 := mem_latticeH_iff_lattice K E.fixingSubgroup (ι x)
      rw [InfiniteGalois.fixedField_fixingSubgroup] at h1 h2
      exact h1.symm.trans ((h.2 E.fixingSubgroup E.fixingSubgroup_isOpen x).trans h2)
  · intro h
    refine ⟨fun σ x => ?_, fun H hH x => ?_⟩
    · apply (LogLink.oxMuEquiv p).injective
      have := h.1 σ (LogLink.oxMuEquiv p x)
      rw [← LogLink.oxMuEquiv_smul p K, e1, e1] at this
      rw [this, LogLink.oxMuEquiv_smul p K]
    · have hc : IsClosed (H : Set (PAdicGalois.GK p K)) := Subgroup.isClosed_of_isOpen _ hH
      have hfix : (IntermediateField.fixedField H).fixingSubgroup = H :=
        InfiniteGalois.fixingSubgroup_fixedField ⟨H, hc⟩
      have hfin : FiniteDimensional K (IntermediateField.fixedField H) :=
        (InfiniteGalois.isOpen_iff_finite _).1 (by rw [hfix]; exact hH)
      have := h.2 (IntermediateField.fixedField H) hfin (LogLink.oxMuEquiv p x)
      rw [e1] at this
      rw [mem_latticeH_iff_lattice, mem_latticeH_iff_lattice]
      exact this

/-- `O^{×μ}(G_K) ≅ O^{×μ}_{\bar{ℚ}_p}` in the form of `PrimeStrip/Mu.lean`. -/
def oxMuGalBar [FiniteDimensional ℚ_[p] K] : OxMuG (PAdicGalois.GK p K) ≃* OxMuBar p :=
  (oxMuGalEquiv p K (PadicAlgCl p)).trans (LogLink.oxMuEquiv p).symm

/-- **The group-theoretic `Ism(G_K)` is `PrimeStrip.Ism p K`** (for `K = L_v`: `IsmV D v`, the
local factor of the (Ind2)-group of `Main.lean`): `mem_IsmG_iff_Ism` and `mem_Ism_iff_IsmR`. -/
theorem mem_IsmG_iff_PIsm [FiniteDimensional ℚ_[p] K]
    (β : OxMuG (PAdicGalois.GK p K) ≃* OxMuG (PAdicGalois.GK p K)) :
    β ∈ IsmG (PAdicGalois.GK p K) ↔
      (oxMuGalBar K).symm.trans (β.trans (oxMuGalBar K)) ∈ PrimeStrip.Ism p K := by
  rw [mem_IsmG_iff_Ism (p := p), mem_Ism_iff_IsmR]
  have e : (oxMuGalEquiv p K (PadicAlgCl p)).symm.trans (β.trans (oxMuGalEquiv p K (PadicAlgCl p)))
      = (LogLink.oxMuEquiv p).symm.trans
          (((oxMuGalBar K).symm.trans (β.trans (oxMuGalBar K))).trans (LogLink.oxMuEquiv p)) := by
    ext x
    simp [oxMuGalBar]
  rw [e]

end Compare

end Iut.Multiradial.LogShell
