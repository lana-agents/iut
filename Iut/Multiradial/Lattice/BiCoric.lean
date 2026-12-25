/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Lattice.Lattice
import Iut.Multiradial.LogShell.Kummer

/-!
# Bi-coricity of the `D⊢`-prime-strips of the log-theta-lattice (MR30 Phase I, WP-Λ2)

WORK IN PROGRESS (see the PR description).
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory Iut.Reconstruction PrimeStrip Theater ThetaLink LogShell

/-! ### Lifting automorphisms of a group to its group-theoretic `O^{×μ}` -/

section Lift

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {M : Type} [CommMonoid M] [MulDistribMulAction G M]

/-- **The automorphism of `M` induced by `α ∈ Aut(G)`** through an identification
`e : O^{×μ}(G) ≅ M` of the group-theoretic `O^{×μ}(G)` (`LogShell.OxMuG`, constructed from `G`
alone) with `M`: `e ∘ O^{×μ}(α) ∘ e⁻¹`. -/
def liftUnits (e : OxMuG G ≃* M) (α : G ≃ₜ* G) : M ≃* M :=
  e.symm.trans ((oxMuMap α).trans e)

/-- **The induced automorphism is `α`-equivariant** if `e` is `G`-equivariant (functoriality of
`O^{×μ}(−)`, `oxMuMap_conj`). -/
theorem liftUnits_smul (e : OxMuG G ≃* M)
    (he : ∀ g a, e (oxMuMap (conjCont g) a) = g • e a) (α : G ≃ₜ* G) (g : G) (m : M) :
    liftUnits e α (g • m) = α g • liftUnits e α m := by
  obtain ⟨a, rfl⟩ := e.surjective m
  simp only [liftUnits, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rw [← he, MulEquiv.symm_apply_apply, oxMuMap_conj, he]

end Lift

section Kum

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] K]

/-- **`O^{×μ}(G_K) ≅ O^{×μ}_{\bar{ℚ}_p}`** for `G_K = Gal(\bar{ℚ}_p/K)`: local class field theory
(`oxMuGalEquiv`, from `unitsBarEquiv`) followed by the identification of the two models of
`O^{×μ}_{\bar{ℚ}_p}` (`LogLink.oxMuEquiv`). -/
def kumFmu : OxMuG (PAdicGalois.GK p K) ≃* OxMuBar p :=
  (oxMuGalEquiv p K (PadicAlgCl p)).trans (LogLink.oxMuEquiv p).symm

/-- **`kumFmu` is `G_K`-equivariant** (`oxMuGalEquiv_conj`, `LogLink.oxMuEquiv_smul`). -/
theorem kumFmu_conj (σ : PAdicGalois.GK p K) (a : OxMuG (PAdicGalois.GK p K)) :
    kumFmu K (oxMuMap (conjCont σ) a) = σ • kumFmu K a := by
  apply (LogLink.oxMuEquiv p).injective
  simp only [kumFmu, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rw [LogLink.oxMuEquiv_smul, MulEquiv.apply_symm_apply, oxMuGalEquiv_conj]

end Kum

variable (D : InitialThetaData.{0})

section Horiz

attribute [local instance] finiteDimensional_Lv_rigid

/-- **Every automorphism of `G_v` lifts to an automorphism of the `F^{⊢×μ}`-constituent
`G_v ↷ O^{×μ}_{\bar{ℚ}_p}`** (`fmuModel D v`): `α ↦ (α, liftUnits (kumFmu L_v) α)`. -/
def liftFmu (v : Vnon D) (α : Gv D v ≃ₜ* Gv D v) : (fmuModel D v).Iso (fmuModel D v) :=
  ⟨α, liftUnits (kumFmu (Lv D v)) α, liftUnits_smul _ (kumFmu_conj (Lv D v)) α⟩

variable {D}

/-- **IUT II, Corollary 4.10 (iv), last sentence, at the level of the groups `G_v`, `v ∈ V^non`**:
the `G_v`-parts (`dLink`) of the elements of a horizontal arrow of the log-theta-lattice are
**all** families of automorphisms of the `G_v`. Proved: WP-T's `dLink_surjective_onto` reduces
this to lifting automorphisms of `G_v` to `O^{×μ}`, which is `liftFmu`. -/
theorem horiz_dLink_surjective (a : ℤ × ℤ) (α : ∀ v, Gv D v ≃ₜ* Gv D v) :
    ∃ L ∈ horiz D a, ∀ v, dLink L v = α v :=
  (dLink_surjective_onto 1 α).2 fun v => ⟨liftFmu D v (α v), rfl⟩

end Horiz

end Iut.Multiradial
