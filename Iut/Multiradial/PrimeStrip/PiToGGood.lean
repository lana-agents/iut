/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.Local
import Iut.Anabelian.Genuine.GeomConn

/-!
# Debt H3 at `V^good ∩ V^non`: `Π_v ↠ G_v` (MR20)

`PrimeStrip.PiToGQuotient D v` (`PrimeStrip/Local.lean`, debt H3 of the MR20 plan) asks that
`Π_v → G_v` be a quotient map of topological groups: surjective, with open images of open
subgroups. This file proves it **at the places `v ∉ V^bad`**, where `Π_v` is the profinite étale
fundamental group of `X̲_v` (IUT I, Definition 3.1 (e)):

* **`piConstX_surjective`**: for a model orbicurve `X` over a field of characteristic `0`,
  `π₁(X) → Gal(k̄ / k)` is surjective (geometric connectedness, `Genuine.exists_mem_Hgp_restrict`);
  hence **`piToGX_surjective`**;
* `isOpen_map_of_compactSpace`: a continuous surjective homomorphism out of a compact group onto a
  Hausdorff group maps open subgroups to open subgroups (an open subgroup of a compact group has
  finite index, its image is compact, hence closed, and of finite index, hence open);
* **`piToGQuotient_of_not_mem_VBad`**: `PiToGQuotient D v` for `v ∉ V^bad`;
  `piToGQuotient_of_bad`: `PiToGQuotient D v` for all `v`, from its instances at `v ∈ V^bad`.

At `v ∈ V^bad` (`Π_v` the tempered group, not compact) H3 remains open: tfg's
`Kummer.tempQuotGk` proves it for a base point `V ≤ A` over a `K_v`-rational point in the scheme
case (`H_L = H`), while iut's `Orbicurve.temperedPi1` is taken at the base point
`AffineOrbifold.V` (an arbitrary extension of the valuation of `K_v` to `Ω`, chosen by
`ValuationSubring.exists_comap_eq`) and the presentation is an orbifold when the `±`-flag is set.
The missing input is a change of base point for tfg's tempered fibre functors (an isomorphism
`tempFibre V ≅ tempFibre V'` compatible with the étale comparison up to conjugation).
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open NumberField Iut.Anabelian Iut.Anabelian.Genuine Iut.Frobenioid

/-! ### Geometric connectedness: `π₁(X) ↠ Gal(k̄ / k)` -/

section ConstGal

variable {k : Type} [Field k] [CharZero k] (X : Orbicurve k)

/-- **Geometric connectedness of the model orbicurves**: `π₁(X) → Gal(k̄ / k)` is surjective. -/
theorem piConstX_surjective : Function.Surjective (piConstX X) := by
  intro g
  obtain ⟨σ, hσ, hσg⟩ := exists_mem_Hgp_restrict X.E X.level X.M X.pm g
  refine ⟨QuotientGroup.mk ⟨σ, hσ⟩, AlgEquiv.ext fun c => Subtype.ext ?_⟩
  change (CurvesJacobian.Cusp.galResConst (xG X.E) (galEquiv X.E σ) c : Ω X.E) = g c
  rw [CurvesJacobian.Cusp.galResConst_apply, galEquiv_apply]
  exact hσg c

variable (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [Algebra.IsAlgebraic ℚ_[p] k]

/-- **`π₁(X) → Gal(\bar{ℚ}_p / ι k)` is surjective.** -/
theorem piToGX_surjective : Function.Surjective (piToGX X p) :=
  (galK X p).surjective.comp (piConstX_surjective X)

end ConstGal

/-! ### Open images out of compact groups -/

/-- A continuous surjective homomorphism from a compact group onto a Hausdorff topological group
maps open subgroups to open subgroups. -/
theorem isOpen_map_of_compactSpace {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] (f : G →* H) (hf : Continuous f) (hs : Function.Surjective f) (U : Subgroup G)
    (hU : IsOpen (U : Set G)) : IsOpen (U.map f : Set H) := by
  haveI : Finite (G ⧸ U) := Subgroup.quotient_finite_of_isOpen U hU
  haveI : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  haveI : (U.map f).FiniteIndex :=
    ⟨fun h => Subgroup.FiniteIndex.index_ne_zero (H := U)
      (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_map_dvd U hs))⟩
  have hc : IsClosed (U.map f : Set H) := by
    rw [Subgroup.coe_map]
    exact ((Subgroup.isClosed_of_isOpen U hU).isCompact.image hf).isClosed
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hc

/-! ### H3 at `v ∉ V^bad` -/

section Theta

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **Debt H3 at `v ∉ V^bad`**: `Π_v → G_v` is surjective and maps open subgroups to open
subgroups (`Π_v` is the profinite étale fundamental group of `X̲_v`). -/
theorem piToGQuotient_of_not_mem_VBad (hv : v ∉ D.VBad) : PiToGQuotient D v := by
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  have hs : Function.Surjective (piToGX (Xv D v) (pv D v)) := piToGX_surjective (Xv D v) (pv D v)
  have ho := fun U hU => isOpen_map_of_compactSpace (piToGX (Xv D v) (pv D v))
    (continuous_piToGX (Xv D v) (pv D v)) hs U hU
  unfold PiToGQuotient piToG Piv piData
  rw [if_neg hv]
  exact ⟨hs, ho⟩

/-- `PiToGQuotient D v` for every `v ∈ V^non`, from its instances at the places of `V^bad`. -/
theorem piToGQuotient_of_bad (h : v ∈ D.VBad → PiToGQuotient D v) : PiToGQuotient D v := by
  by_cases hv : v ∈ D.VBad
  · exact h hv
  · exact piToGQuotient_of_not_mem_VBad D v hv

end Theta

end PrimeStrip

end Multiradial

end Iut
