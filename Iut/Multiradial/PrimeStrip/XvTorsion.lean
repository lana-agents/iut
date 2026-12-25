/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.Components
import EllipticCurves.Torsion.TorsionCountCharFree

/-!
# The `ℓ`-torsion of the local model `X̲_v` (IUT I, Definition 3.1 (d), (e))

For initial Θ-data `D` and `v ∈ V^non`, the local model `X̲_v = X̲_K ×_K K_v` (`Xv D v`) has level
`ℓ` (`Xv_level`), and all of its `ℓ`-torsion is `K_v`-rational: `|E(K_v)[ℓ]| = ℓ²`
(`card_torsion_Xv`). The lower bound comes from the injection `E(K)[ℓ] → E(K_v)[ℓ]`
(`sq_le_card_torsion_baseChange`, `X̲_K` being of type `(1, ℓ-tors)`), the upper bound from
elliptic-curves' `card_torsion_le_sq'` (`K_v` has characteristic `0`). Both are proved first for an
arbitrary base change of an orbicurve of type `(1, ℓ-tors)` to a field of characteristic `0`
(`Orbicurve.card_torsion_baseChange`).
-/

noncomputable section

universe u

namespace Iut

namespace Multiradial

namespace PrimeStrip

open NumberField Iut.Anabelian

open scoped Classical in
/-- **Base change preserves `|E[ℓ]| = ℓ²`** for an orbicurve of type `(1, ℓ-tors)` and a field
embedding into a field of characteristic `0`. -/
lemma card_torsion_baseChange_of_isTypeOneEllTors {K L : Type u} [Field K] [Field L] [CharZero L]
    (X : Orbicurve K) (f : K →+* L) {ℓ : ℕ} (hX : X.IsTypeOneEllTors ℓ) :
    Nat.card (X.baseChange f).torsion = (X.baseChange f).level ^ 2 := by
  have hℓ : ℓ ≠ 0 := hX.1.ne_zero
  have hlev : (X.baseChange f).level = ℓ := hX.2.1
  haveI hfin : Finite ↥(AddSubgroup.torsionBy (X.E.map f).toAffine.Point (ℓ : ℤ)) :=
    WeierstrassCurve.Affine.finite_torsion_of_intCast_ne_zero (W := (X.E.map f).toAffine)
      two_ne_zero (Nat.cast_ne_zero.2 hℓ)
  have hlo := sq_le_card_torsion_baseChange X f ℓ hX hfin
  have hup : Nat.card ↥(AddSubgroup.torsionBy (X.E.map f).toAffine.Point (ℓ : ℤ)) ≤ ℓ ^ 2 :=
    WeierstrassCurve.Affine.card_torsion_le_sq' (W := (X.E.map f).toAffine)
      (Nat.cast_ne_zero.2 hℓ)
  change Nat.card ↥(AddSubgroup.torsionBy (X.E.map f).toAffine.Point
    ((X.baseChange f).level : ℤ)) = _
  rw [hlev]
  exact le_antisymm hup (by rw [pow_two]; exact hlo)

open scoped Classical in
/-- **Base change preserves `M ⊆ E[ℓ]`.** -/
lemma M_le_torsion_baseChange {K L : Type u} [Field K] [Field L] (X : Orbicurve K) (f : K →+* L)
    (hM : X.M ≤ X.torsion) : (X.baseChange f).M ≤ (X.baseChange f).torsion := by
  rintro _ ⟨P, hP, rfl⟩
  exact Orbicurve.pointMap_mem_torsion _ X (hM hP)

open scoped Classical in
/-- **Base change preserves `|M|`** (`pointMap` is injective). -/
lemma card_M_baseChange {K L : Type u} [Field K] [Field L] (X : Orbicurve K) (f : K →+* L) :
    Nat.card (X.baseChange f).M = Nat.card X.M :=
  (Nat.card_congr (AddSubgroup.equivMapOfInjective _ _ (pointMap_injective _ _)).toEquiv).symm

section Theta

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **`X̲_v` has level `ℓ`**. -/
lemma Xv_level : (Xv D v).level = D.ℓ := D.orb.XKu_type.2.1

/-- **`|E(K_v)[ℓ]| = ℓ²`**: the `ℓ`-torsion of the local model `X̲_v` is `K_v`-rational. -/
lemma card_torsion_Xv : Nat.card (Xv D v).torsion = (Xv D v).level ^ 2 :=
  card_torsion_baseChange_of_isTypeOneEllTors D.orb.XKu _ D.orb.XKu_type

open scoped Classical in
/-- **`M_v ⊆ E(K_v)[ℓ]`** for the local model `X̲_v`. -/
lemma M_le_torsion_Xv : (Xv D v).M ≤ (Xv D v).torsion :=
  M_le_torsion_baseChange D.orb.XKu _ D.orb.XKu_type.2.2.2.1

open scoped Classical in
/-- **`|M_v| = ℓ`** for the local model `X̲_v`. -/
lemma card_M_Xv : Nat.card (Xv D v).M = (Xv D v).level :=
  (card_M_baseChange D.orb.XKu _).trans (D.orb.XKu_type.2.2.2.2.1.trans (Xv_level D v).symm)

end Theta

end PrimeStrip

end Multiradial

end Iut
