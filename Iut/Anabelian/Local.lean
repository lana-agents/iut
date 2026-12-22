/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Anabelian.Model
import Iut.Anabelian.TateTorsion
import Iut.Cor312.ThetaData.TateStructure

/-!
# The local predicates of the model (taxis #279)

Over a complete rank-one valued field `k` and relative to a Tate structure
`S : Iut.TateStructure X.E` on the underlying curve (a pinned Tate uniformization), the
model orbicurve `X = (E, ℓ, M, ±)` is

* of **type `(1, ℤ/ℓℤ)^±`** (*Étale Theta*, Definition 2.5) if `ℓ` is prime, the level is
  `ℓ` and `M` is the **graph line** `μ_ℓ ⊆ E(k)[ℓ]` of `S` — the kernel of the graph
  quotient `E[ℓ] → E[ℓ]/μ_ℓ ≅ ℤ/ℓℤ` (the quotient of the tempered fundamental group of
  the Tate curve corresponding to the dual graph of its special fibre), so that the cover
  `X_M → X` is the one attached to the graph quotient;
* a **theta-root model** (*Étale Theta*, Definition 2.5(i), with Definition 2.1): `X̲` is of
  type `(1, ℓ-tors)` (Definition 2.1: `ℓ` prime, no `±`, `M ⊆ E(k)[ℓ]` of order `ℓ`; the record
  model additionally requires `|E(k)[ℓ]| = ℓ²`, see below; `Orbicurve.IsTypeOneEllTors`) and
  the cyclic quotient `E(k)[ℓ] ↠ E(k)[ℓ]/M ≅ ℤ/ℓℤ`
  defining the cover `X̲ → X` is the graph quotient of the Tate curve modulo `ℓ`, i.e. `M` is
  the graph line `μ_ℓ`; equivalently (`isThetaRootModel_iff_resid_ker`), `M` is the kernel of the
  graph character `E(k)[ℓ] → ℤ/ℓℤ`, `[u] ↦ n mod ℓ` for `u^ℓ = q^n`
  (`Iut.TateStructure.resid`).

  **Honesty note (MR1).** This is [EtTh] Definition 2.5 *in the record model* `(E, ℓ, M, ±)`:
  the graph quotient is the one of `k^×/q^ℤ`, not yet the quotient `Π^tp_X ↠ ℤ` of the genuine
  tempered fundamental group `Orbicurve.temperedPi1`. The comparison of the two (the
  identification `Δ_X^ell ≅ E[ℓ]` for the genuine π₁ and the graph quotient of the tempered π₁
  of the Tate curve) belongs to MR13/MR14; it is tracked as the debt `IsThetaRootModel` of
  `scripts/debts.txt`. Unlike the former definition (an alias of `IsTypeOneZModPM`), it
  contains the conditions of Definition 2.1 (no `±`, `M ⊆ E(k)[ℓ]`). The condition
  `|E(k)[ℓ]| = ℓ²` is *not* part of Definition 2.1, where only the cusps of `X̲` are rational:
  the record model requires the full `ℓ`-torsion to be rational, which is stronger than
  Definition 2.1 and is satisfied for `K = F(E[ℓ])`;

and its **canonical graph cusp** is the cusp of a canonical generator `±q^{1/ℓ}` of the
graph quotient (`Iut.TateStructure.IsCanonical`), or `0` if there is none.
-/

namespace Iut.Anabelian

universe u

open WeierstrassCurve

variable {k : Type u} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))] [CompleteSpace k]

namespace Orbicurve

open scoped Classical in
/-- **Type `(1, ℤ/ℓℤ)^±`** relative to a Tate structure: level a prime `ℓ` and `M` the graph
line `μ_ℓ`. The `±`-flag is not constrained: both `X̲` and `C̲ = X̲/±` of the Θ-data are
required to be of this type at the bad places. -/
def IsTypeOneZModPM (ℓ : ℕ) (X : Orbicurve k) (S : TateStructure X.E) : Prop :=
  ℓ.Prime ∧ X.level = ℓ ∧ X.M = S.graphLine ℓ ∧ Nat.card X.M = ℓ

open scoped Classical in
/-- **Theta-root models** (*Étale Theta*, Definition 2.5(i), with Definition 2.1), in the
record model: `X̲` is of type `(1, ℓ-tors)` and its cyclic quotient `E(k)[ℓ]/M ≅ ℤ/ℓℤ` is the
graph quotient of the Tate structure modulo `ℓ` (`M` is the graph line `μ_ℓ`). The record model
also requires the full `ℓ`-torsion to be rational (`|E(k)[ℓ]| = ℓ²`), which is stronger than
Definition 2.1 (only the cusps of `X̲` are rational there); it holds for
`K = F(E[ℓ])`. See the module docstring for what is not yet genuine (the tempered graph
quotient, MR13/MR14). -/
def IsThetaRootModel (ℓ : ℕ) (X : Orbicurve k) (S : TateStructure X.E) : Prop :=
  IsTypeOneEllTors ℓ X ∧ X.M = S.graphLine ℓ

omit [CompleteSpace k] in
open scoped Classical in
/-- **[EtTh], Definition 2.5(i) via the graph character**: `X̲` is a theta-root model iff it is
of type `(1, ℓ-tors)` ([EtTh], Definition 2.1) and `M ∩ E(k)[ℓ]` is the kernel of the graph
character `E(k)[ℓ] → ℤ/ℓℤ` of the Tate structure (`Iut.TateStructure.resid`, `[u] ↦ n mod ℓ`
for `u^ℓ = q^n`), i.e. the quotient `E(k)[ℓ] ↠ E(k)[ℓ]/M` defining `X̲ → X` is the graph
quotient modulo `ℓ`. -/
theorem isThetaRootModel_iff_resid_ker (ℓ : ℕ) (X : Orbicurve k) (S : TateStructure X.E) :
    IsThetaRootModel ℓ X S ↔
      IsTypeOneEllTors ℓ X ∧
        (S.resid ℓ).ker = X.M.addSubgroupOf (TateStructure.torsion ℓ X.E) := by
  rw [TateStructure.resid_ker]
  refine and_congr_right fun h => ?_
  obtain ⟨-, hlev, -, hle, -⟩ := h
  have hle' : X.M ≤ TateStructure.torsion ℓ X.E := by
    rw [← hlev]
    exact hle
  constructor
  · intro hM
    rw [hM]
  · intro hM
    rw [AddSubgroup.addSubgroupOf_inj, inf_of_le_left (S.graphLine_le_torsion ℓ),
      inf_of_le_left hle'] at hM
    exact hM.symm

omit [CompleteSpace k] in
open scoped Classical in
/-- A theta-root model is of type `(1, ℤ/ℓℤ)^±` (`IsTypeOneZModPM`). -/
theorem isTypeOneZModPM_of_isThetaRootModel {ℓ : ℕ} {X : Orbicurve k} {S : TateStructure X.E}
    (h : IsThetaRootModel ℓ X S) : IsTypeOneZModPM ℓ X S := by
  obtain ⟨⟨hp, hlev, -, -, hcard, -⟩, hM⟩ := h
  exact ⟨hp, hlev, hM, hcard⟩

open scoped Classical in
/-- **The canonical graph cusp**: the cusp of a canonical generator `±q^{1/ℓ}` of the graph
quotient (`0` if there is none). -/
noncomputable def canonicalGraphCusp (X : Orbicurve k) (S : TateStructure X.E) : X.Cusp :=
  if h : ∃ P : ↥X.torsion, S.IsCanonical X.level P.1 then X.cuspOf (X.toQ h.choose)
  else X.cuspOf 0

end Orbicurve

end Iut.Anabelian
