/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Iut.EtaleTheta.TempSlimPiY
import TemperedFundamentalGroups.SemiAnbd.DenseSlim

/-!
# MR13: reductions of the debt `FISlim Π^tp_Y`

`Envelope.FISlim P` (every finite-index subgroup of `P` has trivial centralizer) is the
finite-index form of temp-slimness used by the cyclotomic-envelope consumers (`Env/*`, shell #29).
The published statement is **temp-slimness** (open subgroups):

* [EtTh] Prop. 2.11 is stated for `Π` an open subgroup of the tempered (or profinite) fundamental
  group of a hyperbolic orbicurve over a finite extension of `ℚ_p`; its proof is "the
  temp-slimness [i.e. the triviality of the centralizers of all open subgroups] of `Δ, Π`
  [cf. [Mzk14], Example 3.10]" (references/etth.txt, Prop. 2.11 and its proof).
* [Mzk14] = [SemiAnbd] Example 3.10 (references/semianbd.txt, last paragraph of Example 3.10):
  for a smooth log curve over a finite extension `K` of `ℚ_p`, "both `Δ` and `Π` are temp-slim",
  `Π = π₁^temp(X_K)`, `Δ` the geometric tempered fundamental group.

Neither source states the finite-index form. This file proves everything between the two:

* **`FISlim.of_tempSlim`**: `TempSlim P` and "every finite-index subgroup of `P` is open" give
  `FISlim P`;
* **`FISlim.of_denseRange`**: an injective homomorphism with dense image into a Hausdorff
  temp-slim group gives `FISlim` (`tempered-fundamental-groups`,
  `TempSlim.centralizer_eq_bot_of_denseRange`; ROADMAP §5 row 29);
* **`FISlim.of_residuallyFinite`**: the same with the (discrete) profinite completion of `P`
  (Mathlib `ProfiniteCompletion`, whose dense range is proved): residual finiteness plus
  temp-slimness of the completion give `FISlim P`;
* for the Tate curve: **`TateObject.tempSlim_piY_of_tempSlimPiX`** (`Π^tp_Y` is open in `Π^tp_X`,
  so the debt `TempSlimPiX` = [SemiAnbd] Ex. 3.10 gives temp-slimness of `Π^tp_Y`, which is
  exactly the hypothesis of [EtTh] Prop. 2.11 for `Π = Π^tp_Y`), and
  **`TateObject.fiSlim_piY_of_tempSlimPiX`**: `TempSlimPiX` and `PiYFIOpen` (finite-index subgroups
  of `Π^tp_Y` are open) give `FISlim Π^tp_Y`.

## The two named inputs

* `TateObject.TempSlimPiX`: `Π^tp_X` is temp-slim. **Published**: [SemiAnbd] Example 3.10 (last
  sentence; `X` = the Tate curve minus the origin, a hyperbolic curve over `K`, `[K : ℚ_p] < ∞`).
  The identification of `temperedPi1` (`tempered-fundamental-groups`) with André's `π₁^temp` is
  the one of that dependency (its Theorem A).
* `TateObject.PiYFIOpen`: every finite-index subgroup of `Π^tp_Y` is open. **Not a published
  statement** (we know no reference): it is the gap between [EtTh] Prop. 2.11 (open subgroups,
  isomorphisms of *topological* groups) and the finite-index form chosen by the shell
  (isomorphisms of abstract groups). The route `FISlim.of_denseRange` avoids it but needs a dense
  embedding of `Π^tp_Y` into a Hausdorff temp-slim group; the candidates (the profinite completion
  of `Π^tp_Y`, or the closure of `Π^tp_Y` in `Π̂_X`, which is the kernel of `Π̂_X → ℤ̂` and has
  infinite index) are not covered by a published slimness statement either: [SemiAnbd] Prop.
  3.6(iii) gives the injectivity `π^temp → π̂₁` for semi-graphs of anabelioids, but `Y` is not of
  finite type, so the slimness of `Π̂` of a hyperbolic curve does not apply.
-/

universe u

namespace Iut.EtaleTheta

open TemperedFundamentalGroups

namespace Envelope

variable {P : Type*} [Group P]

/-- **`FISlim` from temp-slimness**, when every finite-index subgroup is open. -/
theorem FISlim.of_tempSlim [TopologicalSpace P] (hP : TemperedFundamentalGroups.TempSlim P)
    (hFI : ∀ H : Subgroup P, H.FiniteIndex → IsOpen (H : Set P)) : FISlim P :=
  fun H hH => hP H (hFI H hH)

/-- **`FISlim` from a dense embedding into a Hausdorff temp-slim group** (e.g. a slim profinite
group; `tempered-fundamental-groups`, `TempSlim.centralizer_eq_bot_of_denseRange`). -/
theorem FISlim.of_denseRange {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
    [T2Space Q] (hQ : TemperedFundamentalGroups.TempSlim Q) (f : P →* Q)
    (hinj : Function.Injective f) (hd : DenseRange f) : FISlim P :=
  fun H hH => by
    haveI := hH
    exact hQ.centralizer_eq_bot_of_denseRange f hinj hd H

/-- **`FISlim` from the profinite completion**: a residually finite group whose (discrete)
profinite completion is temp-slim (= slim, `tempSlim_iff_isSlim`) is `FISlim`. -/
theorem FISlim.of_residuallyFinite (G : GrpCat.{u}) (hG : Group.ResiduallyFinite G)
    (hQ : TemperedFundamentalGroups.TempSlim (ProfiniteCompletion.completion G)) : FISlim G :=
  FISlim.of_denseRange hQ (GrpCat.Hom.hom (ProfiniteCompletion.eta G))
    ((ProfiniteCompletion.etaFn_injective_iff_residuallyFinite G).2 hG)
    (ProfiniteCompletion.denseRange G)

/-- `FISlim` is invariant under group isomorphisms. -/
theorem FISlim.of_mulEquiv {P' : Type*} [Group P'] (e : P ≃* P') (h : FISlim P) : FISlim P' := by
  intro H hH
  rw [eq_bot_iff]
  intro x hx
  rw [Subgroup.mem_bot]
  have hH' : (H.comap e.toMonoidHom).FiniteIndex := by
    exact Subgroup.finiteIndex_comap_of_surjective e.surjective
  have hx' : e.symm x ∈ Subgroup.centralizer ((H.comap e.toMonoidHom : Subgroup P) : Set P) := by
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    apply e.injective
    simpa using Subgroup.mem_centralizer_iff.1 hx (e y) hy
  rw [h _ hH', Subgroup.mem_bot] at hx'
  simpa using congrArg e hx'

end Envelope

namespace TateObject

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] [IsReduced R] {A : Type u} [Group A]
  [MulSemiringAction A R] [Subsingleton A] (T : TemperedFundamentalGroups.TateObject.Data O R)
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

/-- **Debt (published): `Π^tp_X` is temp-slim** — [SemiAnbd] = [Mzk14] Example 3.10, last
sentence ("both `Δ` and `Π` are temp-slim", `Π = π₁^temp(X_K)` for a smooth log curve over a
finite extension of `ℚ_p`); for `X` the Tate curve minus the origin. -/
def TempSlimPiX : Prop :=
  TemperedFundamentalGroups.TempSlim (temperedPi1 O R A V hV)

/-- **Debt (no published source): every finite-index subgroup of `Π^tp_Y` is open.** The gap
between [EtTh] Prop. 2.11 (open subgroups) and the finite-index form `FISlim` of the shell. -/
def PiYFIOpen : Prop :=
  ∀ H : Subgroup (piY (A := A) T V hV), H.FiniteIndex →
    IsOpen (H : Set (piY (A := A) T V hV))

/-- **`Π^tp_Y` is temp-slim**, given `TempSlimPiX` ([SemiAnbd] Ex. 3.10): `Π^tp_Y` is an open
subgroup of `Π^tp_X`. This is the hypothesis of [EtTh] Prop. 2.11 for `Π = Π^tp_Y`. -/
theorem tempSlim_piY_of_tempSlimPiX (h : TempSlimPiX (A := A) V hV) :
    TemperedFundamentalGroups.TempSlim (piY (A := A) T V hV) :=
  TemperedFundamentalGroups.TempSlim.of_isOpen h (isOpen_piY T V hV)

/-- **`FISlim Π^tp_Y`** from `TempSlimPiX` ([SemiAnbd] Ex. 3.10) and `PiYFIOpen`. -/
theorem fiSlim_piY_of_tempSlimPiX (h : TempSlimPiX (A := A) V hV)
    (hFI : PiYFIOpen (A := A) T V hV) : Envelope.FISlim (piY (A := A) T V hV) :=
  Envelope.FISlim.of_tempSlim (tempSlim_piY_of_tempSlimPiX T V hV h) hFI

end TateObject

end Iut.EtaleTheta
