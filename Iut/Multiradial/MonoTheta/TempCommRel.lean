/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.TempVertexGal
import Iut.Util.SkipPremiseIndex

/-!
# `ThetaCommTempV` plus a closedness clause: relative closedness (MR30 Phase I, WP-TVL)

WP-TCT (`thetaCommTempV_of_top`) derives `ThetaCommTempV D v` (`CoverCommTemp` at `X̲_v → X_v`)
from the unpublished `TempVertexLineV` (a compact commutative `P` covering the image of `Δ^tp_Y̲`
modulo the centre), `NikolovSegalLCSClosed`, `SmoothCurvePi1TFG`, `TempDenseV`, `PivCountable`,
`PivGalSurj`. **WP-TVL did not prove `TempVertexLineV`** (nor `TempVertexGalV`); see
"Why not proved" below. This file replaces the chain's input by `TempCommRelClosedV`, which is
weaker than the old input bundle (`TempVertexLineV` + `NikolovSegalLCSClosed` +
`SmoothCurvePi1TFG` + `PivCountable` + `PivGalSurj`) but **not weaker than `ThetaCommTempV`**.

**Near-equivalence (proved, `coverCommRelClosed_iff`).** `W ≤ l·Δ_Θ` holds trivially
(`tempCommImage_le_coverThetaSub`), and `CoverCommTemp` says `l·Δ_Θ ≤ W`, i.e. `W = l·Δ_Θ`. So,
given density (`TempDenseV`),

  `CoverCommRelClosed ↔ CoverCommTemp ∧ closure(l·Δ_Θ) ∩ Z' ⊆ l·Δ_Θ`

(the clause is `CoverThetaSubRelClosed`; at `v`: `tempCommRelClosedV_iff`; the direction `⇐`,
`coverCommRelClosed_of_coverCommTemp`, needs no density). Hence
`TempCommRelClosedV` is `ThetaCommTempV` plus a closedness clause, **not** a weaker or more
structural statement. The extra clause is expected from Nikolov–Segal and finite generation;
`NikolovSegalLCSClosed` and `SmoothCurvePi1TFG` drop out of `thetaCommTempV_of_relClosed` only
because this closedness is now **assumed**. The genuinely new content of this file is
`TempVertexOpenV` (a sufficient condition for `TempCommRelClosedV`); since WP-TVO it is an
intermediate step of `thetaCommTempV_of_abOpen` (`MonoTheta/TempVertexOpen.lean`).

Write `W ⊆ Δ_X^Θ` for the image of the commutator subgroup `[Δ^tp_X̲, Δ^tp_X̲]` and
`Z' = [Δ_X^Θ, Δ_X^Θ]` (abstract commutator subgroups).

* **`CoverCommRelClosed`** (a `Prop` definition): `closure W ∩ Z' ⊆ W`, i.e. `W` is closed in
  the subspace `Z'`.
* **`coverCommTemp_of_relClosed`** (proved; topology only): density of `Δ^tp_X̲` in `Δ_X̲` and
  `CoverCommRelClosed` imply `CoverCommTemp`. Every commutator of two elements of the image `L` of
  `Δ_X̲` lies in `Z'` and, by continuity of the commutator map and density, in `closure W`. No
  Hausdorff property of `Δ_X^Θ`, hence **no Nikolov–Segal and no finite generation**, and no
  geometric element of graph character `1` (so neither `PivCountable` nor `PivGalSurj`) is used.
* **`coverCommRelClosed_of_vertexLine`** (proved): the old route. With `[[Δ_X, Δ_X], Δ_X]` closed,
  a geometric `δ` with `χ(δ) = 1` and `CoverVertexLine (Ker χ)`, `W` is closed
  (WP-TCT's `isClosed_map_commutator_of_vertexLine`), hence relatively closed. So
  `CoverCommRelClosed` is implied by (is weaker than) the old input bundle; it is not weaker than
  `CoverCommTemp` (`coverCommRelClosed_iff`).
* **`coverCommRelClosed_of_nhds`** (proved; general topology, `closure_inter_subset_of_nhds`): if
  `W` contains `U ∩ Z'` for a neighbourhood `U` of `1`, then `W` is relatively closed (an open
  subgroup of `Z'` is closed in `Z'`).
* **`CoverVertexOpen η δ`** (a `Prop` definition): every element of `Z'` near `1` is a commutator
  `⁅p, δ̄⁆` with `p` in the moved geometric decomposition group `vertexGal η` of WP-VLINE and one
  fixed `δ ∈ Δ^tp_X̲`. **`coverCommRelClosed_of_vertexOpen`** (proved): it implies
  `CoverCommRelClosed` (`p ∈ vertexGal η` is the image of a moved Galois element,
  `vertexGal_le_range`, so `⁅p, δ̄⁆ ∈ W`).

`CoverVertexOpen` is a second sufficient condition, **incomparable** with `CoverVertexLine` as
far as proved here. Unlike `CoverVertexLine` and `CoverVertexGal` it quantifies over no element of
`Δ^tp_Y̲` (no covering condition (ii) of WP-VLINE) and asks no commutativity: it concerns only the
compact group `geomDecomp` of `V'` (Galois theory of `Ω`), the change of base point `η`, one
element `δ` and the group `Δ_X^Θ`.

At `v ∈ V^bad`: the named statements `TempCommRelClosedV hv` (the chain's input) and
`TempVertexOpenV hv` (a sufficient condition; intermediate step of WP-TVO's reduction);
`thetaCommTempV_of_relClosed` (`TempDenseV` + `TempCommRelClosedV ⇒ ThetaCommTempV`),
`tempCommRelClosedV_of_vertexLine`, `tempCommRelClosedV_of_vertexOpen`, `tempCommRelClosedV_iff` and
`etThCor219Cyc_thetaClassV_of_relClosed`.

## Status of the new named statements

Both have **no published source** in this form; both are **expected true, unverified, possibly
false as formalised** (tfg's model of `Π^tp`, continuous-kummer-theory's model of `Δ_X`,
abstract commutator subgroups and abstract quotient `Δ_X^Θ`).

* `TempCommRelClosedV` is implied by `TempVertexLineV` + `NikolovSegalLCSClosed` +
  `SmoothCurvePi1TFG` + `PivCountable` + `PivGalSurj` (`tempCommRelClosedV_of_vertexLine`) and by
  `TempVertexOpenV` (`tempCommRelClosedV_of_vertexOpen`), so it is weaker than the old input
  bundle and no stronger than `TempVertexOpenV`; it is **not weaker than `ThetaCommTempV`**: given
  `TempDenseV` it is `ThetaCommTempV` plus the closedness of `l·Δ_Θ` in `Z'`
  (`tempCommRelClosedV_iff`). Adapted from the same expected structure (no further source).
* `TempVertexOpenV`: why expected true. By the Tate uniformisation `Δ_X^{ab}` is an extension of
  `Ẑ` (graph direction) by the line `Ẑ(1) = T(𝔾_m)`, and `Z'` is procyclic, generated by the
  commutator of two generators of the free profinite group `Δ_X` of rank `2`
  ([SGA1] Exp. XIII Cor. 2.12, cf. `SmoothCurvePi1TFG`); for `V'` over the Gauss point of the Tate
  coordinate the image of `geomDecomp` fills the line modulo the centre (the residue extensions
  `k(ū^{1/n}) / k(ū)` have degree `n`), and for `δ` of nonzero graph coordinate the commutator
  pairing `p ↦ ⁅p, δ̄⁆` maps the line onto an open subgroup of `Z'`. None of this is formalised.
  **WP-TVO** (`MonoTheta/TempVertexOpen.lean`): `TempVertexOpenV` is not proved, but its
  commutator-level content is: it follows (`tempVertexOpenV_of_abOpen`, proved) from
  `NikolovSegalLCSClosed` (published), `DeltaXTwoGenEtV` (two topological generators of `π₁ᵉᵗ`;
  published modulo an identification that is not formalised) and the abelian, unpublished,
  possibly false `VertexAbOpenV` (`p ∈ vertexGal η` and `δ̄` generate an open subgroup of
  `Δ_X^Θ` modulo `[Δ_X^Θ, Δ_X^Θ]`).

## Why `TempVertexLineV` is not proved

Any proof needs (1) coordinates on `Δ_X^Θ`: that `Δ_X^{ab}` has rank `2` with the Tate line, and
`Z'` procyclic; (2) the Kummer computation at the Gauss point (the geometric decomposition group
fills the line); and, for `TempVertexLineV` itself (unlike `TempVertexOpenV`), (3) control of
**every** element of `Δ^tp_Y̲` modulo `[Δ_X, Δ_X]`, for which tfg's `temperedPi1` (automorphisms
of a fibre functor, no vertex groups) offers no description. None of (1)–(3) is in the stack. The
results proved since WP-VLINE (`thetaRootTempV`: `Π^tp_Y ≤ ι(Π^tp_X̲)`; `character_iota`:
`χ_v = χ_X ∘ ι`; `M = μ_ℓ` in `thetaRootFieldV`) concern the graph character and the field of
definition of the theta root, i.e. the **graph** coordinate; they say nothing about the image of
`Δ^tp_Y̲` in `Δ_X^{ab}` beyond its trivial graph coordinate, and are not used here.

**Inputs actually used.** `CoverCommRelClosed` depends on `Π^tp` only through `tempToDeltaTheta`
(the map `Δ^tp_X̲ → Δ_X^Θ`) and on `Δ_X^Θ` only through its group structure and quotient
topology; `CoverVertexOpen` additionally only through `vertexGal η` (WP-VLINE: `geomDecomp` of
`V'` and `transportPi η`) and `δ`. **This is a reduction, not a proof of [EtTh] Prop. 2.12(i).**
-/

open scoped commutatorElement

open CategoryTheory TemperedFundamentalGroups TemperedFundamentalGroups.Kummer Pi1.Orbifold
  AffOrbicurve KummerTheory KummerTheory.Curve

noncomputable section

universe u

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip

/-! ### General topology -/

section Top

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- **A relatively open subgroup is relatively closed** (proved; general topology): if `W ≤ Z`
and `W` contains `U ∩ Z` for a neighbourhood `U` of `1`, then `closure W ∩ Z ⊆ W`. -/
theorem closure_inter_subset_of_nhds {W Z : Subgroup Q} (hWZ : W ≤ Z) {U : Set Q}
    (hU : U ∈ nhds (1 : Q)) (hUW : ∀ z ∈ U, z ∈ Z → z ∈ W) :
    closure (W : Set Q) ∩ Z ⊆ W := by
  rintro x ⟨hx, hxZ⟩
  have hn : (fun y => x⁻¹ * y) ⁻¹' U ∈ nhds x := by
    refine (continuous_const_mul x⁻¹).continuousAt.preimage_mem_nhds ?_
    rwa [inv_mul_cancel]
  obtain ⟨w, hwU, hwW⟩ := mem_closure_iff_nhds.1 hx _ hn
  have h1 : x⁻¹ * w ∈ W := hUW _ hwU (Z.mul_mem (Z.inv_mem hxZ) (hWZ hwW))
  have hx' : x = w * (x⁻¹ * w)⁻¹ := by group
  rw [hx']
  exact W.mul_mem hwW (W.inv_mem h1)

/-- **Commutators of a closure, relative version** (proved; general topology): if `L ⊆ closure S`,
all commutators of elements of `S` lie in the subgroup `W`, and `W` is closed in the commutator
subgroup `[Q, Q]` (`closure W ∩ [Q, Q] ⊆ W`), then `⁅L, L⁆ ≤ W`. No Hausdorff hypothesis. -/
theorem commutator_le_of_subset_closure_rel {L W : Subgroup Q} {S : Set Q}
    (hL : (L : Set Q) ⊆ closure S)
    (hW : closure (W : Set Q) ∩ (commutator Q : Set Q) ⊆ W)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ ∈ W) : ⁅L, L⁆ ≤ W := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  refine hW ⟨?_, commutatorElement_mem_commutator a b⟩
  have hcont : Continuous fun p : Q × Q => ⁅p.1, p.2⁆ := by
    simp only [commutatorElement_def]
    fun_prop
  have hsub : S ×ˢ S ⊆ (fun p : Q × Q => ⁅p.1, p.2⁆) ⁻¹' closure (W : Set Q) :=
    fun p hp => subset_closure (hS _ hp.1 _ hp.2)
  have h := closure_minimal hsub (isClosed_closure.preimage hcont)
  rw [closure_prod_eq] at h
  exact h (Set.mk_mem_prod (hL ha) (hL hb))

end Top

/-! ### The generic statements -/

section Cover

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  {D₁ D₂ : GaloisData k t} [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  (hH : D₁.H ≤ D₂.H) (hHL : D₁.HL ≤ D₂.HL)
  (O : ValuationSubring k) (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)

/-- `W`: the image of `[Δ^tp_X̲, Δ^tp_X̲]` in `Δ_X^Θ` (a definition). -/
abbrev tempCommImage : Subgroup (deltaTheta D₂) :=
  (commutator (augT D₁ O V hV).ker).map (tempToDeltaTheta hH hHL O V hV)

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` (a quotient of a subgroup of a quotient group) is slow to synthesize
/-- **The statement `CoverCommRelClosed`** (a `Prop` definition, not proved here): the image `W`
of `[Δ^tp_X̲, Δ^tp_X̲]` in `Δ_X^Θ` is closed in the subspace `[Δ_X^Θ, Δ_X^Θ]`:
`closure W ∩ [Δ_X^Θ, Δ_X^Θ] ⊆ W`. Given density of `Δ^tp_X̲` in `Δ_X̲`, equivalent to
`CoverCommTemp` plus the closedness of `l·Δ_Θ` in `[Δ_X^Θ, Δ_X^Θ]` (`coverCommRelClosed_iff`), so
not weaker than `CoverCommTemp`. Implied by the closedness of `W`
(`coverCommRelClosed_of_isClosed`, hence by `CoverVertexLine` with WP-TCT's inputs,
`coverCommRelClosed_of_vertexLine`) and by `CoverVertexOpen`
(`coverCommRelClosed_of_vertexOpen`). No published source in this form. -/
def CoverCommRelClosed : Prop :=
  closure (tempCommImage hH hHL O V hV : Set (deltaTheta D₂)) ∩
    (commutator (deltaTheta D₂) : Set (deltaTheta D₂)) ⊆ tempCommImage hH hHL O V hV

/-- `W ≤ [Δ_X^Θ, Δ_X^Θ]`. -/
theorem tempCommImage_le_commutator :
    tempCommImage hH hHL O V hV ≤ commutator (deltaTheta D₂) := by
  rw [Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [Subgroup.mem_comap, map_commutatorElement]
  exact commutatorElement_mem_commutator _ _

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` is slow to synthesize
/-- **`CoverCommRelClosed` from the closedness of `W`** (proved; by definition of the closure). -/
theorem coverCommRelClosed_of_isClosed
    (h : IsClosed (tempCommImage hH hHL O V hV : Set (deltaTheta D₂))) :
    CoverCommRelClosed hH hHL O V hV := by
  intro x hx
  rw [h.closure_eq] at hx
  exact hx.1

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` is slow to synthesize
/-- **`CoverCommRelClosed` from a relatively open `W`** (proved; `closure_inter_subset_of_nhds`):
if `W` contains every element of `[Δ_X^Θ, Δ_X^Θ]` in a neighbourhood `U` of `1`. -/
theorem coverCommRelClosed_of_nhds {U : Set (deltaTheta D₂)} (hU : U ∈ nhds 1)
    (hUW : ∀ z ∈ U, z ∈ commutator (deltaTheta D₂) → z ∈ tempCommImage hH hHL O V hV) :
    CoverCommRelClosed hH hHL O V hV :=
  closure_inter_subset_of_nhds (tempCommImage_le_commutator hH hHL O V hV) hU hUW

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` is slow to synthesize
/-- **`CoverCommRelClosed` from WP-TCT's inputs** (proved): `[[Δ_X, Δ_X], Δ_X]` closed (`hcl`),
a geometric `δ` with `χ(δ) = 1` and `CoverVertexLine (Ker χ)`. Then `W` is closed
(`isClosed_map_commutator_of_vertexLine`, as in `coverCommTemp_of_top`). -/
theorem coverCommRelClosed_of_vertexLine
    (hcl : IsClosed (thetaKernel (deltaPi D₂) : Set (deltaPi D₂)))
    (χ : TempPi D₁ O V hV →* Multiplicative ℤ) {δ : TempPi D₁ O V hV}
    (hδ : augT D₁ O V hV δ = 1) (hχ : χ δ = Multiplicative.ofAdd 1)
    (hP : CoverVertexLine hH hHL O V hV χ.ker) : CoverCommRelClosed hH hHL O V hV := by
  haveI : IsClosed (thetaKernel (deltaPi D₂) : Set (deltaPi D₂)) := hcl
  obtain ⟨P, hPc, hPcomm, hPT, hY⟩ := hP
  exact coverCommRelClosed_of_isClosed hH hHL O V hV
    (isClosed_map_commutator_of_vertexLine (tempToDeltaTheta hH hHL O V hV)
      (thetaQuot_isClassTwo _) P hPc hPcomm hPT
      (χ.ker.comap (augT D₁ O V hV).ker.subtype) ⟨δ, hδ⟩
      (exists_zpow_mul_mem_ker (χ.comp (augT D₁ O V hV).ker.subtype) hχ)
      (fun b hb => hY b hb))

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X ⊆ Π_X` (a quotient group) is slow to synthesize
/-- **`CoverCommTemp` from density and relative closedness** (proved; topology only): the image of
`Δ^tp_X̲` in `Δ_X̲` is dense (`hdense`) and `CoverCommRelClosed`. No Hausdorff property of
`Δ_X^Θ` (so no Nikolov–Segal), no finite generation, no element of graph character `1`. -/
theorem coverCommTemp_of_relClosed (hdense : DenseRange (tempToDelta (D₁ := D₁) O V hV))
    (h : CoverCommRelClosed hH hHL O V hV) : CoverCommTemp hH hHL O V hV := by
  set θ := tempToDeltaTheta hH hHL O V hV
  have hg : Continuous ((toDeltaTheta D₂).comp (coverDeltaMap hH hHL)) :=
    QuotientGroup.continuous_mk.comp (continuous_coverDeltaMap hH hHL)
  have hL : (coverDeltaTheta hH hHL : Set (deltaTheta D₂)) ⊆ closure (Set.range θ) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ closure (Set.range (tempToDelta (D₁ := D₁) O V hV)) :=
      hdense.closure_eq ▸ Set.mem_univ x
    refine (map_mem_closure hg hx fun y hy => ?_)
    obtain ⟨a, rfl⟩ := hy
    exact ⟨a, rfl⟩
  refine commutator_le_of_subset_closure_rel hL h ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← map_commutatorElement]
  exact Subgroup.mem_map_of_mem _ (commutatorElement_mem_commutator a b)

/-- **`W ≤ l·Δ_Θ`** (proved; formal): the image of `[Δ^tp_X̲, Δ^tp_X̲]` lies in
`[Δ_X̲^Θ, Δ_X̲^Θ]` (`coverThetaSub`), since `Δ^tp_X̲ → Δ_X^Θ` factors through `Δ_X̲`. So
`CoverCommTemp` (`l·Δ_Θ ≤ W`) says exactly `W = l·Δ_Θ` (`tempCommImage_eq_of_coverCommTemp`). -/
theorem tempCommImage_le_coverThetaSub :
    tempCommImage hH hHL O V hV ≤ coverThetaSub hH hHL := by
  rw [Subgroup.map_le_iff_le_comap, commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [Subgroup.mem_comap, map_commutatorElement, coverThetaSub]
  exact Subgroup.commutator_mem_commutator (tempToDeltaTheta_mem (hH := hH) (hHL := hHL) a)
    (tempToDeltaTheta_mem (hH := hH) (hHL := hHL) b)

/-- Under `CoverCommTemp`, `W = l·Δ_Θ` (proved; `tempCommImage_le_coverThetaSub`). -/
theorem tempCommImage_eq_of_coverCommTemp (h : CoverCommTemp hH hHL O V hV) :
    tempCommImage hH hHL O V hV = coverThetaSub hH hHL :=
  le_antisymm (tempCommImage_le_coverThetaSub hH hHL O V hV) h

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` is slow to synthesize
/-- **The clause `CoverThetaSubRelClosed`** (a `Prop` definition, not proved here; profinite
only, no tempered group): `l·Δ_Θ = [Δ_X̲^Θ, Δ_X̲^Θ]` is closed in the subspace
`[Δ_X^Θ, Δ_X^Θ]`. Expected (not proved here) from Nikolov–Segal and finite generation:
closed commutator subgroups make `Δ_X^Θ` Hausdorff (cf. `isClosed_thetaKernel_Xv`) and
`l·Δ_Θ` the image of a compact group. No consumer; it records the gap between
`CoverCommRelClosed` and `CoverCommTemp` (`coverCommRelClosed_iff`). -/
def CoverThetaSubRelClosed : Prop :=
  closure (coverThetaSub hH hHL : Set (deltaTheta D₂)) ∩
    (commutator (deltaTheta D₂) : Set (deltaTheta D₂)) ⊆ coverThetaSub hH hHL

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` is slow to synthesize
/-- **The converse: `CoverCommRelClosed` from `CoverCommTemp`** (proved; formal): with
`CoverCommTemp`, `W = l·Δ_Θ`, so `CoverCommRelClosed` is `CoverThetaSubRelClosed`. -/
theorem coverCommRelClosed_of_coverCommTemp (h : CoverCommTemp hH hHL O V hV)
    (hcl : CoverThetaSubRelClosed hH hHL) : CoverCommRelClosed hH hHL O V hV := by
  unfold CoverCommRelClosed
  rw [tempCommImage_eq_of_coverCommTemp hH hHL O V hV h]
  exact hcl

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` is slow to synthesize
/-- **`CoverCommRelClosed` is `CoverCommTemp` plus a closedness clause** (proved; formal given
density): if `Δ^tp_X̲` is dense in `Δ_X̲`, then
`CoverCommRelClosed ↔ CoverCommTemp ∧ CoverThetaSubRelClosed`. So `CoverCommRelClosed` is not
weaker than `CoverCommTemp`: it is `CoverCommTemp` together with the closedness of `l·Δ_Θ` in
`[Δ_X^Θ, Δ_X^Θ]`. -/
theorem coverCommRelClosed_iff (hdense : DenseRange (tempToDelta (D₁ := D₁) O V hV)) :
    CoverCommRelClosed hH hHL O V hV ↔
      CoverCommTemp hH hHL O V hV ∧ CoverThetaSubRelClosed hH hHL := by
  refine ⟨fun h => ?_, fun h => coverCommRelClosed_of_coverCommTemp hH hHL O V hV h.1 h.2⟩
  have hT := coverCommTemp_of_relClosed hH hHL O V hV hdense h
  refine ⟨hT, ?_⟩
  unfold CoverCommRelClosed at h
  rw [tempCommImage_eq_of_coverCommTemp hH hHL O V hV hT] at h
  exact h

variable {V} {V' : ValuationSubring Ω} (hV' : V'.comap (algebraMap k Ω) = O)
  (η : tempFibre O D₁.R D₁.A V hV ≅ tempFibre O D₁.R D₁.A V' hV')

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` is slow to synthesize
/-- **The statement `CoverVertexOpen η δ`** (a `Prop` definition, not proved here): there is a
neighbourhood `U` of `1` in `Δ_X^Θ` such that every `z ∈ U ∩ [Δ_X^Θ, Δ_X^Θ]` is a commutator
`⁅p, δ̄⁆` with `p` in the moved geometric decomposition group `vertexGal η` (WP-VLINE) and `δ̄` the
image of `δ ∈ Δ^tp_X̲`. No published source; see the module docstring for why it is expected for
`V'` over the Gauss point of the Tate coordinate and `δ` of nonzero graph coordinate. -/
def CoverVertexOpen (δ : (augT D₁ O V hV).ker) : Prop :=
  ∃ U ∈ nhds (1 : deltaTheta D₂), ∀ z ∈ U, z ∈ commutator (deltaTheta D₂) →
    ∃ p ∈ vertexGal hH hHL O hV hV' η, z = ⁅p, tempToDeltaTheta hH hHL O V hV δ⁆

/-- **`CoverCommRelClosed` from `CoverVertexOpen η δ`** (proved): `p ∈ vertexGal η` is the image
of some `g ∈ Δ^tp_X̲` (`vertexGal_le_range`), so `⁅p, δ̄⁆` is the image of `⁅g, δ⁆ ∈ [Δ^tp_X̲,
Δ^tp_X̲]`; conclude by `coverCommRelClosed_of_nhds`. -/
theorem coverCommRelClosed_of_vertexOpen [IsReduced D₁.R] [Subsingleton D₁.A]
    (δ : (augT D₁ O V hV).ker) (h : CoverVertexOpen hH hHL O hV hV' η δ) :
    CoverCommRelClosed hH hHL O V hV := by
  obtain ⟨U, hU, hUW⟩ := h
  refine coverCommRelClosed_of_nhds hH hHL O V hV hU fun z hz hzZ => ?_
  obtain ⟨p, hp, rfl⟩ := hUW z hz hzZ
  obtain ⟨g, hg⟩ := vertexGal_le_range hH hHL O hV hV' η hp
  rw [← hg, ← map_commutatorElement]
  exact Subgroup.mem_map_of_mem _ (commutatorElement_mem_commutator g δ)

end Cover

/-! ### At `v ∈ V^bad` -/

section Genuine

open NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-- **Named debt `TempCommRelClosedV`** (NO published source in this form; expected true,
unverified, POSSIBLY FALSE as formalised): `CoverCommRelClosed` at the cover `X̲_v → X_v`, base
point `Vv D v`: the image of `[Δ^tp_X̲, Δ^tp_X̲]` in `Δ_X^Θ` is closed in `[Δ_X^Θ, Δ_X^Θ]`.
With `TempDenseV` it implies `ThetaCommTempV` (`thetaCommTempV_of_relClosed`); more precisely,
given `TempDenseV` it is EQUIVALENT to `ThetaCommTempV` plus the closedness of `l·Δ_Θ` in
`[Δ_X^Θ, Δ_X^Θ]` (`tempCommRelClosedV_iff`), so it is not weaker than `ThetaCommTempV`. It is
implied by `TempVertexLineV` + `NikolovSegalLCSClosed` + `SmoothCurvePi1TFG` + `PivCountable` +
`PivGalSurj` (`tempCommRelClosedV_of_vertexLine`; weaker than this old input bundle) and by
`TempVertexOpenV` (`tempCommRelClosedV_of_vertexOpen`), both unproved. Why expected true: module
docstring. -/
def TempCommRelClosedV (_hv : v ∈ D.VBad) : Prop :=
  CoverCommRelClosed (DGv_H_le (D := D) (v := v)) DGv_HL_le (canonicalValuationSubring (Kv D v))
    (Vv D v) (Vv_comap D v)

/-- **Named statement `TempVertexOpenV`** (NO published source; expected true, unverified,
POSSIBLY FALSE as formalised; a sufficient condition for `TempCommRelClosedV`, no direct
consumer in the Phase I chain): for some base point `V'` of `Ω_v` over `O_v`, some
`η : F_{Vv} ≅ F_{V'}` and some `δ ∈ Δ^tp_X̲`, `CoverVertexOpen η δ` at `X̲_v → X_v`: every
element of `[Δ_X^Θ, Δ_X^Θ]` near `1` is `⁅p, δ̄⁆` with `p` in the moved geometric
decomposition group of `V'`. Why expected true (for `V'` over the Gauss point of the Tate
coordinate and `δ` of nonzero graph coordinate), and what is missing: module docstring.
WP-TVO: implied by `NikolovSegalLCSClosed`, `DeltaXTwoGenEtV` and `VertexAbOpenV`
(`tempVertexOpenV_of_abOpen`, `MonoTheta/TempVertexOpen.lean`); not proved. -/
def TempVertexOpenV (_hv : v ∈ D.VBad) : Prop :=
  ∃ (V' : ValuationSubring (OmV D v))
    (hV' : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v))
    (η : tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A (Vv D v)
      (Vv_comap D v) ≅ tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A V'
        hV')
    (δ : (augT (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v)).ker),
    CoverVertexOpen (DGv_H_le (D := D) (v := v)) DGv_HL_le (canonicalValuationSubring (Kv D v))
      (Vv_comap D v) hV' η δ

variable {hv : v ∈ D.VBad}

/-- **`ThetaCommTempV` from density and relative closedness** (proved; a reduction, not a proof of
[EtTh] Prop. 2.12(i)): `coverCommTemp_of_relClosed` at `X̲_v → X_v`. Inputs: the statement
`TempDenseV` (proved from `PivCountable`, `PivGalSurj` alone, `tempDenseV_of_piv`, WP-TED)
and the named debt `TempCommRelClosedV` (no published source,
possibly false as formalised). Neither `NikolovSegalLCSClosed` nor `SmoothCurvePi1TFG` nor
`TempVertexLineV` is used, but only because the closedness they would give is now assumed
(`tempCommRelClosedV_iff`). -/
theorem thetaCommTempV_of_relClosed (hd : TempDenseV D v) (h : TempCommRelClosedV hv) :
    ThetaCommTempV D v :=
  coverCommTemp_of_relClosed _ _ _ _ _ hd h

/-- **`TempCommRelClosedV` is `ThetaCommTempV` plus a closedness clause** (proved;
`coverCommRelClosed_iff` at `X̲_v → X_v`): given `TempDenseV`, `TempCommRelClosedV` holds iff
`ThetaCommTempV` holds and `l·Δ_Θ` is closed in `[Δ_X^Θ, Δ_X^Θ]` (`CoverThetaSubRelClosed`). -/
theorem tempCommRelClosedV_iff (hd : TempDenseV D v) :
    TempCommRelClosedV hv ↔ ThetaCommTempV D v ∧
      CoverThetaSubRelClosed (DGv_H_le (D := D) (v := v)) DGv_HL_le :=
  coverCommRelClosed_iff _ _ _ _ _ hd

/-- **`TempCommRelClosedV` from WP-TCT's inputs** (proved; `coverCommRelClosed_of_vertexLine` with
the geometric `δ` of normalised graph character `1`, `exists_normChar_geom`, as in
`thetaCommTempV_of_top`). So `TempCommRelClosedV` is weaker than the old input bundle
(`TempVertexLineV` together with these inputs); it is not weaker than `ThetaCommTempV`
(`tempCommRelClosedV_iff`). -/
theorem tempCommRelClosedV_of_vertexLine (hNS : NikolovSegalLCSClosed.{0})
    (hC : SmoothCurvePi1TFG.{0}) (hP : TempVertexLineV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : TempCommRelClosedV hv := by
  obtain ⟨χ', hker, δ, hδ, hχ⟩ :=
    exists_normChar_geom (augTemp D v) (chiTemp hv) (exists_chiTemp_ne_one hv) (hsurj_of_piv hc hs)
  have hP' : CoverVertexLine (DGv_H_le (D := D) (v := v)) DGv_HL_le
      (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v) χ'.ker := by
    rw [hker]
    exact hP
  exact coverCommRelClosed_of_vertexLine _ _ _ _ _ (isClosed_thetaKernel_Xv hNS hC) χ' hδ hχ hP'

/-- **`TempCommRelClosedV` from `TempVertexOpenV`** (proved; `coverCommRelClosed_of_vertexOpen`).
A reduction to another unpublished statement, not a proof of `TempCommRelClosedV`. -/
theorem tempCommRelClosedV_of_vertexOpen (h : TempVertexOpenV hv) : TempCommRelClosedV hv := by
  haveI : IsDomain (DGv D v).R :=
    inferInstanceAs (IsDomain (Iut.Anabelian.Genuine.galoisData _ _ _ false).R)
  haveI : Subsingleton (DGv D v).A := Iut.EtaleTheta.subsingleton_A_of_le _ (DGv_HL D v).ge
  obtain ⟨V', hV', η, δ, h⟩ := h
  exact coverCommRelClosed_of_vertexOpen _ _ _ _ _ η δ h

/-- **`EtThCor219Cyc` at the theta class, with `ThetaCommTempV` from relative closedness** (a
reduction, not a proof of [EtTh] Cor. 2.19(i)): `etThCor219Cyc_thetaClassV_of` with
`thetaCommTempV_of_relClosed`. Remaining inputs: `ThetaYddCompatV` (proved by
`thetaYddCompatV`), `TempSlimPiX` (published), `PivCountable` (Phase I debt of `Π_v`),
`PivGalSurj` (proved from `PivModelFibreTrans`, WP-GFSOI; that from `SteinGaloisFibreTrans`,
`SemistableNormal` (proved, #146), WP-MFT), the statement
`TempDenseV` (proved from `PivCountable`, `PivGalSurj` alone, `tempDenseV_of_piv`, WP-TED; the
hypothesis `hd` could be dropped) and the named debt
`TempCommRelClosedV` (no published source, possibly false as formalised). Compared with
`etThCor219Cyc_thetaClassV_of_top`, `NikolovSegalLCSClosed`,
`SmoothCurvePi1TFG` and `TempVertexLineV` are not used. -/
theorem etThCor219Cyc_thetaClassV_of_relClosed {N : ℕ} [NeZero N] (h : ThetaYddCompatV hv)
    (hPX : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v))
    (hc : PivCountable D v) (hs : PivGalSurj D v) (hd : TempDenseV D v)
    (hR : TempCommRelClosedV hv) : EtThCor219Cyc hv N (thetaClassV hv N h) :=
  etThCor219Cyc_thetaClassV_of h hPX hc hs (thetaCommTempV_of_relClosed hd hR)

end Genuine

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
