/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.TempVertexOpen
import Iut.Util.SkipPremiseIndex

/-!
# `VertexAbOpenV`: the graph direction is proved, the line direction remains (MR30 Phase I, WP-VAO)

WP-TVO (`MonoTheta/TempVertexOpen.lean`) reduced `ThetaCommTempV` to the abelian named statement
`VertexAbOpenV` (generic `CoverVertexAbOpen η δ`): for some base point `V'`, change of base point
`η` and `δ ∈ Δ^tp_X̲`, some `p ∈ vertexGal η` and the image `δ̄` of `δ` generate an open subgroup
of `Δ_X^Θ` modulo `[Δ_X^Θ, Δ_X^Θ]`.

**WP-VAO does not prove `VertexAbOpenV`.** It splits it along the expected extension
`0 → Ẑ(1) → Δ_X^{ab} → Ẑ → 0` (graph quotient `Ẑ`, Tate line `Ẑ(1)`), with the **line**
replaced by a subgroup defined from genuine objects, and proves the graph half:

* **The line** (`lineSub PY`, a definition): the closure in `Δ_X^Θ` of the image of
  `Δ^tp_X̲ ∩ PY` together with `[Δ_X^Θ, Δ_X^Θ]`; at `v` with `PY = Π^tp_Y̲ = Ker χ_v`
  (`piYTemp hv`) it is the closure of the image of `Δ^tp_Y̲` modulo commutators. Mathematically
  (not formalised) its image in `Δ_X^{ab}` is the Tate line `Ẑ(1) = T(𝔾_m)`.
* **The graph half** (`isOpen_closure_zpowers_sup_lineSub`, **proved**): if `Δ^tp_X̲` is dense
  in `Δ_X̲` and `χ(δ) = 1` for a character `χ` with kernel `PY`, then `δ̄` and the line generate
  an open subgroup of `Δ_X^Θ` (topological closure). Every `b ∈ Δ^tp_X̲` is `δ^{χ(b)}` times an
  element of `Ker χ`, so the image of `Δ^tp_X̲` lies in `⟨δ̄⟩ · lineSub`; by density so does the
  image of `Δ_X̲` in `Δ_X^Θ`, which is **open** (`isOpen_coverDeltaTheta`, proved: `H_X̲` is
  open in `H_X`, and the quotient maps `H_X ↠ Π_X`, `Δ_X ↠ Δ_X^Θ` are open).
* **The group theory** (`isOpen_closure_pair_of_line`, **proved**, any compact topological group
  `Q`): if `N ⊇ [Q, Q]` is closed, `⟨d⟩ · N` has open closure and `p` together with `[Q, Q]`
  generates a (topologically closed) subgroup that is **relatively open in `N`**, then the closure
  of `⟨p, d⟩ · [Q, Q]` is open (finite-index argument: `S ⊔ N = S · N` is closed, so of finite
  index, and `[S ⊔ N : S] = [N : S ∩ N]` is finite).
* **The remaining named statement** `VertexLineOpenV` (generic `CoverVertexLineOpen η PY`; **no
  published source, expected true, POSSIBLY FALSE as formalised**): for some `V'`, `η`, some
  `p ∈ vertexGal η` generates, together with `[Δ_X^Θ, Δ_X^Θ]`, a closed subgroup that is relatively
  open in the line `lineSub (piYTemp hv)`. This **no longer mentions `δ`**: it is the
  line half only, i.e. (mathematically) the statements that the image of `Δ^tp_Y̲` in
  `Δ_X^{ab}` lies in the procyclic Tate line `Ẑ(1)` and that the geometric decomposition group of
  `V'` (over the Gauss point of the Tate coordinate `u`) maps onto an open subgroup of it
  (Kummer theory at `V'`: the residue extensions `k(ū^{1/n})/k(ū)` have degree `n`, so the
  decomposition group acts on `u^{1/n}` through all of `μ_n`). Consistency (proved,
  `vertexGal_le_lineSub`): `vertexGal η` lies in the line for every Tate data, so `p` is in
  `N` as it should be.

**Reductions (proved).** `vertexAbOpenV_of_lineOpen`: `VertexAbOpenV` from `PivCountable`,
`PivGalSurj` (Phase I debts of `Π_v`; they give `TempDenseV`, `tempDenseV_of_piv`, and a geometric
`δ` with normalised graph character `1`, `exists_normChar_geom`) and `VertexLineOpenV`.
`thetaCommTempV_of_lineOpen`: `ThetaCommTempV` from `NikolovSegalLCSClosed` (published),
`DeltaXTwoGenEtV` (published modulo a non-formalised identification), `PivCountable`,
`PivGalSurj` and `VertexLineOpenV`. **These are reductions, not proofs of [EtTh] Prop. 2.12(i).**

**What remains for a proof of `VertexLineOpenV`** (none of it is in the stack): (a) the Tate
uniformisation of `Δ_X^{ab}` for the punctured curve `X_v` (curves-jacobian's `DeltaAb` and its
Kummer duality with `J[n]` are for the compactified curve and the model `PiX`, not identified with
`deltaPi (DGXv D v)`); (b) that the image of `Δ^tp_Y̲` modulo `[Δ_X, Δ_X]` is procyclic (the
line); (c) a base point `V'` over the Gauss point of the Tate coordinate (Chevalley extension)
and the Kummer computation of its geometric decomposition group on the line.

**Inputs actually used.** `lineSub PY` depends on `PY` only through `Δ^tp_X̲ ∩ PY` and on
`Δ_X^Θ` only through its group structure and quotient topology; `CoverVertexLineOpen η PY` in
addition only on `vertexGal η` (WP-VLINE: `V'` through `geomDecomp O V'`, `η` through
`transportPi η`). The graph half uses the density of `Δ^tp_X̲` in `Δ_X̲`, `δ` with `χ(δ) = 1`
and `Ker χ = PY`, and the openness of `H_X̲` in `Gal(Ω/K₀)` (a field of `GaloisData`).
-/

open scoped commutatorElement

open CategoryTheory TemperedFundamentalGroups TemperedFundamentalGroups.Kummer Pi1.Orbifold
  AffOrbicurve KummerTheory KummerTheory.Curve

noncomputable section

universe u

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip

/-! ### Group theory -/

section GroupTheory

variable {Q : Type*} [Group Q]

/-- **A subgroup containing the commutator subgroup is normal** (proved: `g n g⁻¹ = ⁅g, n⁆ n`). -/
theorem normal_of_commutator_le {N : Subgroup Q} (h : commutator Q ≤ N) : N.Normal := by
  refine ⟨fun n hn g => ?_⟩
  have hc : ⁅g, n⁆ ∈ N :=
    h (Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top n))
  have he : g * n * g⁻¹ = ⁅g, n⁆ * n := by
    rw [commutatorElement_def]
    group
  rw [he]
  exact N.mul_mem hc hn

variable [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- **Open modulo commutators from a graph half and a line half** (proved; group theory and
topology). In a compact group `Q`, let `N ⊇ [Q, Q]` be closed. If the closure of `⟨d⟩ · N` is
open (graph half) and the closure `P` of `⟨p⟩ · [Q, Q]` is relatively open in `N` (line half),
then the closure `S` of `⟨p, d⟩ · [Q, Q]` is open: `S ⊔ N = S · N` is closed (compact times
closed) and contains the closure of `⟨d⟩ · N`, so it is open, of finite index; `S ∩ N ⊇ P ∩ N`
has finite index in the compact `N`; `[S ⊔ N : S] = [N : S ∩ N]` (`S` is normal); so `S` is
closed of finite index, hence open. -/
theorem isOpen_closure_pair_of_line [CompactSpace Q] (p d : Q) (N : Subgroup Q)
    (hNc : IsClosed (N : Set Q)) (hCN : commutator Q ≤ N)
    (hgraph : IsOpen ((Subgroup.zpowers d ⊔ N).topologicalClosure : Set Q))
    (hline : IsOpen (N.subtype ⁻¹'
      ((Subgroup.zpowers p ⊔ commutator Q).topologicalClosure : Set Q))) :
    IsOpen ((Subgroup.closure {p, d} ⊔ commutator Q).topologicalClosure : Set Q) := by
  set S := (Subgroup.closure {p, d} ⊔ commutator Q).topologicalClosure with hS
  set P := (Subgroup.zpowers p ⊔ commutator Q).topologicalClosure with hP
  have hCS : commutator Q ≤ S := le_sup_right.trans (Subgroup.le_topologicalClosure _)
  haveI : S.Normal := normal_of_commutator_le hCS
  haveI : N.Normal := normal_of_commutator_le hCN
  have hSc : IsClosed (S : Set Q) := Subgroup.isClosed_topologicalClosure _
  have hpS : p ∈ S := Subgroup.le_topologicalClosure _
    (Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_insert _ _)))
  have hdS : d ∈ S := Subgroup.le_topologicalClosure _
    (Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)))
  have hPS : P ≤ S := Subgroup.topologicalClosure_minimal _
    (sup_le ((Subgroup.zpowers_le).2 hpS) hCS) hSc
  have hSN : IsClosed ((S ⊔ N : Subgroup Q) : Set Q) := by
    rw [Subgroup.mul_normal]
    exact hNc.mul_left_of_isCompact hSc.isCompact
  have hle : (Subgroup.zpowers d ⊔ N).topologicalClosure ≤ S ⊔ N :=
    Subgroup.topologicalClosure_minimal _
      (sup_le ((Subgroup.zpowers_le).2 (Subgroup.mem_sup_left hdS)) le_sup_right) hSN
  have hSNo : IsOpen ((S ⊔ N : Subgroup Q) : Set Q) := Subgroup.isOpen_mono hle hgraph
  have h1 : (S ⊔ N).index ≠ 0 := by
    haveI := Subgroup.quotient_finite_of_isOpen _ hSNo
    exact Subgroup.index_ne_zero_of_finite
  have h2 : S.relIndex N ≠ 0 := by
    haveI : CompactSpace N := isCompact_iff_compactSpace.1 hNc.isCompact
    have ho : IsOpen ((P.subgroupOf N : Subgroup N) : Set N) := hline
    haveI := Subgroup.quotient_finite_of_isOpen _ ho
    have h0 : P.relIndex N ≠ 0 := Subgroup.index_ne_zero_of_finite
    exact fun h => h0 (Subgroup.relIndex_eq_zero_of_le_left hPS h)
  have h3 : S.index ≠ 0 := by
    rw [← Subgroup.relIndex_mul_index (le_sup_left : S ≤ S ⊔ N), Subgroup.relIndex_sup_left]
    exact mul_ne_zero h2 h1
  haveI : S.FiniteIndex := ⟨h3⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ hSc

end GroupTheory

/-! ### Generic statements -/

section Generic

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  {D₁ D₂ : GaloisData k t} (hH : D₁.H ≤ D₂.H) (hHL : D₁.HL ≤ D₂.HL)

omit [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω] in
/-- **The image of `Π_X̲` in `Π_X` is open** (proved): it is the image of the open
`H_X̲ ⊆ H_X` (`GaloisData.isOpen_H`) under the open quotient map `H_X ↠ Π_X`. -/
theorem isOpen_range_coverPiMap : IsOpen (Set.range (coverPiMap hH hHL)) := by
  have he : Set.range (coverPiMap hH hHL) =
      (QuotientGroup.mk : D₂.H → Pi D₂) '' {x : D₂.H | (x : Ω ≃ₐ[K₀ k t] Ω) ∈ D₁.H} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      induction x using QuotientGroup.induction_on with
      | H h => exact ⟨Subgroup.inclusion hH h, h.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨QuotientGroup.mk ⟨x, hx⟩, rfl⟩
  rw [he]
  exact QuotientGroup.isOpenMap_coe _ (D₁.isOpen_H.preimage continuous_subtype_val)

set_option synthInstance.maxHeartbeats 400000 in
-- the topologies of `Π`, `Δ` and `Δ^Θ` are slow to synthesize
/-- **The image `Δ_X̲^Θ` of `Δ_X̲` in `Δ_X^Θ` is open** (proved): the image of `Δ_X̲` in `Δ_X` is
`Δ_X ∩ Im(Π_X̲ → Π_X)` (`Π_X̲ → Π_X` lies over `G_k`), open by `isOpen_range_coverPiMap`;
`Δ_X ↠ Δ_X^Θ` is an open quotient map. -/
theorem isOpen_coverDeltaTheta : IsOpen (coverDeltaTheta hH hHL : Set (deltaTheta D₂)) := by
  have h1 : Set.range (coverDeltaMap hH hHL) =
      (Subtype.val : deltaPi D₂ → Pi D₂) ⁻¹' Set.range (coverPiMap hH hHL) := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      have hx1 : x ∈ deltaPi D₁ := by
        change piToGk D₁ x = 1
        rw [← piToGk_coverPiMap hH hHL, hx]
        exact y.2
      exact ⟨⟨x, hx1⟩, Subtype.ext hx⟩
  have h2 : IsOpen (Set.range (coverDeltaMap hH hHL)) := by
    rw [h1]
    exact (isOpen_range_coverPiMap hH hHL).preimage continuous_subtype_val
  have h3 : (coverDeltaTheta hH hHL : Set (deltaTheta D₂)) =
      (toDeltaTheta D₂) '' Set.range (coverDeltaMap hH hHL) := by
    rw [coverDeltaTheta, MonoidHom.coe_range, MonoidHom.coe_comp, Set.range_comp]
  rw [h3]
  exact QuotientGroup.isOpenMap_coe _ h2

variable (O : ValuationSubring k) {V : ValuationSubring Ω} (hV : V.comap (algebraMap k Ω) = O)

/-- **The line `lineSub PY ⊆ Δ_X^Θ`** (a definition): the closure of the image of
`Δ^tp_X̲ ∩ PY` together with `[Δ_X^Θ, Δ_X^Θ]`. For `PY = Π^tp_Y̲` its image in `Δ_X^{ab}` is
expected (not proved) to be the Tate line `Ẑ(1)`. -/
def lineSub (PY : Subgroup (TempPi D₁ O V hV)) : Subgroup (deltaTheta D₂) :=
  ((PY.comap (augT D₁ O V hV).ker.subtype).map (tempToDeltaTheta hH hHL O V hV) ⊔
    commutator (deltaTheta D₂)).topologicalClosure

theorem isClosed_lineSub (PY : Subgroup (TempPi D₁ O V hV)) :
    IsClosed (lineSub hH hHL O hV PY : Set (deltaTheta D₂)) :=
  Subgroup.isClosed_topologicalClosure _

theorem commutator_le_lineSub (PY : Subgroup (TempPi D₁ O V hV)) :
    commutator (deltaTheta D₂) ≤ lineSub hH hHL O hV PY :=
  le_sup_right.trans (Subgroup.le_topologicalClosure _)

set_option synthInstance.maxHeartbeats 400000 in
-- the topologies of `Δ` and `Δ^Θ` are slow to synthesize
/-- **The graph half** (proved): if `Δ^tp_X̲` is dense in `Δ_X̲` and `δ ∈ Δ^tp_X̲` has `χ(δ) = 1`,
then `δ̄` and the line `lineSub (Ker χ)` generate a subgroup of `Δ_X^Θ` with **open** closure.
Every `b ∈ Δ^tp_X̲` is `δ^{χ(b)} · (δ^{-χ(b)} b)` with the second factor in `Ker χ`, so the image
of `Δ^tp_X̲` lies in `⟨δ̄⟩ · lineSub`; by density and continuity the image of `Δ_X̲` lies in the
closure, and it is open (`isOpen_coverDeltaTheta`). -/
theorem isOpen_closure_zpowers_sup_lineSub (hd : DenseRange (tempToDelta (D₁ := D₁) O V hV))
    (χ : TempPi D₁ O V hV →* Multiplicative ℤ) {δ : (augT D₁ O V hV).ker}
    (hχ : χ δ = Multiplicative.ofAdd 1) :
    IsOpen ((Subgroup.zpowers (tempToDeltaTheta hH hHL O V hV δ) ⊔
      lineSub hH hHL O hV χ.ker).topologicalClosure : Set (deltaTheta D₂)) := by
  set M := Subgroup.zpowers (tempToDeltaTheta hH hHL O V hV δ) ⊔ lineSub hH hHL O hV χ.ker
  have hmaps : ∀ b : (augT D₁ O V hV).ker, tempToDeltaTheta hH hHL O V hV b ∈ M := by
    intro b
    set n : ℤ := Multiplicative.toAdd (χ b)
    have hy : δ ^ (-n) * b ∈ χ.ker.comap (augT D₁ O V hV).ker.subtype := by
      change χ ((δ : TempPi D₁ O V hV) ^ (-n) * b) = 1
      rw [map_mul, map_zpow, hχ]
      apply Multiplicative.toAdd.injective
      simp [n]
    have he : b = δ ^ n * (δ ^ (-n) * b) := by group
    rw [he, map_mul, map_zpow]
    exact M.mul_mem (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers _ _))
      (Subgroup.mem_sup_right (Subgroup.le_topologicalClosure _
        (Subgroup.mem_sup_left ⟨_, hy, rfl⟩)))
  have hcont : Continuous ((toDeltaTheta D₂).comp (coverDeltaMap hH hHL)) :=
    QuotientGroup.continuous_mk.comp (continuous_coverDeltaMap hH hHL)
  have hle : coverDeltaTheta hH hHL ≤ M.topologicalClosure := by
    rintro _ ⟨y, rfl⟩
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe]
    refine map_mem_closure hcont (hd y) ?_
    rintro _ ⟨b, rfl⟩
    exact hmaps b
  exact Subgroup.isOpen_mono hle (isOpen_coverDeltaTheta hH hHL)

variable {V' : ValuationSubring Ω} (hV' : V'.comap (algebraMap k Ω) = O)
  (η : tempFibre O D₁.R D₁.A V hV ≅ tempFibre O D₁.R D₁.A V' hV')

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` is slow to synthesize
/-- **The statement `CoverVertexLineOpen η PY`** (a `Prop` definition, not proved here): some
`p ∈ vertexGal η` generates, together with `[Δ_X^Θ, Δ_X^Θ]`, a closed subgroup of `Δ_X^Θ` that is
**relatively open in the line** `lineSub PY`. No published source; expected true for
`PY = Π^tp_Y̲` and `V'` over the Gauss point of the Tate coordinate (module docstring). -/
def CoverVertexLineOpen (PY : Subgroup (TempPi D₁ O V hV)) : Prop :=
  ∃ p ∈ vertexGal hH hHL O hV hV' η,
    IsOpen ((lineSub hH hHL O hV PY).subtype ⁻¹'
      ((Subgroup.zpowers p ⊔ commutator (deltaTheta D₂)).topologicalClosure : Set (deltaTheta D₂)))

/-- **`vertexGal η` lies in the line `lineSub (Ker χ_T)` for every Tate data `T`** (proved;
`exists_vertexHom_eq`: its elements are images of moved Galois elements, which have graph
character `0`). A consistency check of `CoverVertexLineOpen`, not part of its proof. -/
theorem vertexGal_le_lineSub [IsReduced D₁.R] [Subsingleton D₁.A]
    (T : TateObject.Data O D₁.R) :
    vertexGal hH hHL O hV hV' η ≤
      lineSub hH hHL O hV (TateObject.character (A := D₁.A) T V hV).ker := by
  rintro _ ⟨h, rfl⟩
  obtain ⟨b, hY, hb⟩ := exists_vertexHom_eq hH hHL O hV hV' η h
  rw [← hb]
  exact Subgroup.le_topologicalClosure _ (Subgroup.mem_sup_left ⟨b, hY T, rfl⟩)

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` is slow to synthesize
/-- **`CoverVertexAbOpen η δ` from the graph half and `CoverVertexLineOpen η (Ker χ)`** (proved):
`isOpen_closure_pair_of_line` in the compact group `Δ_X^Θ` (a quotient of the compact `Δ_X`,
`compactSpace_deltaPi`) with `N = lineSub (Ker χ)` and the graph half
`isOpen_closure_zpowers_sup_lineSub` (density of `Δ^tp_X̲`, `χ(δ) = 1`). -/
theorem coverVertexAbOpen_of_lineOpen (hd : DenseRange (tempToDelta (D₁ := D₁) O V hV))
    (χ : TempPi D₁ O V hV →* Multiplicative ℤ) {δ : (augT D₁ O V hV).ker}
    (hχ : χ δ = Multiplicative.ofAdd 1) (h : CoverVertexLineOpen hH hHL O hV hV' η χ.ker) :
    CoverVertexAbOpen hH hHL O hV hV' η δ := by
  haveI : CompactSpace (deltaPi D₂) := compactSpace_deltaPi D₂
  obtain ⟨p, hp, hl⟩ := h
  exact ⟨p, hp, isOpen_closure_pair_of_line p _ _ (isClosed_lineSub hH hHL O hV _)
    (commutator_le_lineSub hH hHL O hV _) (isOpen_closure_zpowers_sup_lineSub hH hHL O hV hd χ hχ)
    hl⟩

end Generic

/-! ### At `v ∈ V^bad` -/

section Genuine

open NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-- **Named statement `VertexLineOpenV`** (NO published source; expected true, unverified,
POSSIBLY FALSE as formalised): for some base point `V'` of `Ω_v` over `O_v` and some
`η : F_{Vv} ≅ F_{V'}`, `CoverVertexLineOpen η Π^tp_Y̲` at `X̲_v → X_v`: some `p ∈ vertexGal η`
generates with `[Δ_X^Θ, Δ_X^Θ]` a closed subgroup relatively open in the line
`lineSub Π^tp_Y̲` (the closure of the image of `Δ^tp_Y̲` modulo commutators). The line half of
`VertexAbOpenV`; no `δ`. Why expected true (Tate line of `Δ_X^{ab}`, Kummer computation at a
`V'` over the Gauss point of the Tate coordinate) and what is missing: module docstring.
WP-VLO: not proved outright; implied by `DeltaXTwoGenEtV` and the finite-level `LineLevelsV`
(`vertexLineOpenV_of_levels`, `MonoTheta/VertexLineLevels.lean`). -/
def VertexLineOpenV (hv : v ∈ D.VBad) : Prop :=
  ∃ (V' : ValuationSubring (OmV D v))
    (hV' : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v))
    (η : tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A (Vv D v)
      (Vv_comap D v) ≅ tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A V'
        hV'),
    CoverVertexLineOpen (DGv_H_le (D := D) (v := v)) DGv_HL_le
      (canonicalValuationSubring (Kv D v)) (Vv_comap D v) hV' η (piYTemp hv)

variable {hv : v ∈ D.VBad}

/-- **`VertexAbOpenV` from `VertexLineOpenV`** (proved; a reduction, not a proof of
`VertexAbOpenV` outright): `δ` is a geometric element of normalised graph character `1`
(`exists_normChar_geom`; tfg's Theorem B and `hsurj_of_piv`), density is `tempDenseV_of_piv`,
and `coverVertexAbOpen_of_lineOpen` applies. Inputs: `PivCountable`, `PivGalSurj` (Phase I
debts of `Π_v`) and `VertexLineOpenV` (no published source, possibly false as formalised). -/
theorem vertexAbOpenV_of_lineOpen (hc : PivCountable D v) (hs : PivGalSurj D v)
    (h : VertexLineOpenV hv) : VertexAbOpenV hv := by
  obtain ⟨χ', hker, δ, hδ, hχ⟩ :=
    exists_normChar_geom (augTemp D v) (chiTemp hv) (exists_chiTemp_ne_one hv) (hsurj_of_piv hc hs)
  obtain ⟨V', hV', η, h⟩ := h
  refine ⟨V', hV', η, ⟨δ, hδ⟩, ?_⟩
  have h' : CoverVertexLineOpen (DGv_H_le (D := D) (v := v)) DGv_HL_le
      (canonicalValuationSubring (Kv D v)) (Vv_comap D v) hV' η χ'.ker := by
    rw [hker]
    exact h
  exact coverVertexAbOpen_of_lineOpen _ _ _ _ _ η (tempDenseV_of_piv hc hs) χ' hχ h'

/-- **`ThetaCommTempV` from `VertexLineOpenV`** (proved; a reduction, not a proof of [EtTh]
Prop. 2.12(i)): `thetaCommTempV_of_abOpen` with `vertexAbOpenV_of_lineOpen`. Inputs:
`NikolovSegalLCSClosed` (published), `DeltaXTwoGenEtV` (published modulo a non-formalised
identification), `PivCountable`, `PivGalSurj` (Phase I debts of `Π_v`) and `VertexLineOpenV` (no
published source, possibly false as formalised). -/
theorem thetaCommTempV_of_lineOpen (hNS : NikolovSegalLCSClosed.{0}) (h2 : DeltaXTwoGenEtV D v)
    (hc : PivCountable D v) (hs : PivGalSurj D v) (h : VertexLineOpenV hv) :
    ThetaCommTempV D v :=
  thetaCommTempV_of_abOpen hNS h2 hc hs (vertexAbOpenV_of_lineOpen hc hs h)

/-- **`EtThCor219Cyc` at the theta class, with `ThetaCommTempV` from `VertexLineOpenV`** (a
reduction, not a proof of [EtTh] Cor. 2.19(i)): `etThCor219Cyc_thetaClassV_of_abOpen` with
`vertexAbOpenV_of_lineOpen`. Remaining inputs: `ThetaYddCompatV` (proved by `thetaYddCompatV`),
`TempSlimPiX` (published), `PivCountable`, `PivGalSurj`, `NikolovSegalLCSClosed`,
`DeltaXTwoGenEtV` and `VertexLineOpenV` (no published source, possibly false as formalised). -/
theorem etThCor219Cyc_thetaClassV_of_lineOpen {N : ℕ} [NeZero N] (h : ThetaYddCompatV hv)
    (hPX : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v))
    (hc : PivCountable D v) (hs : PivGalSurj D v) (hNS : NikolovSegalLCSClosed.{0})
    (h2 : DeltaXTwoGenEtV D v) (hL : VertexLineOpenV hv) :
    EtThCor219Cyc hv N (thetaClassV hv N h) :=
  etThCor219Cyc_thetaClassV_of_abOpen h hPX hc hs hNS h2 (vertexAbOpenV_of_lineOpen hc hs hL)

end Genuine

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
