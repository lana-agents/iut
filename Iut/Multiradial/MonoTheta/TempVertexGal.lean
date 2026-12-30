/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.ThetaCommTempV
import Iut.Util.SkipPremiseIndex

/-!
# A compact candidate for the vertex line: moved geometric decomposition groups (WP-VLINE (A))

`TempVertexLineV hv` (WP-TCT, `MonoTheta/ThetaCommTempV.lean`) is `CoverVertexLine` at
`X̲_v → X_v` for `PY = Π^tp_Y̲`: **some** compact commutative subgroup `P` of `Δ_X^Θ`, inside the
image `T` of `Δ^tp_X̲`, with the image of `Δ^tp_Y̲` in `P · Z(Δ_X^Θ)`. It is not proved (see
"What is not proved" below). This file constructs the candidate for `P` that tfg's model offers
and proves the properties of it that do not need coordinates on `Δ_X^{ab}`.

**Why this candidate.** tfg's `temperedPi1` (the automorphism group of a fibre functor) has no
vertex groups. Its only elements built from a compact group are the **Galois elements**
`galoisToTempered σ`, `σ` in the decomposition group `D_{V'}` of a base point `V'`; they act
trivially on covering spaces of the special fibre, hence have graph coordinate `0`
(tfg's `character_galoisToTempered`). In André's description of the tempered group of the Tate
curve, the decomposition group of a valuation over the Gauss point of a component of the special
fibre is (the arithmetic version of) a vertex group. Galois elements of `V'` are moved to the
base point `V` of `Π^tp` along a change of base point `η : F_V ≅ F_{V'}`
(`(conjEquiv η).symm`, as in WP-PSI3/WP-PSI4).

**Construction** (generic Galois data `D₁ → D₂`, any `V`, `V'`, `η`):

* `decompGal V'`: the `σ ∈ Gal(Ω/K₀)` with `σ(V') = V'`; **closed** (`isClosed_decompGal`: each
  condition `σ x ∈ V'` is clopen, `isClopen_setOf_apply_mem`, Krull topology).
* `geomDecomp O V'`: the elements `h ∈ H_{X̲}` fixing the coordinate ring `R` of `X̲`, preserving
  `V'` and with trivial image in `G_k` (the geometric part of `D_{V'}`, inside `H`); **closed** in
  the compact `H`, hence **compact** (`compactSpace_geomDecomp`).
* `vertexHom η : geomDecomp →* Δ_X^Θ`, `h ↦` the class of `c⁻¹ · h · c` in `Δ_X̲ → Δ_X ↠ Δ_X^Θ`,
  `c = transportPi η`; **continuous** (`continuous_vertexHom`).
* `vertexGal η := (vertexHom η).range`.

**Proved** (no hypotheses beyond the Galois data):

* `isCompact_vertexGal`: `vertexGal η` is compact;
* `exists_vertexHom_eq`, `vertexGal_le_range`: every element of `vertexGal η` is the image of a
  **moved Galois element** `(conjEquiv η).symm (galoisToTempered σ)`, `σ ∈ D_{V'}` geometric,
  which lies in `Δ^tp_X̲` at `V`; so `vertexGal η ≤ T`;
* the same moved element lies in `Π^tp_Y = Ker χ_T` for **every** Tate data `T` (graph
  characters do not change along `η` and kill Galois elements: `character_conjEquiv_symm`,
  `character_galoisToTempered`). So `vertexGal η` lies in the image of `Δ^tp_Y̲` (`hY` of
  `exists_vertexHom_eq`).

**Reduction** (`coverVertexLine_of_vertexGal`, proved): `CoverVertexLine (Ker χ_T)` follows from
`CoverVertexGal η T`: (i) `vertexGal η` is commutative and (ii) the image of every element of
`Δ^tp_X̲ ∩ Ker χ_T` lies in `vertexGal η · Z(Δ_X^Θ)`. At `v ∈ V^bad`: `TempVertexGalV hv` (some
`V'`, `η` with `CoverVertexGal`) implies `TempVertexLineV hv` (`tempVertexLineV_of_gal`).

**WP-TVL** (`MonoTheta/TempCommRel.lean`): neither `TempVertexGalV` nor `TempVertexLineV` is
proved. A further sufficient condition on the same compact candidate, `CoverVertexOpen η δ`
(`TempVertexOpenV` at `v`: elements of `[Δ_X^Θ, Δ_X^Θ]` near `1` are `⁅p, δ̄⁆`, `p ∈ vertexGal η`),
implies the chain input `TempCommRelClosedV` (weaker than the old input bundle, not weaker than
`ThetaCommTempV`: `tempCommRelClosedV_iff`); it needs neither (i) nor (ii) below.

## What is not proved, and the status of `TempVertexGalV`

(i) and (ii) are the whole coordinate content; nothing here proves them. `TempVertexGalV` is a
**named statement without a published source** (it is not a debt of the Phase I chain: the
consumers still take the weaker `TempVertexLineV`; it has a `scripts/debts.txt` line because
`tempVertexLineV_of_gal` takes it as a hypothesis). It is **stronger** than `TempVertexLineV`
(it fixes `P`). Why expected true, for `V'` over the Gauss point `|u| = 1` (residue of `u`
transcendental) of the Tate coordinate `u` on `𝔾_m ⊇` the uniformisation of `X̲_v` (such `V'`
exist by Chevalley extension; their existence is not formalised): by the Tate uniformisation,
`Δ_X^{ab}` is the Tate module, an extension of `Ẑ` (graph direction) by the line `Ẑ(1)`
(`T(𝔾_m)`); `Δ^tp_Y̲` and the geometric decomposition group of `V'` both map into that line
modulo `[Δ_X, Δ_X]`, and the decomposition group fills it (the residue extensions
`k(ū^{1/n}) / k(ū)` have degree `n`); in the class-`2` group `Δ_X^Θ` the commutator pairing
vanishes on the line (bilinear and alternating on `ℤ`-multiples, continuous by Nikolov–Segal), so
(i) holds, and (ii) holds as both images fill the line modulo the centre. None of this is in the
stack: the Tate uniformisation of `Δ_X^{ab}` (and `Δ_X^{ab} ≅ Ẑ(1)²` at all) is not formalised,
nor is the Kummer-theoretic computation at the Gauss point. **Possibly false as formalised**
(model caveat for tfg's `Π^tp` and for continuous-kummer-theory's Galois model of `Δ_X`; and
(ii) is expected to fail (not proved) for `V'` whose geometric decomposition group is small,
which is why the statement is existential in `V'`).

**Inputs actually used.** `vertexGal η` depends on `V'` only through `geomDecomp O V'` (the
geometric decomposition group of `V'` inside `H`) and on `η` only through `transportPi η ∈ Π_X̲`;
nothing else about `Π^tp`, the Θ-data or the Tate data enters its definition. Compactness uses
only that `H` is closed in the profinite `Gal(Ω/K₀)`.
-/

open CategoryTheory TemperedFundamentalGroups TemperedFundamentalGroups.Kummer Pi1.Orbifold
  AffOrbicurve KummerTheory KummerTheory.Curve

noncomputable section

universe u

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip

/-! ### Decomposition groups in the Krull topology -/

section Krull

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} [IsGalois (K₀ k t) Ω]

/-- **`{σ | σ x ∈ s}` is clopen** in `Gal(Ω/K₀)` (proved): it is a union of cosets of the open
stabilizer of `x`, and so is its complement `{σ | σ x ∈ sᶜ}`. -/
theorem isClopen_setOf_apply_mem (x : Ω) (s : Set Ω) :
    IsClopen {σ : Ω ≃ₐ[K₀ k t] Ω | σ x ∈ s} := by
  have ho : ∀ s : Set Ω, IsOpen {σ : Ω ≃ₐ[K₀ k t] Ω | σ x ∈ s} := by
    intro s
    rw [isOpen_iff_forall_mem_open]
    intro σ hσ
    refine ⟨(fun τ => σ⁻¹ * τ) ⁻¹' (MulAction.stabilizer (Ω ≃ₐ[K₀ k t] Ω) x : Set _), ?_,
      (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const.mul continuous_id), ?_⟩
    · intro τ hτ
      simp only [Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
        AlgEquiv.smul_def, AlgEquiv.mul_apply] at hτ
      change τ x ∈ s
      have h2 : τ x = σ x := by
        have := congrArg σ hτ
        rwa [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply] at this
      rw [h2]
      exact hσ
    · simp
  refine ⟨?_, ho s⟩
  rw [← isOpen_compl_iff]
  exact ho sᶜ

/-- **The decomposition group of `V'` in `Gal(Ω/K₀)`**: the `σ` with `σ(V') = V'` (the same
carrier as tfg's `decompositionGroup`, in the ambient Galois group). -/
def decompGal (V' : ValuationSubring Ω) : Subgroup (Ω ≃ₐ[K₀ k t] Ω) where
  carrier := {σ | ∀ x, σ x ∈ V' ↔ x ∈ V'}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ x => by
    rw [AlgEquiv.mul_apply, hσ, hτ]
  inv_mem' := fun {σ} hσ x => by
    rw [← hσ]
    change σ (σ.symm x) ∈ V' ↔ x ∈ V'
    rw [AlgEquiv.apply_symm_apply]

/-- **`decompGal V'` is closed** (proved; `isClopen_setOf_apply_mem`). -/
theorem isClosed_decompGal (V' : ValuationSubring Ω) :
    IsClosed (decompGal (k := k) (t := t) V' : Set (Ω ≃ₐ[K₀ k t] Ω)) := by
  have h : (decompGal (k := k) (t := t) V' : Set (Ω ≃ₐ[K₀ k t] Ω)) =
      ⋂ x : Ω, {σ | σ x ∈ V' ↔ x ∈ V'} := by
    ext σ
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    rfl
  rw [h]
  refine isClosed_iInter fun x => ?_
  by_cases hx : x ∈ V'
  · have : {σ : Ω ≃ₐ[K₀ k t] Ω | σ x ∈ V' ↔ x ∈ V'} = {σ | σ x ∈ (V' : Set Ω)} := by
      ext σ
      simp [hx]
    rw [this]
    exact (isClopen_setOf_apply_mem x _).isClosed
  · have : {σ : Ω ≃ₐ[K₀ k t] Ω | σ x ∈ V' ↔ x ∈ V'} = {σ | σ x ∈ (V' : Set Ω)ᶜ} := by
      ext σ
      simp [hx]
    rw [this]
    exact (isClopen_setOf_apply_mem x _).isClosed

end Krull

/-! ### The geometric decomposition group of a base point, inside `H` -/

section Geom

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (D : GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]

/-- The elements of `Gal(Ω/K₀)` fixing the coordinate ring `R` pointwise. -/
def fixRGal : Subgroup (Ω ≃ₐ[K₀ k t] Ω) :=
  ⨅ r : D.R, MulAction.stabilizer (Ω ≃ₐ[K₀ k t] Ω) (algebraMap D.R Ω r)

omit [CharZero k] [IsAlgClosed Ω] in
theorem isClosed_fixRGal : IsClosed (fixRGal D : Set (Ω ≃ₐ[K₀ k t] Ω)) := by
  rw [fixRGal, Subgroup.coe_iInf]
  exact isClosed_iInter fun r =>
    Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral _)

/-- **The geometric decomposition group of `V'` inside `H`**: `h ∈ H` fixing `R`, preserving
`V'`, with trivial image in `G_k`. -/
def geomDecomp (V' : ValuationSubring Ω) : Subgroup D.H :=
  ((fixRGal D ⊓ decompGal V').comap D.H.subtype) ⊓ (hToGk D).ker

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `H` (a subgroup of a Galois group) is slow to synthesize
theorem isClosed_geomDecomp (V' : ValuationSubring Ω) :
    IsClosed (geomDecomp D V' : Set D.H) := by
  have h1 : IsClosed (((fixRGal D ⊓ decompGal V').comap D.H.subtype : Subgroup D.H) : Set D.H) :=
    ((isClosed_fixRGal D).inter (isClosed_decompGal V')).preimage continuous_subtype_val
  have h2 : IsClosed (((hToGk D).ker : Subgroup D.H) : Set D.H) :=
    (isClosed_singleton (x := (1 : Gk k Ω))).preimage (continuous_hToGk D)
  exact h1.inter h2

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `H` (a subgroup of a Galois group) is slow to synthesize
/-- **The geometric decomposition group is compact** (proved: closed in the compact `H`). -/
theorem compactSpace_geomDecomp (V' : ValuationSubring Ω) : CompactSpace (geomDecomp D V') := by
  haveI : CompactSpace D.H := GaloisPi1.compactSpace_of_isClosed _ D.isClosed_H
  exact isCompact_iff_compactSpace.1 (isClosed_geomDecomp D V').isCompact

end Geom

/-! ### The moved vertex candidate in `Δ_X^Θ` -/

section Vertex

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  {D₁ D₂ : GaloisData k t} [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  (hH : D₁.H ≤ D₂.H) (hHL : D₁.HL ≤ D₂.HL) (O : ValuationSubring k)
  {V : ValuationSubring Ω} (hV : V.comap (algebraMap k Ω) = O)
  {V' : ValuationSubring Ω} (hV' : V'.comap (algebraMap k Ω) = O)
  (η : tempFibre O D₁.R D₁.A V hV ≅ tempFibre O D₁.R D₁.A V' hV')

set_option synthInstance.maxHeartbeats 400000 in
-- `DivisionMonoid (Pi D₁)` is slow to find
/-- `h ↦ c⁻¹ · h · c ∈ Δ_X̲` (`c = transportPi η`) on the geometric decomposition group. -/
def vertexDelta : geomDecomp D₁ V' →* deltaPi D₁ :=
  (((MulAut.conj (transportPi D₁ O V hV V' hV' η)⁻¹).toMonoidHom).comp
    ((QuotientGroup.mk' _).comp (geomDecomp D₁ V').subtype)).codRestrict (deltaPi D₁) fun h => by
    change piToGk D₁ ((transportPi D₁ O V hV V' hV' η)⁻¹ * (h : Pi D₁) *
      (transportPi D₁ O V hV V' hV' η)⁻¹⁻¹) = 1
    rw [map_mul, map_mul, piToGk_mk, h.2.2, mul_one, map_inv, inv_inv, inv_mul_cancel]

/-- **`vertexHom η : geomDecomp →* Δ_X^Θ`**: `Δ_X̲ → Δ_X ↠ Δ_X^Θ` after `vertexDelta`. -/
def vertexHom : geomDecomp D₁ V' →* deltaTheta D₂ :=
  (toDeltaTheta D₂).comp ((coverDeltaMap hH hHL).comp (vertexDelta O hV hV' η))

set_option synthInstance.maxHeartbeats 400000 in
-- the topologies of `H`, `Π` and `Δ_X^Θ` are slow to synthesize
theorem continuous_vertexHom : Continuous (vertexHom hH hHL O hV hV' η) := by
  have h1 : Continuous fun h : geomDecomp D₁ V' => ((h : D₁.H) : Pi D₁) :=
    QuotientGroup.continuous_mk.comp continuous_subtype_val
  have h2 : Continuous fun h : geomDecomp D₁ V' => (vertexDelta O hV hV' η h : Pi D₁) := by
    change Continuous fun h : geomDecomp D₁ V' => (transportPi D₁ O V hV V' hV' η)⁻¹ *
      ((h : D₁.H) : Pi D₁) * (transportPi D₁ O V hV V' hV' η)⁻¹⁻¹
    exact (continuous_const.mul h1).mul continuous_const
  exact QuotientGroup.continuous_mk.comp
    ((continuous_coverDeltaMap hH hHL).comp (h2.subtype_mk _))

/-- **The moved vertex candidate** `vertexGal η ⊆ Δ_X^Θ`: the image of the geometric
decomposition group of `V'`, moved to `V` along `η`. -/
def vertexGal : Subgroup (deltaTheta D₂) := (vertexHom hH hHL O hV hV' η).range

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` is slow to synthesize
/-- **`vertexGal η` is compact** (proved: continuous image of the compact `geomDecomp`). -/
theorem isCompact_vertexGal : IsCompact (vertexGal hH hHL O hV hV' η : Set (deltaTheta D₂)) := by
  haveI := compactSpace_geomDecomp D₁ V'
  rw [vertexGal, MonoidHom.coe_range]
  exact isCompact_range (continuous_vertexHom hH hHL O hV hV' η)

/-- The `R`-automorphism of `Ω` underlying an element of `geomDecomp`. -/
def geomDecompAut (h : geomDecomp D₁ V') : Ω ≃ₐ[D₁.R] Ω :=
  AlgEquiv.ofRingEquiv (f := ((h : D₁.H) : Ω ≃ₐ[K₀ k t] Ω).toRingEquiv) fun r => by
    have := (Subgroup.mem_iInf.1 (h.2.1.1)) r
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
    exact this

omit [IsGalois (K₀ k t) Ω] in
theorem geomDecompAut_mem (h : geomDecomp D₁ V') :
    geomDecompAut h ∈ decompositionGroup D₁.R V' := fun x => h.2.1.2 x

theorem galoisToH_geomDecompAut (h : geomDecomp D₁ V') :
    galoisToH (D := D₁) (geomDecompAut h) = (h : D₁.H) :=
  Subtype.ext (AlgEquiv.ext fun _ => rfl)

set_option maxHeartbeats 800000 in
-- unifying `tempToDeltaTheta` of the moved element with `vertexHom` is slow
set_option synthInstance.maxHeartbeats 400000 in
-- `DivisionMonoid (Pi D₁)` is slow to find
/-- **Every element of `vertexGal η` is the image of a moved Galois element** (proved). For
`h ∈ geomDecomp`, the moved Galois element `b = (conjEquiv η).symm (galoisToTempered σ_h)` is
geometric at `V` (`augT b = 1`), lies in `Ker χ_T` for every Tate data `T` (`hY`), and its image
in `Δ_X^Θ` is `vertexHom η h`. -/
theorem exists_vertexHom_eq [IsReduced D₁.R] [Subsingleton D₁.A] (h : geomDecomp D₁ V') :
    ∃ b : (augT D₁ O V hV).ker,
      (∀ T : TateObject.Data O D₁.R,
        (b : TempPi D₁ O V hV) ∈ (TateObject.character (A := D₁.A) T V hV).ker) ∧
      tempToDeltaTheta hH hHL O V hV b = vertexHom hH hHL O hV hV' η h := by
  set b0 := (FibreIso.conjEquiv η).symm
    (galoisToTempered O D₁.R D₁.A hV' ⟨geomDecompAut h, geomDecompAut_mem h⟩) with hb0
  have hpi : tempToPi D₁ O V hV b0 = (transportPi D₁ O V hV V' hV' η)⁻¹ * ((h : D₁.H) : Pi D₁) *
      transportPi D₁ O V hV V' hV' η := by
    rw [hb0, tempToPi_conjEquiv_symm, tempToPi_galoisToTempered]
    change _ * ((galoisToH (D := D₁) (geomDecompAut h) : D₁.H) : Pi D₁) * _ = _
    rw [galoisToH_geomDecompAut]
  have haug : augT D₁ O V hV b0 = 1 := by
    change piToGk D₁ (tempToPi D₁ O V hV b0) = 1
    rw [hpi, map_mul, map_mul, piToGk_mk, h.2.2, mul_one, map_inv, inv_mul_cancel]
  refine ⟨⟨b0, haug⟩, fun T => ?_, ?_⟩
  · rw [MonoidHom.mem_ker]
    change TateObject.character (A := D₁.A) T V hV ((FibreIso.conjEquiv η).symm _) = 1
    rw [character_conjEquiv_symm]
    exact character_galoisToTempered hV' T _
  · change toDeltaTheta D₂ (coverDeltaMap hH hHL (tempToDelta O V hV ⟨b0, haug⟩)) =
      toDeltaTheta D₂ (coverDeltaMap hH hHL (vertexDelta O hV hV' η h))
    congr 2
    apply Subtype.ext
    change tempToPi D₁ O V hV b0 = (transportPi D₁ O V hV V' hV' η)⁻¹ * ((h : D₁.H) : Pi D₁) *
      (transportPi D₁ O V hV V' hV' η)⁻¹⁻¹
    rw [hpi]
    exact congrArg (fun c => (transportPi D₁ O V hV V' hV' η)⁻¹ * ((h : D₁.H) : Pi D₁) * c)
      (inv_inv _).symm

/-- **`vertexGal η` lies in the image `T` of `Δ^tp_X̲`** (proved; `exists_vertexHom_eq`). -/
theorem vertexGal_le_range [IsReduced D₁.R] [Subsingleton D₁.A] :
    vertexGal hH hHL O hV hV' η ≤ (tempToDeltaTheta hH hHL O V hV).range := by
  rintro _ ⟨h, rfl⟩
  obtain ⟨b, -, hb⟩ := exists_vertexHom_eq hH hHL O hV hV' η h
  exact ⟨b, hb⟩

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` is slow to synthesize
/-- **The statement `CoverVertexGal η T`** (a `Prop` definition, not proved here): the moved
vertex candidate `vertexGal η` is commutative, and the image of every `b ∈ Δ^tp_X̲ ∩ Ker χ_T`
lies in `vertexGal η · Z(Δ_X^Θ)`. -/
def CoverVertexGal [Subsingleton D₁.A] (T : TateObject.Data O D₁.R) : Prop :=
  (∀ x ∈ vertexGal hH hHL O hV hV' η, ∀ y ∈ vertexGal hH hHL O hV hV' η, x * y = y * x) ∧
    ∀ b : (augT D₁ O V hV).ker,
      (b : TempPi D₁ O V hV) ∈ (TateObject.character (A := D₁.A) T V hV).ker →
      ∃ p ∈ vertexGal hH hHL O hV hV' η, ∃ z ∈ Subgroup.center (deltaTheta D₂),
        tempToDeltaTheta hH hHL O V hV b = p * z

/-- **`CoverVertexLine (Ker χ_T)` from `CoverVertexGal η T`** (proved: `P = vertexGal η`, compact
by `isCompact_vertexGal`, inside `T` by `vertexGal_le_range`). -/
theorem coverVertexLine_of_vertexGal [IsReduced D₁.R] [Subsingleton D₁.A]
    (T : TateObject.Data O D₁.R) (h : CoverVertexGal hH hHL O hV hV' η T) :
    CoverVertexLine hH hHL O V hV (TateObject.character (A := D₁.A) T V hV).ker :=
  ⟨vertexGal hH hHL O hV hV' η, isCompact_vertexGal hH hHL O hV hV' η, h.1,
    vertexGal_le_range hH hHL O hV hV' η, h.2⟩

end Vertex

/-! ### At `v ∈ V^bad` -/

section Genuine

open NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-- **Named statement `TempVertexGalV`** (NO published source; expected true, POSSIBLY FALSE as
formalised; a sufficient condition for `TempVertexLineV`, not a debt of the Phase I chain): for
some base point `V'` of `Ω_v` over `O_v` and change of base point `η : F_{Vv} ≅ F_{V'}`, the
moved geometric decomposition group `vertexGal η ⊆ Δ_X^Θ` of `V'` is commutative and contains,
modulo the centre, the image of `Δ^tp_Y̲ = Δ^tp_X̲ ∩ Ker χ_v` (`CoverVertexGal` for the Tate data
`tateDataV hv` of `X̲_v`). Why expected true (for `V'` over the Gauss point of the Tate
coordinate), and what is missing: module docstring. -/
def TempVertexGalV (hv : v ∈ D.VBad) : Prop :=
  ∃ (V' : ValuationSubring (OmV D v))
    (hV' : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v))
    (η : tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A (Vv D v)
      (Vv_comap D v) ≅ tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A V'
        hV'),
    CoverVertexGal (DGv_H_le (D := D) (v := v)) DGv_HL_le (canonicalValuationSubring (Kv D v))
      (Vv_comap D v) hV' η (tateDataV hv)

/-- **`TempVertexLineV` from `TempVertexGalV`** (proved; `coverVertexLine_of_vertexGal`, with
`piYTemp hv = Ker χ_v` by definition). A reduction to a stronger unpublished statement about a
specific compact subgroup; not a proof of `TempVertexLineV`. -/
theorem tempVertexLineV_of_gal {hv : v ∈ D.VBad} (h : TempVertexGalV hv) : TempVertexLineV hv := by
  haveI : IsDomain (DGv D v).R :=
    inferInstanceAs (IsDomain (Iut.Anabelian.Genuine.galoisData _ _ _ false).R)
  haveI : Subsingleton (DGv D v).A := Iut.EtaleTheta.subsingleton_A_of_le _ (DGv_HL D v).ge
  obtain ⟨V', hV', η, h⟩ := h
  exact coverVertexLine_of_vertexGal _ _ _ _ _ η _ h

end Genuine

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
