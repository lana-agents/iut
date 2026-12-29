/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.ThetaCoverGen

/-!
# `CoverCommTemp` from density, closedness of `[[Δ, Δ], Δ]` and a compact vertex line (WP-TCT)

`CoverCommTemp` (`Env/ThetaCoverGen.lean`) asks that `l·Δ_Θ = [Δ_X̲^Θ, Δ_X̲^Θ] ⊆ Δ_X^Θ` lie in the
image of the commutator subgroup of the geometric tempered group `Δ^tp_X̲`. This file proves it
(`coverCommTemp_of_top`) from three hypotheses, by a **topological** argument that does not use
the Weil pairing or any coordinates on `Δ_X^{ab}`:

* **density** (`DenseRange (tempToDelta O V hV)`): the image of `Δ^tp_X̲` in the profinite `Δ_X̲`
  is dense. ([SemiAnbd] §6, references/semianbd.txt l.3440–3446, writes `Δ_X = (Δ^temp_X)^∧`, the
  profinite completion of the geometric tempered group, citing [André] §4; a group is dense in
  its profinite completion.)
* **closedness** (`IsClosed (thetaKernel (deltaPi D₂))`): `[[Δ_X, Δ_X], Δ_X]` is closed in `Δ_X`,
  so that `Δ_X^Θ` (with the quotient topology) is Hausdorff. `isClosed_thetaKernel_of` derives it
  from the statement `NikolovSegalLCSClosed` (Nikolov–Segal: the lower central series of a
  finitely generated profinite group is closed; see its docstring) and the topological finite
  generation of `Δ_X`.
* **a compact vertex line** (`CoverVertexLine PY`): a compact commutative subgroup `P` of the
  image `T` of `Δ^tp_X̲` in `Δ_X^Θ` such that the image of `Δ^tp_X̲ ∩ PY` lies in `P · Z(Δ_X^Θ)`;
  together with a geometric `δ` with `χ(δ) = 1` for `PY = Ker χ`.

The argument (all proved here, `commutator_le_of_subset_closure`,
`isClosed_map_commutator_of_vertexLine`): `Δ_X^Θ` has class `2`, every element of `Δ^tp_X̲` is
`δ^m · b` with `b ∈ Ker χ`, so the image `C` of `[Δ^tp_X̲, Δ^tp_X̲]` equals `{⁅p, δ̄⁆ | p ∈ P}`,
the image of the compact `P` under the continuous homomorphism `p ↦ ⁅p, δ̄⁆`; hence `C` is compact,
hence closed in the Hausdorff `Δ_X^Θ`. The commutator map `Δ_X^Θ × Δ_X^Θ → Δ_X^Θ` is continuous
and `T` is dense in `Δ_X̲^Θ` (image of the density under the continuous `Δ_X̲ → Δ_X^Θ`), so
`⁅Δ_X̲^Θ, Δ_X̲^Θ⁆ ⊆ closure C = C`.

Everything here is generic (any cover of Galois data `D₁ → D₂` over a field of characteristic
`0`, any base point `V`); no statement is about the Θ-data. The hypotheses are `Prop` arguments of
the theorems; which of them is published, and in which form, is discussed at their instances at
`X̲_v → X_v` (`MonoTheta/ThetaCommTempV.lean`).
-/

open scoped commutatorElement

open AffOrbicurve Pi1.Orbifold KummerTheory KummerTheory.Curve TemperedFundamentalGroups
  TemperedFundamentalGroups.Kummer

noncomputable section

universe u

namespace Iut.EtaleTheta.Env

/-! ### Abstract topological group theory -/

section Top

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]

/-- **Commutators of a closure** (proved; general topology): if `L ⊆ closure S` and all
commutators of elements of `S` lie in a closed subgroup `C`, then `⁅L, L⁆ ≤ C` (the commutator map
`Q × Q → Q` is continuous). No Hausdorff hypothesis. -/
theorem commutator_le_of_subset_closure {L C : Subgroup Q} {S : Set Q}
    (hL : (L : Set Q) ⊆ closure S) (hC : IsClosed (C : Set Q))
    (hS : ∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ ∈ C) : ⁅L, L⁆ ≤ C := by
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have hcont : Continuous fun p : Q × Q => ⁅p.1, p.2⁆ := by
    simp only [commutatorElement_def]
    fun_prop
  have hsub : S ×ˢ S ⊆ (fun p : Q × Q => ⁅p.1, p.2⁆) ⁻¹' (C : Set Q) :=
    fun p hp => hS _ hp.1 _ hp.2
  have h := closure_minimal hsub (hC.preimage hcont)
  rw [closure_prod_eq] at h
  exact h (Set.mk_mem_prod (hL ha) (hL hb))

omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
/-- In a group of class `2`, central factors do not change a commutator. -/
theorem _root_.Iut.EtaleTheta.IsClassTwo.commutatorElement_mul_center_right (hQ : IsClassTwo Q)
    (x y : Q) {z : Q} (hz : z ∈ Subgroup.center Q) : ⁅x, y * z⁆ = ⁅x, y⁆ := by
  rw [hQ.commutatorElement_mul_right,
    commutatorElement_eq_one_iff_mul_comm.2 (Subgroup.mem_center_iff.1 hz x), mul_one]

omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
/-- In a group of class `2`, central factors do not change a commutator. -/
theorem _root_.Iut.EtaleTheta.IsClassTwo.commutatorElement_mul_center_left (hQ : IsClassTwo Q)
    (x y : Q) {z : Q} (hz : z ∈ Subgroup.center Q) : ⁅x * z, y⁆ = ⁅x, y⁆ := by
  rw [← commutatorElement_inv, hQ.commutatorElement_mul_center_right _ _ hz, commutatorElement_inv]

omit [TopologicalSpace Q] [IsTopologicalGroup Q] in
/-- In a group of class `2`, `x ↦ ⁅d, x⁆` is a homomorphism. -/
def commRightMonoidHom (hQ : IsClassTwo Q) (d : Q) : Q →* Q where
  toFun x := ⁅d, x⁆
  map_one' := commutatorElement_one_right d
  map_mul' x y := hQ.commutatorElement_mul_right d x y

/-- **The image of `[G, G]` is closed, from a compact vertex line** (proved; class `2` and
compactness). Let `Q` be a Hausdorff topological group of class `2`, `θ : G →* Q`, `δ ∈ G` with
every element of `G` of the form `δ^m · b`, `b ∈ Y`, and `P ≤ θ(G)` a compact commutative
subgroup with `θ(Y) ⊆ P · Z(Q)`. Then `θ([G, G]) = {⁅p, θ δ⁆ | p ∈ P}`, the image of `P` under
the continuous homomorphism `p ↦ ⁅p, θ δ⁆`; it is compact, hence closed. -/
theorem isClosed_map_commutator_of_vertexLine [T2Space Q] {G : Type*} [Group G] (θ : G →* Q)
    (hQ : IsClassTwo Q) (P : Subgroup Q) (hPc : IsCompact (P : Set Q))
    (hPcomm : ∀ x ∈ P, ∀ y ∈ P, x * y = y * x) (hPT : P ≤ θ.range) (Y : Subgroup G) (δ : G)
    (hgen : ∀ γ : G, ∃ m : ℤ, ∃ b ∈ Y, γ = δ ^ m * b)
    (hY : ∀ b ∈ Y, ∃ p ∈ P, ∃ z ∈ Subgroup.center Q, θ b = p * z) :
    IsClosed ((commutator G).map θ : Set Q) := by
  let φ : P →* Q :=
    { toFun := fun p => ⁅(p : Q), θ δ⁆
      map_one' := IsClassTwo.commutatorElement_one_left _
      map_mul' := fun p q => hQ.commutatorElement_mul_left _ _ _ }
  have hφ : ∀ p : P, φ p = ⁅(p : Q), θ δ⁆ := fun _ => rfl
  -- `⁅θ a, θ b⁆ ∈ φ(P)` for `b ∈ Y`
  have hmem : ∀ (a b : G), b ∈ Y → ⁅θ a, θ b⁆ ∈ φ.range := by
    intro a b hb
    obtain ⟨p, hp, z, hz, hb'⟩ := hY b hb
    obtain ⟨m, b', hb'Y, rfl⟩ := hgen a
    obtain ⟨p', hp', z', hz', hb''⟩ := hY b' hb'Y
    rw [hb', hQ.commutatorElement_mul_center_right _ _ hz, map_mul, hb'', ← mul_assoc,
      hQ.commutatorElement_mul_center_left _ _ hz', hQ.commutatorElement_mul_left,
      commutatorElement_eq_one_iff_mul_comm.2 (hPcomm p' hp' p hp), mul_one,
      ← commutatorElement_inv, map_zpow]
    have h1 : ⁅(p : Q), θ δ ^ m⁆ = (φ ⟨p, hp⟩) ^ m := by
      rw [hφ]
      exact map_zpow (commRightMonoidHom hQ p) (θ δ) m
    rw [h1]
    have hr : φ ⟨p, hp⟩ ∈ φ.range := ⟨⟨p, hp⟩, rfl⟩
    exact inv_mem (zpow_mem hr m)
  have heq : (commutator G).map θ = φ.range := by
    refine le_antisymm ((map_commutator_le_closure_of_isClassTwo θ hQ Y δ hgen).trans
      ((Subgroup.closure_le _).2 ?_)) ?_
    · rintro _ ⟨a, b, hb, rfl⟩
      exact hmem a b hb
    · rintro _ ⟨⟨p, hp⟩, rfl⟩
      obtain ⟨g, hg⟩ := hPT hp
      change ⁅p, θ δ⁆ ∈ _
      rw [← hg, ← map_commutatorElement]
      exact Subgroup.mem_map_of_mem _ (commutatorElement_mem_commutator g δ)
  rw [heq, MonoidHom.coe_range]
  haveI : CompactSpace P := isCompact_iff_compactSpace.1 hPc
  refine (isCompact_range ?_).isClosed
  change Continuous fun p : P => ⁅(p : Q), θ δ⁆
  simp only [commutatorElement_def]
  fun_prop

end Top

/-! ### Closedness of `[[Δ, Δ], Δ]` (Nikolov–Segal) -/

/-- **The statement `NikolovSegalLCSClosed`** (a `Prop` definition; a named published theorem,
used only as an explicit hypothesis): in a topologically finitely generated profinite group `G`
(compact, Hausdorff, totally disconnected topological group with a finite subset generating a
dense subgroup), every term `γ_{n+1}(G) = lowerCentralSeries G n` of the lower central series
(abstract commutator subgroups) is closed. Source: N. Nikolov, D. Segal, *On finitely generated
profinite groups, I: strong completeness and uniform bounds*, Ann. of Math. (2) **165** (2007),
171–238 (arXiv:math/0604399); the abstract states: "this implies that in every finitely
generated profinite group, each term of the lower central series is closed". The paper is not
in references/; the statement is checked against the arXiv abstract only, the theorem number in
the body is not checked. -/
def NikolovSegalLCSClosed : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G],
    (∃ s : Finset G, Dense (Subgroup.closure (s : Set G) : Set G)) →
    ∀ n : ℕ, IsClosed ((⊤ : Subgroup G).lowerCentralSeries n : Set G)

/-- **`[[G, G], G]` is closed** (proved from `NikolovSegalLCSClosed`: it is the term
`γ_3(G) = lowerCentralSeries G 2`). -/
theorem isClosed_thetaKernel_of (hNS : NikolovSegalLCSClosed.{u}) {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G]
    (hfg : ∃ s : Finset G, Dense (Subgroup.closure (s : Set G) : Set G)) :
    IsClosed (thetaKernel G : Set G) := by
  have h : thetaKernel G = (⊤ : Subgroup G).lowerCentralSeries 2 := by
    rw [thetaKernel, Subgroup.lowerCentralSeries_succ, Subgroup.top_lowerCentralSeries_one]
  rw [h]
  exact hNS G hfg 2

section Profinite

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (D : GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_U ⊆ Π_U` (a quotient group) is slow to synthesize
/-- **`[[Δ_U, Δ_U], Δ_U]` is closed in `Δ_U`** (proved from `NikolovSegalLCSClosed` and the
topological finite generation `hfg` of `Δ_U`). `Δ_U = Ker(Π_U ↠ G_k)` is a closed subgroup of
the profinite `Π_U = H ⧸ ⟨⟨S⟩⟩` (`H` closed, `⟨⟨S⟩⟩` closed), hence profinite. -/
theorem isClosed_thetaKernel_deltaPi (hNS : NikolovSegalLCSClosed.{u})
    (hfg : ∃ s : Finset (deltaPi D),
      Dense (Subgroup.closure (s : Set (deltaPi D)) : Set (deltaPi D))) :
    IsClosed (thetaKernel (deltaPi D) : Set (deltaPi D)) := by
  haveI : CompactSpace D.H := GaloisPi1.compactSpace_of_isClosed _ D.isClosed_H
  haveI : IsClosed (GaloisPi1.kernel D.H D.S : Set D.H) := GaloisPi1.isClosed_kernel _ _
  haveI : TotallyDisconnectedSpace (Pi D) :=
    QuotientGroup.totallyDisconnectedSpace_of_isClosed _ (GaloisPi1.isClosed_kernel _ _)
  have hcl : IsClosed (deltaPi D : Set (Pi D)) :=
    (isClosed_singleton (x := (1 : Gk k Ω))).preimage (continuous_piToGk D)
  haveI : CompactSpace (deltaPi D) := isCompact_iff_compactSpace.1 hcl.isCompact
  exact isClosed_thetaKernel_of hNS hfg

end Profinite

/-! ### `CoverCommTemp` from the three topological inputs -/

section Cover

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  {D₁ D₂ : GaloisData k t} [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  (hH : D₁.H ≤ D₂.H) (hHL : D₁.HL ≤ D₂.HL)
  (O : ValuationSubring k) (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X^Θ` (a quotient of a subgroup of a quotient group) is slow to synthesize
/-- **The statement `CoverVertexLine PY`** (a `Prop` definition, not proved here): there is a
compact commutative subgroup `P` of `Δ_X^Θ` (quotient topology), contained in the image `T` of
the geometric tempered group `Δ^tp_X̲`, such that the image of every `b ∈ Δ^tp_X̲ ∩ PY` lies in
`P · Z(Δ_X^Θ)`. For `PY = Π^tp_Y̲` the intended `P` is the image of a vertex group (profinite, the
fundamental group of a component of the special fibre) of `Δ^tp_Y̲`: `Δ^tp_Y̲` has trivial graph
coordinate, so modulo the centre its image is the profinite `Ẑ(1)`-line of the Tate
uniformisation, which the image of one vertex group already fills. Not published in this form.
Since tfg's model has no vertex groups, WP-VLINE (`MonoTheta/TempVertexGal.lean`) uses for `P` the image of a
geometric decomposition group of a base point moved along a change of base point (`vertexGal`;
compact and inside `T`, proved); its commutativity and the covering condition are not proved. -/
def CoverVertexLine (PY : Subgroup (TempPi D₁ O V hV)) : Prop :=
  ∃ P : Subgroup (deltaTheta D₂), IsCompact (P : Set (deltaTheta D₂)) ∧
    (∀ x ∈ P, ∀ y ∈ P, x * y = y * x) ∧ P ≤ (tempToDeltaTheta hH hHL O V hV).range ∧
    ∀ b : (augT D₁ O V hV).ker, (b : TempPi D₁ O V hV) ∈ PY →
      ∃ p ∈ P, ∃ z ∈ Subgroup.center (deltaTheta D₂), tempToDeltaTheta hH hHL O V hV b = p * z

/-- `Δ_X̲ → Δ_X` is continuous. -/
theorem continuous_coverDeltaMap : Continuous (coverDeltaMap hH hHL) :=
  ((continuous_coverPiMap hH hHL).comp continuous_subtype_val).subtype_mk _

set_option synthInstance.maxHeartbeats 400000 in
-- the topology of `Δ_X ⊆ Π_X` (a quotient group) is slow to synthesize
/-- **`CoverCommTemp` from density, closedness and a compact vertex line** (proved; topology and
group theory only). Inputs: the image of `Δ^tp_X̲` in `Δ_X̲` is dense (`hdense`);
`[[Δ_X, Δ_X], Δ_X]` is closed in `Δ_X` (`hcl`), so `Δ_X^Θ` is Hausdorff; a geometric `δ` with
`χ(δ) = 1 ∈ ℤ` (`hδ`, `hχ`); `CoverVertexLine (Ker χ)` (`hP`). See the module docstring for the
argument. -/
theorem coverCommTemp_of_top (hdense : DenseRange (tempToDelta (D₁ := D₁) O V hV))
    (hcl : IsClosed (thetaKernel (deltaPi D₂) : Set (deltaPi D₂)))
    (χ : TempPi D₁ O V hV →* Multiplicative ℤ) {δ : TempPi D₁ O V hV}
    (hδ : augT D₁ O V hV δ = 1) (hχ : χ δ = Multiplicative.ofAdd 1)
    (hP : CoverVertexLine hH hHL O V hV χ.ker) : CoverCommTemp hH hHL O V hV := by
  haveI : IsClosed (thetaKernel (deltaPi D₂) : Set (deltaPi D₂)) := hcl
  obtain ⟨P, hPc, hPcomm, hPT, hY⟩ := hP
  set θ := tempToDeltaTheta hH hHL O V hV
  have hC : IsClosed ((commutator (augT D₁ O V hV).ker).map θ : Set (deltaTheta D₂)) :=
    isClosed_map_commutator_of_vertexLine θ (thetaQuot_isClassTwo _) P hPc hPcomm hPT
      (χ.ker.comap (augT D₁ O V hV).ker.subtype) ⟨δ, hδ⟩
      (exists_zpow_mul_mem_ker (χ.comp (augT D₁ O V hV).ker.subtype) hχ)
      (fun b hb => hY b hb)
  -- the image of `Δ_X̲` lies in the closure of the image of `Δ^tp_X̲`
  have hg : Continuous ((toDeltaTheta D₂).comp (coverDeltaMap hH hHL)) :=
    QuotientGroup.continuous_mk.comp (continuous_coverDeltaMap hH hHL)
  have hL : (coverDeltaTheta hH hHL : Set (deltaTheta D₂)) ⊆ closure (Set.range θ) := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ closure (Set.range (tempToDelta (D₁ := D₁) O V hV)) :=
      hdense.closure_eq ▸ Set.mem_univ x
    refine (map_mem_closure hg hx fun y hy => ?_)
    obtain ⟨a, rfl⟩ := hy
    exact ⟨a, rfl⟩
  refine commutator_le_of_subset_closure hL hC ?_
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← map_commutatorElement]
  exact Subgroup.mem_map_of_mem _ (commutatorElement_mem_commutator a b)

end Cover

end Iut.EtaleTheta.Env
