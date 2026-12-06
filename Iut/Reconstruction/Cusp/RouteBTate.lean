/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Cusp.RouteBLevel
import TemperedFundamentalGroups.SemistableReduction.TateLineDatum

/-!
# Route B, step 7: the level statements from Galois Tate covers (D1 ⇒ D3)

`RouteBLevel.exists_level_generators` and `RouteBLevel.isCyclic_level` take, at each finite level
`N`, a datum `D : P1Three.Datum O θ a` of a tame cover of `ℙ¹_k ∖ {0, 1, ā}` with a faithful
action of a finite group `G`, `D.Sp.C1` connected of rank `|G|`, `|G|` invertible in `k`. Here
these inputs are supplied by D1 (tfg `TateS6.vertexDatum`): for a tame Galois Tate cover
`C : TateS6.Cov …` (`[L : K] ∣ e`, `e` invertible in `k`) and a component `𝔓` of its special
fibre over the line `ℓ`, the datum is the vertex datum of `𝔓` and `G = Γ_v = Stab(𝔓)`.

* **`RouteBTate.exists_level_generators`**, **`RouteBTate.isCyclic_level`**: the level statements
  for the vertex datum of a Tate cover;
* **`RouteBTate.IsTateLevel D I τ N`**: the Tate input at one level `N` (a Galois Tate cover,
  over a base that may depend on `N` — `[L : K] ∣ e` bounds `|Γ_v|`, so `e` must grow with the
  level — a component `𝔓`, `ρ : D_v → Γ_v(C)` onto with kernel in `N`, the branch dictionary
  `hI₀`, `hI₁`, `hIstab`); **`IsTateLevel.exists_level_generators`**, **`IsTateLevel.isCyclic`**;
* **`RouteBTate.exists_vertex_iso_of_tate_tower`**: `RouteBVertex.exists_vertex_iso_of_tower` with
  `hlev` and `hcyc` at every level from `IsTateLevel`.

The remaining inputs are explicit arguments (MR13 plan, step 7 D2): the group `Δ` with `e : Δ ≃ₜ*
Π^Σ_{1,1}` (B1), the towers `S`, `T`, the loop element `τ`, `hgen`, and `IsTateLevel` at every
level. The chart hypotheses on `O`
(`θ ϖ = 0`, `ker θ ≤ (ϖ)`, units, `(ϖ)` maximal) of `RouteBLevel` are derived from `Irreducible ϖ`
and `ker θ = (ϖ)` (`RouteBTate.θ_ϖ`, `ker_le`, `isUnit_of_θ`, `isMaximal_span`).
-/

open Polynomial
open scoped Pointwise

universe u

noncomputable section

namespace Iut.Reconstruction.RouteBTate

open SemistableReduction SemistableReduction.P1Three SemistableReduction.TateS6 TateTwoChart
  TateTwoChartNode TateGlue0 EtaleTower AdmissibleLift ProjectiveLine CurvesJacobian.Cusp
  AffOrbicurve P1ThreeLineQuotient P1ThreeCuspStab RouteBVertex RouteBLevel

section Chart

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {k : Type u}
  [Field k] {θ : O →+* k} {ϖ : O} (hϖ : Irreducible ϖ) (hker : RingHom.ker θ = Ideal.span {ϖ})

omit [IsDomain O] [IsDiscreteValuationRing O] in
include hker in
lemma θ_ϖ : θ ϖ = 0 :=
  (RingHom.mem_ker).mp (hker ▸ Ideal.subset_span rfl)

omit [IsDomain O] [IsDiscreteValuationRing O] in
include hker in
lemma ker_le : RingHom.ker θ ≤ Ideal.span {ϖ} :=
  hker.le

include hϖ hker in
lemma isUnit_of_θ (x : O) (hx : θ x ≠ 0) : IsUnit x := by
  by_contra hu
  have hm : x ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal x).mpr hu
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ, ← hker] at hm
  exact hx hm

include hϖ in
lemma isMaximal_span : (Ideal.span {ϖ}).IsMaximal := by
  rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
  exact IsLocalRing.maximalIdeal.isMaximal O

end Chart

section Level

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {k : Type u} [Field k]
  [IsAlgClosed k] {θ : O →+* k} [hθ : Fact (Function.Surjective θ)]
  {ϖ b₄ b₆ t κ ε εi : O} {m : ℕ} [NeZero m]
  (hϖ : Irreducible ϖ) (hker : RingHom.ker θ = Ideal.span {ϖ})
  {hκ : κ * (t ^ 2 - b₆) = 1} (hε : εi * ε = 1) (h3 : (3 : O) ≠ 0)
  (hE : TemperedFundamentalGroups.TateNormal.tateE (ε * ϖ ^ m) b₄ b₆ ≠ 0)
  {q e : ℕ} {Kf : Type u} [Field Kf] [Algebra (T1 (ε * ϖ ^ m) b₄ t κ) Kf]
  [IsFractionRing (T1 (ε * ϖ ^ m) b₄ t κ) Kf] [Algebra (NR b₄ b₆ ϖ m ε) Kf]
  [Algebra (RcT (ε * ϖ ^ m) b₄ t κ) Kf]
  (a : O) (ha0 : θ a ≠ 0) (ha1 : θ a ≠ 1) (he : (e : k) ≠ 0)
  [IsAdicComplete (Ideal.span {ϖ}) O]
  (K : Type u) [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]
  (Kb : Type u) [Field Kb] [IsAlgClosed Kb] [CharZero Kb] [Algebra K Kb] [Algebra O Kb]
  [IsScalarTower O K Kb] [Algebra.IsAlgebraic K Kb]
  {Ω : Type u} [Field Ω] [Algebra Kb Ω] [IsSepClosed Ω] {tΩ : Ω} [IsGalois (K₀ Kb tΩ) Ω]
  (ht : Transcendental Kb tΩ)

set_option quotPrecheck false in
/-- `P_ℓ` for the Tate data of the section. -/
local notation "𝓅" => lineP (ε * ϖ ^ m) b₄ t κ (θπ (ε := ε) (m := m) hker)

/-- The stabiliser in `Γ_v = Stab(𝔓)` of a special point `𝔪` of the vertex datum. -/
abbrev stabV (C : Cov ϖ b₄ b₆ t κ ε m hκ q e Kf) (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅]
    (𝔪 : Ideal (vertexDatum hϖ hker hε h3 hE a ha0 ha1 C he 𝔓).S0.C0) :
    Subgroup (MulAction.stabilizer (C.L ≃ₐ[Kf] C.L) 𝔓) :=
  stabG (vertexDatumAct hϖ hker hε h3 hE a ha0 ha1 C he 𝔓)
    (vertexDatumAct_one hϖ hker hε h3 hE a ha0 ha1 C he 𝔓)
    (vertexDatumAct_mul hϖ hker hε h3 hE a ha0 ha1 C he 𝔓) 𝔪

/-- A special point `𝔪` of the vertex datum over the cusp `t̄ = τ̄` of `ℙ¹ ∖ {0, 1, ā}`. -/
abbrev LiesOverV (C : Cov ϖ b₄ b₆ t κ ε m hκ q e Kf) (𝔓 : Ideal C.B₁) [𝔓.IsPrime]
    [𝔓.LiesOver 𝓅] (τc : O) (𝔪 : Ideal (vertexDatum hϖ hker hε h3 hE a ha0 ha1 C he 𝔓).S0.C0) :
    Prop :=
  haveI := isMaximal_span hϖ
  P1ThreeCuspStab.LiesOver (θ_ϖ hker) (ker_le hker) (isUnit_of_θ hϖ hker)
    (vertexDatum hϖ hker hε h3 hE a ha0 ha1 C he 𝔓) τc 𝔪

section One

variable {Δ : Type} [Group Δ] {Dv I : Subgroup Δ} {τ : Δ} {N : Subgroup Δ}

include K Kb ht in
/-- **D3 at one level from a Galois Tate cover**: `RouteBLevel.exists_level_generators` for the
vertex datum of a component `𝔓` of `C`, with `G = Γ_v = Stab(𝔓)`. -/
theorem exists_level_generators (C : Cov ϖ b₄ b₆ t κ ε m hκ q e Kf) (𝔓 : Ideal C.B₁) [𝔓.IsPrime]
    [𝔓.LiesOver 𝓅] (ρ : Dv →* MulAction.stabilizer (C.L ≃ₐ[Kf] C.L) 𝔓)
    (hρ : Function.Surjective ρ) (hρN : ∀ x : Dv, ρ x = 1 → (x : Δ) ∈ N)
    (hI₀ : ∀ 𝔪, 𝔪.IsMaximal → LiesOverV hϖ hker hε h3 hE a ha0 ha1 he C 𝔓 0 𝔪 →
      ∀ x ∈ stabV hϖ hker hε h3 hE a ha0 ha1 he C 𝔓 𝔪,
        ∃ w : Dv, ∃ d ∈ Dv, ∃ y ∈ I, (w : Δ) = d * y * d⁻¹ ∧ ρ w = x)
    (hI₁ : ∀ 𝔪, 𝔪.IsMaximal → LiesOverV hϖ hker hε h3 hE a ha0 ha1 he C 𝔓 1 𝔪 →
      ∀ x ∈ stabV hϖ hker hε h3 hE a ha0 ha1 he C 𝔓 𝔪,
        ∃ w : Dv, ∃ d ∈ Dv, ∃ y ∈ I, (w : Δ) = d * (τ * y * τ⁻¹) * d⁻¹ ∧ ρ w = x) :
    ∃ d₀ ∈ Dv, ∃ d₁ ∈ Dv, ∃ y₀ ∈ I, ∃ y₁ ∈ I,
      Dv ≤ N ⊔ Subgroup.closure {d₀ * y₀ * d₀⁻¹, (d₁ * (τ * y₁ * τ⁻¹) * d₁⁻¹)⁻¹} := by
  haveI := isMaximal_span hϖ
  letI : TopologicalSpace (MulAction.stabilizer (C.L ≃ₐ[Kf] C.L) 𝔓) := ⊥
  haveI : DiscreteTopology (MulAction.stabilizer (C.L ≃ₐ[Kf] C.L) 𝔓) := ⟨rfl⟩
  exact RouteBLevel.exists_level_generators (θ_ϖ hker) (ker_le hker) ha0 ha1
    (isUnit_of_θ hϖ hker) hϖ.ne_zero hϖ.not_isUnit K Kb
    (vertexDatumAct hϖ hker hε h3 hE a ha0 ha1 C he 𝔓)
    (vertexDatumAct_one hϖ hker hε h3 hE a ha0 ha1 C he 𝔓)
    (vertexDatumAct_mul hϖ hker hε h3 hE a ha0 ha1 C he 𝔓) ht ρ hρ
    (vertexDatumAct_faithful hϖ hker hε h3 hE a ha0 ha1 C he 𝔓)
    (vertexDatum_conn hϖ hker hε h3 hE a ha0 ha1 C he 𝔓)
    (vertexDatum_finrank hϖ hker hε h3 hE a ha0 ha1 C he 𝔓)
    (vertexDatum_card_ne_zero C he 𝔓) hρN hI₀ hI₁

omit [IsAdicComplete (Ideal.span {ϖ}) O] in
/-- **C2 at one level from a Galois Tate cover**: `RouteBLevel.isCyclic_level` for the vertex
datum of a component `𝔓` of `C`. -/
theorem isCyclic_level [N.Normal] (hID : I ≤ Dv) (C : Cov ϖ b₄ b₆ t κ ε m hκ q e Kf)
    (𝔓 : Ideal C.B₁) [𝔓.IsPrime] [𝔓.LiesOver 𝓅]
    (ρ : Dv →* MulAction.stabilizer (C.L ≃ₐ[Kf] C.L) 𝔓) (hρN : ∀ x : Dv, ρ x = 1 → (x : Δ) ∈ N)
    {τc : O} (hτc : τc = 0 ∨ τc = 1 ∨ τc = a)
    (hIstab : ∃ 𝔪, 𝔪.IsMaximal ∧ LiesOverV hϖ hker hε h3 hE a ha0 ha1 he C 𝔓 τc 𝔪 ∧
      ∀ y (hy : y ∈ I), ρ ⟨y, hID hy⟩ ∈ stabV hϖ hker hε h3 hE a ha0 ha1 he C 𝔓 𝔪) :
    IsCyclic (I.map (QuotientGroup.mk' N)) := by
  haveI := isMaximal_span hϖ
  exact RouteBLevel.isCyclic_level (θ_ϖ hker) (ker_le hker) ha0 ha1 (isUnit_of_θ hϖ hker)
    (vertexDatumAct hϖ hker hε h3 hE a ha0 ha1 C he 𝔓)
    (vertexDatumAct_one hϖ hker hε h3 hE a ha0 ha1 C he 𝔓)
    (vertexDatumAct_mul hϖ hker hε h3 hE a ha0 ha1 C he 𝔓) ρ hID
    (vertexDatumAct_faithful hϖ hker hε h3 hE a ha0 ha1 C he 𝔓)
    (vertexDatum_conn hϖ hker hε h3 hE a ha0 ha1 C he 𝔓)
    (vertexDatum_card_ne_zero C he 𝔓) hρN hτc hIstab

end One


end Level

section Tower

open Pi1 Pi1.Profinite Pi1.SurfaceGroup Pi1.SurfaceGen Pi1.Profinite.ProSigmaCompletion
  TemperedFundamentalGroups TemperedFundamentalGroups.RouteB TemperedFundamentalGroups.OneOneHNN

variable {Δ : Type} [Group Δ]

/-- **The Tate input of Route B at one level `N`** (MR13 step 7, D2 at one level): a tame Galois
Tate cover `C` (over a complete DVR `O` with algebraically closed residue field `k`, `[L : K] ∣ e`,
`e` invertible in `k`; all of these may depend on the level), a component `𝔓` of its special
fibre over the line `ℓ`, a map `ρ : D → Γ_v = Stab(𝔓)` onto with kernel in `N`, and the branch
dictionary for the vertex datum of `𝔓`: the stabilisers of the special points over the node
branches `t̄ = 0`, `t̄ = 1` come from `D`-conjugates of `I`, `τ I τ⁻¹` (`hI₀`, `hI₁`), and `I ≤ D`
maps into the stabiliser of one special point over a cusp (`hIstab`). The auxiliary fields `K`,
`K̄`, `Ω` and `t` of B4′ are part of the data. -/
def IsTateLevel (D I : Subgroup Δ) (τ : Δ) (N : Subgroup Δ) : Prop :=
  ∃ (O k : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : Field k)
    (_ : IsAlgClosed k) (θ : O →+* k) (_ : Fact (Function.Surjective θ)) (ϖ b₄ b₆ t κ ε εi : O)
    (m : ℕ) (_ : NeZero m) (hϖ : Irreducible ϖ) (hker : RingHom.ker θ = Ideal.span {ϖ})
    (hκ : κ * (t ^ 2 - b₆) = 1) (hε : εi * ε = 1) (h3 : (3 : O) ≠ 0)
    (hE : TemperedFundamentalGroups.TateNormal.tateE (ε * ϖ ^ m) b₄ b₆ ≠ 0)
    (q e : ℕ) (Kf : Type) (_ : Field Kf) (_ : Algebra (T1 (ε * ϖ ^ m) b₄ t κ) Kf)
    (_ : IsFractionRing (T1 (ε * ϖ ^ m) b₄ t κ) Kf) (_ : Algebra (NR b₄ b₆ ϖ m ε) Kf)
    (_ : Algebra (RcT (ε * ϖ ^ m) b₄ t κ) Kf) (a : O) (ha0 : θ a ≠ 0) (ha1 : θ a ≠ 1)
    (he : (e : k) ≠ 0) (_ : IsAdicComplete (Ideal.span {ϖ}) O)
    (K Kb Ω : Type) (_ : Field K) (_ : Algebra O K) (_ : IsFractionRing O K) (_ : CharZero K)
    (_ : Field Kb) (_ : IsAlgClosed Kb) (_ : CharZero Kb) (_ : Algebra K Kb) (_ : Algebra O Kb)
    (_ : IsScalarTower O K Kb) (_ : Algebra.IsAlgebraic K Kb) (_ : Field Ω) (_ : Algebra Kb Ω)
    (_ : IsSepClosed Ω) (tΩ : Ω) (_ : IsGalois (K₀ Kb tΩ) Ω) (_ : Transcendental Kb tΩ)
    (C : Cov ϖ b₄ b₆ t κ ε m hκ q e Kf) (𝔓 : Ideal C.B₁) (_ : 𝔓.IsPrime)
    (_ : 𝔓.LiesOver (lineP (ε * ϖ ^ m) b₄ t κ (θπ (ε := ε) (m := m) hker)))
    (ρ : D →* MulAction.stabilizer (C.L ≃ₐ[Kf] C.L) 𝔓),
    Function.Surjective ρ ∧ (∀ x : D, ρ x = 1 → (x : Δ) ∈ N) ∧
    (∀ 𝔪, 𝔪.IsMaximal → LiesOverV hϖ hker hε h3 hE a ha0 ha1 he C 𝔓 0 𝔪 →
      ∀ x ∈ stabV hϖ hker hε h3 hE a ha0 ha1 he C 𝔓 𝔪,
        ∃ w : D, ∃ d ∈ D, ∃ y ∈ I, (w : Δ) = d * y * d⁻¹ ∧ ρ w = x) ∧
    (∀ 𝔪, 𝔪.IsMaximal → LiesOverV hϖ hker hε h3 hE a ha0 ha1 he C 𝔓 1 𝔪 →
      ∀ x ∈ stabV hϖ hker hε h3 hE a ha0 ha1 he C 𝔓 𝔪,
        ∃ w : D, ∃ d ∈ D, ∃ y ∈ I, (w : Δ) = d * (τ * y * τ⁻¹) * d⁻¹ ∧ ρ w = x) ∧
    ∃ hID : I ≤ D, ∃ τc : O, (τc = 0 ∨ τc = 1 ∨ τc = a) ∧ ∃ 𝔪, 𝔪.IsMaximal ∧
      LiesOverV hϖ hker hε h3 hE a ha0 ha1 he C 𝔓 τc 𝔪 ∧
      ∀ y (hy : y ∈ I), ρ ⟨y, hID hy⟩ ∈ stabV hϖ hker hε h3 hE a ha0 ha1 he C 𝔓 𝔪

/-- **D3 at one level from the Tate input**: `IsTateLevel` gives the level statement `hlev` of
`RouteBVertex.exists_vertex_iso_of_tower` (B4′ for the vertex datum, `exists_level_generators`). -/
theorem IsTateLevel.exists_level_generators {D I : Subgroup Δ} {τ : Δ} {N : Subgroup Δ}
    (h : IsTateLevel D I τ N) :
    ∃ d₀ ∈ D, ∃ d₁ ∈ D, ∃ y₀ ∈ I, ∃ y₁ ∈ I,
      D ≤ N ⊔ Subgroup.closure {d₀ * y₀ * d₀⁻¹, (d₁ * (τ * y₁ * τ⁻¹) * d₁⁻¹)⁻¹} := by
  obtain ⟨O, k, _, _, _, _, _, θ, _, ϖ, b₄, b₆, t, κ, ε, εi, m, _, hϖ, hker, hκ, hε, h3, hE, q, e,
    Kf, _, _, _, _, _, a, ha0, ha1, he, _, K, Kb, Ω, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tΩ,
    _, ht, C, 𝔓, _, _, ρ, hρ, hρN, hI₀, hI₁, -⟩ := h
  exact RouteBTate.exists_level_generators hϖ hker hε h3 hE a ha0 ha1 he K Kb ht C 𝔓 ρ hρ hρN
    hI₀ hI₁

/-- **C2 at one level from the Tate input**: `IsTateLevel` gives `hcyc` at `N`
(`isCyclic_level`). -/
theorem IsTateLevel.isCyclic {D I : Subgroup Δ} {τ : Δ} {N : Subgroup Δ} [N.Normal]
    (h : IsTateLevel D I τ N) : IsCyclic (I.map (QuotientGroup.mk' N)) := by
  obtain ⟨O, k, _, _, _, _, _, θ, _, ϖ, b₄, b₆, t, κ, ε, εi, m, _, hϖ, hker, hκ, hε, h3, hE, q, e,
    Kf, _, _, _, _, _, a, ha0, ha1, he, _, K, Kb, Ω, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tΩ,
    _, ht, C, 𝔓, _, _, ρ, -, hρN, -, -, hID, τc, hτc, hst⟩ := h
  exact RouteBTate.isCyclic_level hϖ hker hε h3 hE a ha0 ha1 he hID C 𝔓 ρ hρN hτc hst

variable [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ] [TotallyDisconnectedSpace Δ]
  {P : ℕ → Prop} (hΔ : ∀ M : Subgroup Δ, IsOpen (M : Set Δ) → M.Normal → IsSigmaNat P M.index)
  {D I : Subgroup Δ} {τ : Δ}

/-- **Route B, step 7 from Galois Tate covers**: `RouteBVertex.exists_vertex_iso_of_tower`, with
the level hypotheses `hlev` (B4′ at the two node branches) and `hcyc` (C2) supplied at every level
`N` by the Tate input `IsTateLevel D I τ N` (a Galois Tate cover, which may depend on `N`, with
a component, `ρ N : D_v → Γ_v` and the branch dictionary). The other inputs (step 7 D2,
explicit arguments): `Δ` with `eΔ : Δ ≃ₜ* Π^Σ_{1,1}` (B1), the towers `S`, `T` of component /
branch-point stabilisers, the loop element `τ` and `hgen`. -/
theorem exists_vertex_iso_of_tate_tower (S T : OpenNormalSubgroup Δ → Subgroup Δ)
    (hSo : ∀ N, IsOpen (S N : Set Δ)) (hTo : ∀ N, IsOpen (T N : Set Δ)) (hTS : ∀ N, T N ≤ S N)
    (hD : ∀ x, x ∈ D ↔ ∀ N, x ∈ S N) (hI : ∀ x, x ∈ I ↔ ∀ N, x ∈ T N)
    (hτ : ∀ N, ∀ y ∈ T N, τ * y * τ⁻¹ ∈ S N)
    (hgen : ∀ N : OpenNormalSubgroup Δ,
      (N : Subgroup Δ) ⊔ Subgroup.closure ((D : Set Δ) ∪ {τ}) = ⊤)
    (eΔ : Δ ≃ₜ* proSigma P 1 1) {ℓ : ℕ} (hℓ : ℓ.Prime) (hP : P ℓ)
    (hTate : ∀ N : OpenNormalSubgroup Δ, IsTateLevel D I τ (N : Subgroup Δ)) :
    ∃ g₀ g₁ τ' : Δ, (pairHom hΔ g₀ g₁).range = D ∧
      (∀ x, τ' * pairHom hΔ g₀ g₁ (oneGonB₀ P x) * τ'⁻¹ = pairHom hΔ g₀ g₁ (oneGonB₁ P x)) ∧
      Function.Bijective (hnnLift hΔ (pairHom hΔ g₀ g₁) τ') ∧
      Topology.IsClosedEmbedding (pairHom hΔ g₀ g₁) ∧
      (∃ d₀ ∈ D, (Subgroup.zpowers g₀).topologicalClosure = I.map (MulAut.conj d₀).toMonoidHom) ∧
      (∃ d₁ ∈ D, (Subgroup.zpowers g₁⁻¹).topologicalClosure =
        I.map (MulAut.conj (d₁ * τ)).toMonoidHom) :=
  RouteBVertex.exists_vertex_iso_of_tower hΔ S T hSo hTo hTS hD hI hτ
    (fun N ↦ (hTate N).isCyclic) (fun N ↦ (hTate N).exists_level_generators) hgen eΔ hℓ hP

end Tower

end Iut.Reconstruction.RouteBTate
