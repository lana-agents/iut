/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.Env
import Iut.EtaleTheta.Env.Tower

/-!
# Discrete rigidity and normalisation lemmas for the mono-theta environments of a tempered
Frobenioid ([EtTh], Cor. 2.19(ii), (iii); MR23)

The second step of MR23 (`Iut/Multiradial/ROADMAP.md` §6.4), after `MonoTheta/Env.lean`
(IUT II, Prop. 1.1–1.3: `envF`, `envD`, `kummer`, cyclotomic rigidity). IUT II, §1 uses the
three rigidity properties of [EtTh], Cor. 2.19 for the environments `M^Θ_*(Π_v)`,
`M^Θ_*(F_v)`: cyclotomic rigidity (done in `Env.lean`), `K^×`-multiple rigidity and discrete
rigidity. This file proves discrete rigidity ([EtTh], Cor. 2.19(ii)) for the Frobenius-like and
the étale-like environments of `Env.lean`.

**Constant multiple rigidity ([EtTh], Cor. 2.19(iii); IUT II, Cor. 1.12 per ROADMAP §6.4) is
not proved here.** This file only contains algebraic normalisation lemmas towards it. The
environment-level statement (that the environment determines the `K^×`-multiple of its
theta class) is open; the normalisation of the genuine theta class at the evaluation points
enters as the hypothesis `hn` of `isNormalizedAt_mul_kummer_iff_cohomologous_mem`, an open debt.
The IUT II numbering of this file (Prop. 1.5 for discrete rigidity) is tentative: it has not
been checked against the IUT II text.

## Normalisation lemmas (towards [EtTh], Thm. 1.10, Cor. 2.19(iii))

The environment `envD` (or `envF`, through `kummer`) determines its theta cocycle `η` only up to
coboundaries and up to Kummer cocycles `κ ∈ Kum` of constants (`Env.kummerIso`: `η` and
`η·(κ ∘ aug)` give isomorphic environments, "`K^×`-multiples of the theta function"). [EtTh],
Thm. 1.10 fixes the `K^×`-multiple by restricting to the decomposition group of an
evaluation point (the `√-1`-points of `Ÿ`): this is a section `x : G_K → Π^tp_Ÿ` of the
augmentation, and the restriction `x^*η ∈ H¹(G_K, μ)` of the class of the theta function
normalised as in IUT I, Ex. 3.2 lies in the subgroup `Kμ` of Kummer classes of roots of unity.

* `evalRes x η`: the restriction `x^*η : G_K → μ`, a cocycle (`isCocycle_evalRes`);
* `IsNormalizedAt Kμ x η`: `x^*η` is cohomologous to an element of `Kμ`; it depends only on
  the class of `η` (`isNormalizedAt_iff_of_cohomologous`);
* `isNormalizedAt_mul_kummer_iff_cohomologous_mem` (normalised `K^×`-multiples form a
  `Kμ`-coset): if `η` is normalised at `x` (hypothesis `hn`), the `K^×`-multiple
  `η·(κ ∘ aug)` is normalised iff `κ` is cohomologous to an element of `Kμ`. This is group
  arithmetic in `Gk → μ`; it does not involve any environment;
* `isNormalizedAt_etaF_iff` (transfer to the Frobenius-like side): under `hKummer` ([EtTh],
  Prop. 5.2(iii)) the Frobenioid theta cocycle `etaF Θ ι = ι ∘ δ⁻¹` is normalised iff the étale
  theta cocycle `η` is; hence `isNormalizedAt_etaF_mul_kummer_iff_cohomologous_mem`.

Note that `IsNormalizedAt` is not an invariant of the isomorphism class of the environment:
`Env.kummerIso` gives `envD η ≅ envD (η·(κ ∘ aug))` for every `κ ∈ Kum`.

## Discrete rigidity ([EtTh], Cor. 2.19(ii); tentatively IUT II, Prop. 1.5)

Let the level `N = e_n` vary, with Frobenioid theta data `Θ n` on one tempered Frobenioid
`C₀ = T.Frob` (same `Π^tp_Y ⊇ Π^tp_Ÿ` at all levels) and étale-like data forming MR15's tower of
model environments (`Env.envTower`, with reductions `μ_{n+1} ↠ μ_n`).

* `envDCongr`: the étale-like environment does not change when `Π_Y`, `Π_Ÿ` are replaced by
  equal subgroups;
* `kummerN n : envF (Θ n) ≅ modelN n`: the Kummer isomorphism of level `n` with values in the
  model of the tower;
* **`discreteRigidity_envF`**: every projective system (for the reduction functors) whose
  levels are isomorphic to the Frobenius-like environments `envF (Θ n)` is isomorphic to the
  natural projective system of étale-like model environments;
* **`frobSystem`**, **`frobSystem_isoModel`**: in particular, for *any* transition isomorphisms
  `γ n : (envF (Θ (n+1))).reduce (k n) ≅ envF (Θ n)`, the Frobenius-like projective system
  `M^Θ_*(C₀) = (envF (Θ n), γ n)` is isomorphic to the étale-like system `M^Θ_*(Π)`.

## Debts (MR23)

* No new hypotheses. The hypotheses are those of `kummer` (`hact`, `hKumF`, `hKumF'`,
  `hKummer`, see `Env.lean`) at every level, and those of `Env.discreteRigidity_env`: the
  tower data (`red`, `hker`, `hKumRed`, `hηred`, `TempSlim PY`) and `hlift` (the surjectivity half
  of [EtTh], Cor. 2.18(iv), a Layer-B obligation of MR15).
* Constant multiple rigidity ([EtTh], Cor. 2.19(iii); IUT II, Cor. 1.12) is **not** proved
  (`TODO(MR23)` below): the environment-level statement is open; the normalisation of the
  genuine theta class of the Tate curve at the `√-1`-points (`x^*η ∈ Kμ`; [EtTh], Thm. 1.10,
  the values `Θ̈(√-1)`, `EtaleTheta/ThetaValues.lean` `normalized_iff`) is the hypothesis `hn`;
  and that `Kμ` is the Kummer image of `μ_{2l}` is not yet connected to the abstract setting.
* As in `Env.lean`, `T`, `Θ n` and `η n` are parameters: `Θ` is not yet built on the genuine
  `tempFrobV`, `envD` is not yet built group-theoretically from `Π_v`, and the transition maps
  of the Frobenius-like system are not yet constructed from the Frobenioid (they are arbitrary
  in `frobSystem`, which is why the conclusion holds for every choice).
* Shell #25 (`MonoThetaKummer`, `LogLink/Thm311Rest.lean`) is not retired yet.
-/

noncomputable section

namespace Iut

open CategoryTheory SemidirectProduct

universe u

namespace Frobenioid

namespace TemperedFrobenioidData

open Iut.EtaleTheta Iut.EtaleTheta.Env Model

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Cohomologous cocycles of `G_K` -/

section Cohomologous

variable {P μ : Type*} [Group P] [CommGroup μ] {φ : P →* MulAut μ}

protected lemma _root_.Iut.EtaleTheta.Cohomologous.refl (δ : P → μ) : Cohomologous φ δ δ :=
  ⟨1, fun g => by simp⟩

protected lemma _root_.Iut.EtaleTheta.Cohomologous.symm {δ δ' : P → μ}
    (h : Cohomologous φ δ δ') : Cohomologous φ δ' δ := by
  obtain ⟨ζ, hζ⟩ := h
  refine ⟨ζ⁻¹, fun g => ?_⟩
  rw [hζ g, map_inv, inv_inv]
  group

protected lemma _root_.Iut.EtaleTheta.Cohomologous.trans {δ δ' δ'' : P → μ}
    (h : Cohomologous φ δ δ') (h' : Cohomologous φ δ' δ'') : Cohomologous φ δ δ'' := by
  obtain ⟨ζ, hζ⟩ := h
  obtain ⟨ζ', hζ'⟩ := h'
  refine ⟨ζ' * ζ, fun g => ?_⟩
  rw [hζ' g, hζ g, map_mul, mul_inv]
  ac_rfl

protected lemma _root_.Iut.EtaleTheta.Cohomologous.mul {δ₁ δ₁' δ₂ δ₂' : P → μ}
    (h₁ : Cohomologous φ δ₁ δ₁') (h₂ : Cohomologous φ δ₂ δ₂') :
    Cohomologous φ (δ₁ * δ₂) (δ₁' * δ₂') := by
  obtain ⟨ζ, hζ⟩ := h₁
  obtain ⟨ζ', hζ'⟩ := h₂
  refine ⟨ζ * ζ', fun g => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, hζ g, hζ' g, map_mul, mul_inv]
  ac_rfl

protected lemma _root_.Iut.EtaleTheta.Cohomologous.inv {δ δ' : P → μ}
    (h : Cohomologous φ δ δ') : Cohomologous φ δ⁻¹ δ'⁻¹ := by
  obtain ⟨ζ, hζ⟩ := h
  refine ⟨ζ⁻¹, fun g => ?_⟩
  rw [Pi.inv_apply, Pi.inv_apply, hζ g, map_inv, inv_inv]
  simp only [mul_inv, inv_inv]

end Cohomologous

/-! ### Normalisation lemmas (towards [EtTh], Thm. 1.10, Cor. 2.19(iii))

These are not `K^×`-multiple rigidity. -/

-- TODO(MR23): prove `K^×`-multiple rigidity ([EtTh], Cor. 2.19(iii); IUT II, Cor. 1.12) at
-- the level of environments, and discharge the hypothesis `hn` below (normalisation of the
-- genuine theta class at the `√-1`-points, [EtTh], Thm. 1.10) and `Kμ` = Kummer image of
-- `μ_{2l}`. Partial (`MonoTheta/ConstMult.lean`): the environment-level statements for
-- environments with an evaluation splitting (`IsNormalizedEnv`), and `hn` for the normalised
-- multiple relative to `hEvalKummer` with `Kμ = kum(μ_m)`. `hn` is NOT discharged:
-- `hEvalKummer` is `hn` restated (abstract `η`, arbitrary `kum`, arbitrary `i`), and
-- discharging it needs MR15 Layer B (a genuine Kummer map and `thetaClassTemp`).

section ConstMultiple

variable {Gk μ : Type u} [Group Gk] [CommGroup μ] (aug : G →* Gk) (ψ : Gk →* MulAut μ)
  {PYdd : Subgroup G}
  /- An **evaluation section** `x : G_K → Π^tp_Ÿ` (the decomposition group of an evaluation
  point of `Ÿ`, e.g. a `√-1`-point), a section of the augmentation. -/
  (x : Gk →* G) (hx : ∀ σ, x σ ∈ PYdd)

/-- **The restriction of a cocycle on `Π_Ÿ` to an evaluation section** `x : G_K → Π_Ÿ`:
`x^*η = η ∘ x` ([EtTh], Thm. 1.10: the restriction of the theta class to the decomposition group
of an evaluation point). -/
def evalRes (η : PYdd → μ) : Gk → μ := fun σ => η ⟨x σ, hx σ⟩

variable {aug x hx} (hxs : ∀ σ, aug (x σ) = σ)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hxs in
/-- The restriction of a cocycle of `Π_Ÿ` along a section of the augmentation is a cocycle of
`G_K`. -/
lemma isCocycle_evalRes {η : PYdd → μ} (hη : IsCocycle (actDD aug ψ PYdd) η) :
    IsCocycle ψ (evalRes x hx η) := by
  intro σ τ
  have h := hη ⟨x σ, hx σ⟩ ⟨x τ, hx τ⟩
  have hστ : (⟨x σ, hx σ⟩ * ⟨x τ, hx τ⟩ : PYdd) = ⟨x (σ * τ), hx (σ * τ)⟩ :=
    Subtype.ext (map_mul x σ τ).symm
  rw [hστ] at h
  change η ⟨x (σ * τ), _⟩ = η ⟨x σ, _⟩ * ψ σ (η ⟨x τ, _⟩)
  rw [h]
  change η _ * ψ (aug (x σ)) (η _) = _
  rw [hxs]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hxs in
/-- Restriction along `x` maps coboundaries to coboundaries. -/
lemma cohomologous_evalRes {η η' : PYdd → μ} (h : Cohomologous (actDD aug ψ PYdd) η η') :
    Cohomologous ψ (evalRes x hx η) (evalRes x hx η') := by
  obtain ⟨ζ, hζ⟩ := h
  refine ⟨ζ, fun σ => ?_⟩
  change η' _ = ζ * η _ * (ψ σ ζ)⁻¹
  rw [hζ]
  change ζ * η _ * (ψ (aug (x σ)) ζ)⁻¹ = _
  rw [hxs]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hxs in
/-- Restriction along `x` of a `K^×`-multiple: `x^*(η·(κ ∘ aug)) = x^*η · κ`. -/
lemma evalRes_mul_kummer (η : PYdd → μ) (κ : Gk → μ) :
    evalRes x hx (fun g => η g * κ (aug g)) = evalRes x hx η * κ := by
  funext σ
  change η _ * κ (aug (x σ)) = η _ * κ σ
  rw [hxs]

variable (Kμ : Subgroup (Gk → μ)) (x hx)

/-- **Normalisation at an evaluation point** ([EtTh], Thm. 1.10; IUT I, Ex. 3.2): the restriction
`x^*η` of the theta cocycle to the evaluation section `x` is cohomologous to an element of `Kμ`
(in [EtTh]: the Kummer classes of the roots of unity `μ_{2l}`; the theta function normalised by
`Θ̈(√-1)` has values in `μ_{2l}` at the `√-1`-points). -/
def IsNormalizedAt (η : PYdd → μ) : Prop :=
  ∃ κ ∈ Kμ, Cohomologous ψ κ (evalRes x hx η)

variable {x hx}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hxs in
/-- Normalisation depends only on the cohomology class of the theta cocycle (it is a property of
the theta class, hence of the mono-theta environment up to `μ`-conjugation). -/
theorem isNormalizedAt_iff_of_cohomologous {η η' : PYdd → μ}
    (h : Cohomologous (actDD aug ψ PYdd) η η') :
    IsNormalizedAt ψ x hx Kμ η ↔ IsNormalizedAt ψ x hx Kμ η' := by
  have h' := cohomologous_evalRes (hx := hx) ψ hxs h
  exact ⟨fun ⟨κ, hκ, hc⟩ => ⟨κ, hκ, hc.trans h'⟩,
    fun ⟨κ, hκ, hc⟩ => ⟨κ, hκ, hc.trans h'.symm⟩⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hxs in
/-- **Normalised `K^×`-multiples form a `Kμ`-coset** (a normalisation lemma, not
`K^×`-multiple rigidity): if the theta cocycle `η` is normalised at the evaluation section `x`
(hypothesis `hn`), then a `K^×`-multiple `η·(κ ∘ aug)` (the theta cocycle of an isomorphic
environment, `Env.kummerIso`) is normalised iff `κ` is cohomologous to an element of `Kμ`.
Cf. [EtTh], Thm. 1.10, Cor. 2.19(iii), where `hn` holds for the genuine theta class. -/
theorem isNormalizedAt_mul_kummer_iff_cohomologous_mem {η : PYdd → μ}
    (hn : IsNormalizedAt ψ x hx Kμ η) (κ : Gk → μ) :
    IsNormalizedAt ψ x hx Kμ (fun g => η g * κ (aug g)) ↔ ∃ κ' ∈ Kμ, Cohomologous ψ κ' κ := by
  obtain ⟨κ₀, hκ₀, h₀⟩ := hn
  rw [IsNormalizedAt, evalRes_mul_kummer hxs]
  constructor
  · rintro ⟨κ₁, hκ₁, h₁⟩
    refine ⟨κ₁ * κ₀⁻¹, Kμ.mul_mem hκ₁ (Kμ.inv_mem hκ₀), ?_⟩
    have h := h₁.mul h₀.inv
    have he : evalRes x hx η * κ * (evalRes x hx η)⁻¹ = κ := by
      rw [mul_comm, ← mul_assoc, inv_mul_cancel, one_mul]
    rwa [he] at h
  · rintro ⟨κ', hκ', h'⟩
    exact ⟨κ₀ * κ', Kμ.mul_mem hκ₀ hκ', h₀.mul h'⟩

section Frobenius

variable {T : TemperedFrobenioidData G} (Θ : FrobThetaData T) (ι : Θ.mu ≃* μ)
  {η : Θ.PYdd → μ}
  (hKummer : Cohomologous (actDD aug ψ Θ.PYdd) (etaF Θ ι) η)
  {x' : Gk →* G} {hx' : ∀ σ, x' σ ∈ Θ.PYdd} (hxs' : ∀ σ, aug (x' σ) = σ)

omit [IsTopologicalGroup G] in
include hKummer hxs' in
/-- **Normalisation transfers along the Kummer isomorphism** (a normalisation lemma, not
`K^×`-multiple rigidity): under `hKummer` ([EtTh], Prop. 5.2(iii)) the Frobenioid theta cocycle
`etaF Θ ι = ι ∘ δ⁻¹` is normalised at `x` iff the étale theta cocycle `η` is. -/
theorem isNormalizedAt_etaF_iff :
    IsNormalizedAt ψ x' hx' Kμ (etaF Θ ι) ↔ IsNormalizedAt ψ x' hx' Kμ η :=
  isNormalizedAt_iff_of_cohomologous ψ hxs' Kμ hKummer

omit [IsTopologicalGroup G] in
include hKummer hxs' in
/-- **Normalised `K^×`-multiples of the Frobenioid theta cocycle form a `Kμ`-coset** (a
normalisation lemma, not `K^×`-multiple rigidity): if the étale theta cocycle is normalised at
`x` (hypothesis `hn`), the `K^×`-multiples of `etaF Θ ι` that are normalised at `x` are
exactly those by `κ` cohomologous to an element of `Kμ`. -/
theorem isNormalizedAt_etaF_mul_kummer_iff_cohomologous_mem (hn : IsNormalizedAt ψ x' hx' Kμ η)
    (κ : Gk → μ) :
    IsNormalizedAt ψ x' hx' Kμ (fun g => etaF Θ ι g * κ (aug g)) ↔
      ∃ κ' ∈ Kμ, Cohomologous ψ κ' κ :=
  isNormalizedAt_mul_kummer_iff_cohomologous_mem ψ hxs' Kμ
    ((isNormalizedAt_etaF_iff ψ Kμ Θ ι hKummer hxs').2 hn) κ

end Frobenius

end ConstMultiple

/-! ### Discrete rigidity ([EtTh], Cor. 2.19(ii); tentatively IUT II, Prop. 1.5) -/

section Congr

variable {Gk μ : Type u} [Group Gk] [CommGroup μ] [TopologicalSpace μ] [DiscreteTopology μ]
  (aug : G →* Gk) (ψ : Gk →* MulAut μ) (Kum : Subgroup (Gk → μ))
  (hψ : IsOpen ((act aug ψ).ker : Set G)) (hKum : ∀ κ ∈ Kum, IsCocycle ψ κ)

/-- **Change of `Π_Y`, `Π_Ÿ` along equalities**: the étale-like environments of equal subgroups
with corresponding theta cocycles are isomorphic (by the identity). -/
def envDCongr {PY PY' PYdd PYdd' : Subgroup G} (hle : PYdd ≤ PY) (hle' : PYdd' ≤ PY')
    (h₁ : PY = PY') (h₂ : PYdd = PYdd') {η : PYdd → μ} {η' : PYdd' → μ}
    (hη : IsCocycle (actDD aug ψ PYdd) η) (hη' : IsCocycle (actDD aug ψ PYdd') η')
    (heq : ∀ g (hg : g ∈ PYdd), η' ⟨g, h₂ ▸ hg⟩ = η ⟨g, hg⟩) :
    MonoThetaEnv.Iso (envD G aug ψ Kum hψ hKum hle hη) (envD G aug ψ Kum hψ hKum hle' hη') := by
  subst h₁ h₂
  obtain rfl : η' = η := funext fun g => heq g.1 g.2
  exact MonoThetaEnv.Iso.refl _

end Congr

section Tower

variable {T : TemperedFrobenioidData G} (Θ : ℕ → FrobThetaData T) (htf : ∀ n, (Θ n).NoTorsion)
  {Gk : Type u} [Group Gk] (aug : G →* Gk)
  {μ : ℕ → Type u} [∀ n, CommGroup (μ n)] [∀ n, TopologicalSpace (μ n)]
  [∀ n, DiscreteTopology (μ n)] [∀ n, Finite (μ n)] (ψ : ∀ n, Gk →* MulAut (μ n))
  (red : ∀ n, μ (n + 1) →* μ n)
  (hred : ∀ n σ m, red n (ψ (n + 1) σ m) = ψ n σ (red n m))
  (hsurj : ∀ n, Function.Surjective (red n)) (k : ℕ → ℕ)
  (hker : ∀ n, (red n).ker = (powMonoidHom (k n) : μ (n + 1) →* μ (n + 1)).range)
  (Kum : ∀ n, Subgroup (Gk → μ n))
  (hKumRed : ∀ n, Kum n = (Kum (n + 1)).map (MonoidHom.compLeft (red n) Gk))
  {PY PYdd : Subgroup G} [PY.Normal] (hle : PYdd ≤ PY)
  (hψ : ∀ n, IsOpen ((act aug (ψ n)).ker : Set G)) (hKum : ∀ n, ∀ κ ∈ Kum n, IsCocycle (ψ n) κ)
  {η : ∀ n, PYdd → μ n} (hη : ∀ n, IsCocycle (actDD aug (ψ n) PYdd) (η n))
  (hηred : ∀ n g, η n g = red n (η (n + 1) g))
  (hPY : EtaleTheta.TempSlim PY)
  /- The Frobenioid theta data of all levels have the same `Π^tp_Y`, `Π^tp_Ÿ`. -/
  (hPYn : ∀ n, (Θ n).PY = PY) (hPYddn : ∀ n, (Θ n).PYdd = PYdd)

omit [IsTopologicalGroup G] [∀ n, TopologicalSpace (μ n)] [∀ n, DiscreteTopology (μ n)]
  [∀ n, Finite (μ n)] in
/-- The étale theta cocycle of level `n` on `(Θ n).PYdd = PYdd`. -/
def etaN (n : ℕ) (g : (Θ n).PYdd) : μ n := η n ⟨g, hPYddn n ▸ g.2⟩

omit [IsTopologicalGroup G] [∀ n, TopologicalSpace (μ n)] [∀ n, DiscreteTopology (μ n)]
  [∀ n, Finite (μ n)] in
include hη in
lemma isCocycle_etaN (n : ℕ) :
    IsCocycle (actDD aug (ψ n) (Θ n).PYdd) (etaN Θ (η := η) hPYddn n) :=
  fun g h => hη n ⟨g, hPYddn n ▸ g.2⟩ ⟨h, hPYddn n ▸ h.2⟩

variable
  -- The identifications of the cyclotomes and the hypotheses of `kummer`, at every level.
  (ι : ∀ n, (Θ n).mu ≃* μ n)
  (hact : ∀ n (x : G) (m : (Θ n).mu), ((psiF (Θ n) (ψ n) (ι n) (aug x) m : (Θ n).mu) :
      Aut (Θ n).Y) =
    sgp (Θ n).hs (Θ n).π (Θ n).hsfix x * m * (sgp (Θ n).hs (Θ n).π (Θ n).hsfix x)⁻¹)
  (hKumF : ∀ n, ∀ c : constRoots (Θ n).N (Θ n).Kcst, ∃ κ ∈ kumF (Θ n) (Kum n) (ι n),
    ∀ x, κ (aug x) = kapC (Θ n).hs (Θ n).π (Θ n).hsfix (Θ n).N (Θ n).Kcst (Θ n).hKfix (htf n) c x)
  (hKumF' : ∀ n, ∀ κ ∈ kumF (Θ n) (Kum n) (ι n), ∃ c : constRoots (Θ n).N (Θ n).Kcst,
    ∀ x, κ (aug x) = kapC (Θ n).hs (Θ n).π (Θ n).hsfix (Θ n).N (Θ n).Kcst (Θ n).hKfix (htf n) c x)
  (hKummer : ∀ n, Cohomologous (actDD aug (ψ n) (Θ n).PYdd) (etaF (Θ n) (ι n))
    (etaN Θ (η := η) hPYddn n))

/-- **The Kummer isomorphism of level `n`** with values in the model environment of MR15's tower
(`Env.modelN`): `kummer` (IUT II, Prop. 1.3) followed by `envDCongr`. -/
def kummerN (n : ℕ) :
    MonoThetaEnv.Iso (envF (Θ n) (htf n)) (modelN aug ψ Kum hle hψ hKum hη n) :=
  (kummer (Θ n) (htf n) aug (ψ n) (Kum n) (hψ n) (hKum n) (ι n) (hact n) (hKumF n) (hKumF' n)
    (isCocycle_etaN Θ aug ψ hη hPYddn n) (hKummer n)).trans
    (envDCongr aug (ψ n) (Kum n) (hψ n) (hKum n) (Θ n).hle hle (hPYn n) (hPYddn n)
      (isCocycle_etaN Θ aug ψ hη hPYddn n) (hη n) fun _ _ => rfl)

include hPYn hKumF hKumF' hact hKummer in
/-- **Discrete rigidity of the Frobenius-like mono-theta environments** ([EtTh], Cor. 2.19(ii);
tentatively IUT II, Prop. 1.5): every projective system of mono-theta environments (for the
reduction functors `M ↦ M_{k_n}`) whose levels are isomorphic to the Frobenius-like environments
`envF (Θ n)` is isomorphic to the natural projective system of étale-like model environments.
The levelwise isomorphisms are the Kummer isomorphisms `kummerN`; the hypotheses `hlift` and
`[Π_Y : Π_Ÿ] < ∞` are those of `Env.discreteRigidity_env`. -/
theorem discreteRigidity_envF [(PYdd.subgroupOf PY).FiniteIndex]
    (hlift : ∀ n, (autPYN aug ψ red hred hsurj k hker Kum hKumRed hle hψ hKum hη hηred hPY
      0).range ≤ (autPYN aug ψ red hred hsurj k hker Kum hKumRed hle hψ hKum hη hηred hPY n).range)
    (S : (envTower aug ψ red hred hsurj k hker Kum hKumRed hle hψ hKum hη hηred hPY).System)
    (hS : ∀ n, Nonempty (S.X n ≅ envF (Θ n) (htf n))) :
    S.IsoModel :=
  discreteRigidity_env aug ψ red hred hsurj k hker Kum hKumRed hle hψ hKum hη hηred hPY hlift S
    fun n => ⟨(hS n).some ≪≫ (kummerN Θ htf aug ψ Kum hle hψ hKum hη hPYn hPYddn ι hact hKumF
      hKumF' hKummer n).toCatIso⟩

/-- **The Frobenius-like projective system** `M^Θ_*(C₀)` (IUT II, Prop. 1.2): the environments
`envF (Θ n)` with transition isomorphisms `γ n : (envF (Θ (n+1)))_{k_n} ≅ envF (Θ n)`. -/
def frobSystem
    (γ : ∀ n, MonoThetaEnv.Iso ((envF (Θ (n + 1)) (htf (n + 1))).reduce (k n))
      (envF (Θ n) (htf n))) :
    (envTower aug ψ red hred hsurj k hker Kum hKumRed hle hψ hKum hη hηred hPY).System where
  X n := envF (Θ n) (htf n)
  γ n := (γ n).toCatIso

include hPYn hKumF hKumF' hact hKummer in
/-- **`M^Θ_*(C₀) ≅ M^Θ_*(Π)` as projective systems** ([EtTh], Cor. 2.19(ii); tentatively
IUT II, Prop. 1.5):
for any transition isomorphisms `γ`, the Frobenius-like projective system is isomorphic to the
natural projective system of étale-like model environments. -/
theorem frobSystem_isoModel [(PYdd.subgroupOf PY).FiniteIndex]
    (hlift : ∀ n, (autPYN aug ψ red hred hsurj k hker Kum hKumRed hle hψ hKum hη hηred hPY
      0).range ≤ (autPYN aug ψ red hred hsurj k hker Kum hKumRed hle hψ hKum hη hηred hPY n).range)
    (γ : ∀ n, MonoThetaEnv.Iso ((envF (Θ (n + 1)) (htf (n + 1))).reduce (k n))
      (envF (Θ n) (htf n))) :
    (frobSystem Θ htf aug ψ red hred hsurj k hker Kum hKumRed hle hψ hKum hη hηred hPY
      γ).IsoModel :=
  discreteRigidity_envF Θ htf aug ψ red hred hsurj k hker Kum hKumRed hle hψ hKum hη hηred hPY
    hPYn hPYddn ι hact hKumF hKumF' hKummer hlift _ fun _ => ⟨CategoryTheory.Iso.refl _⟩

end Tower

end TemperedFrobenioidData

end Frobenioid

end Iut

end
