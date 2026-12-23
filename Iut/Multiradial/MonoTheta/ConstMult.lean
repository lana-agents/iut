/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.Rigidity
import Iut.EtaleTheta.Env.Normalized
import Iut.EtaleTheta.ThetaValues

/-!
# Normalised multiples by constants at a fixed evaluation splitting
(MR23, step 3; **not** [EtTh], Cor. 2.19(iii))

The third step of MR23 (`Iut/Multiradial/ROADMAP.md` §6.4), after `MonoTheta/Env.lean` and
`MonoTheta/Rigidity.lean`. `EtaleTheta/Env/Normalized.lean` defines, for a mono-theta environment
`M` with a cyclotome `inc : μ → M.G`, an augmentation `pr : M.G → G_K` and an **evaluation
splitting** `E ≤ M.G` (a splitting over the decomposition group of an evaluation point), when
the theta datum of `M` is **normalised at `E`** (`MonoThetaEnv.IsNormalizedEnv`; [EtTh],
Thm. 1.10). Isomorphisms compatible with `inc` and `pr` preserve it when `E` is transported
(`MonoThetaEnv.Iso.isNormalizedEnv_iff`). This file applies it to the étale-like and
Frobenius-like environments `envD`, `envF` of `MonoTheta/Env.lean`.

## Main results

* `isNormalizedEnv_envD_iff`: for the étale-like environment `envD η` and the evaluation
  splitting `s^alg(x(G_K))` of an evaluation section `x`, normalisation is `IsNormalizedAt`
  (`Rigidity.lean`: `x^*η` is cohomologous to an element of `Kμ`).
* **`isNormalizedEnv_envD_mul_kummer_iff`** (normalised multiples by constants of `envD` with the
  evaluation splitting fixed; not Cor. 2.19(iii)): if `envD η` is normalised at `E = s^alg(x(G_K))`
  (`hn`), then the `K^×`-multiple `envD (η·(κ∘aug))` (isomorphic to `envD η` by
  `Env.kummerIso`) is normalised at
  the same `E` iff `κ` is cohomologous to an element of `Kμ`.
  **`isNormalizedEnv_envD_mul_kummer_unique`**: two normalised `K^×`-multiples differ by an
  element of `Kμ`, up to a coboundary. This part does not need `hn`. So the normalised
  `K^×`-multiples of the theta datum form at most one `Kμ`-coset, and exactly one under `hn`.
* `kummer_map_evalSplitF`, **`isNormalizedEnv_envF_iff`** (Frobenius-like side): let
  `evalSplitF x = s⊓-Π_N(x(G_K))`, the evaluation splitting of the Frobenioid. The Kummer
  isomorphism `kummer : envF ≅ envD` (IUT II, Prop. 1.3) maps it onto `s^alg(x(G_K))`. Hence
  `envF` is normalised at `evalSplitF x` iff the étale theta cocycle `η` is normalised at `x`.
  This uses `hKummer`, as `kummer` does.
* Coset algebra relative to `hEvalKummer` (this does **not** discharge `hn`; see below). Let
  `kum : K^× → (G_K → μ)` be an arbitrary homomorphism and suppose the restriction `x^*η` is
  cohomologous to `kum(Θ̈(i))` for a fixed `i` with `Θ̈(i) ≠ 0` (hypothesis `hEvalKummer`;
  `i` is not required to satisfy `i^2 = -1`). With `ThetaValues.normalized_iff`:
  `isNormalizedAt_mul_kummer_of_evalKummer`: the multiple `η·kum(c)` with
  `(c·Θ̈(i))^m = 1` is normalised for `Kμ = kum(μ_m)`;
  `isNormalizedAt_mul_kummer_rootOfUnity`: this holds in particular for
  `c = ζ·Θ̈(i)⁻¹`, `ζ^m = 1` (via `normalized_iff`);
  **`isNormalizedAt_mul_kummer_iff_of_evalKummer`**: `η·kum(c)` is normalised iff
  `kum(c·Θ̈(i))` is cohomologous to an element of `kum(μ_m)`.

## Not done (`TODO(MR23)`)

* Mochizuki constructs the evaluation splittings group-theoretically from the environment
  ([EtTh], Prop. 1.8, Cor. 2.19(iii)). Here `E` is extra datum: `s^alg(x(G_K))` on the étale
  side, `s⊓-Π_N(x(G_K))` on the Frobenius side, for a given section `x`. The results are
  therefore about the pair (environment, evaluation splitting), not yet about the environment
  alone. This is why we do not call them [EtTh], Cor. 2.19(iii).
* **`hn` is not discharged.** `hEvalKummer` is `hn` restated: for an abstract cocycle `η`, an
  arbitrary homomorphism `kum` (no Kummer property) and an arbitrary `i` (no `i^2 = -1`), it says
  `x^*η` is cohomologous to `kum(Θ̈(i))`. It is not [EtTh], Prop. 1.4(iii) or Thm. 1.10, which
  are statements about the genuine theta class. Discharging it needs MR15 Layer B: a genuine
  Kummer map and `thetaClassTemp` (cf. `exists_thetaClassTemp_points`, `ClassAtPoint`). It is
  recorded in `scripts/debts.txt`. Nothing in the repository consumes these results.
* Shell #25 (`MonoThetaKummer`, `LogLink/Thm311Rest.lean`) is not retired.
-/

noncomputable section

namespace Iut

open CategoryTheory SemidirectProduct

universe u

namespace Frobenioid

namespace TemperedFrobenioidData

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.MonoThetaEnv Model

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

-- TODO(MR23): construct the evaluation splittings group-theoretically from the environment
-- ([EtTh], Prop. 1.8, Cor. 2.19(iii)). `hn` is NOT discharged: `hEvalKummer` is `hn` restated
-- (abstract `η`, arbitrary `kum`, arbitrary `i`), and discharging it needs MR15 Layer B (a
-- genuine Kummer map and `thetaClassTemp`; cf. `exists_thetaClassTemp_points`).

/-! ### The étale-like environment -/

section Etale

variable {Gk μ : Type u} [Group Gk] [CommGroup μ] [TopologicalSpace μ] [DiscreteTopology μ]
  (aug : G →* Gk) (ψ : Gk →* MulAut μ) (Kum : Subgroup (Gk → μ))
  (hψ : IsOpen ((act aug ψ).ker : Set G)) (hKum : ∀ κ ∈ Kum, IsCocycle ψ κ)
  {PY PYdd : Subgroup G} (hle : PYdd ≤ PY) {x : Gk →* G} (hx : ∀ σ, x σ ∈ PYdd)
  (hxs : ∀ σ, aug (x σ) = σ) (Kμ : Subgroup (Gk → μ))

include hxs in
/-- **Normalisation of `envD` at the evaluation splitting is `IsNormalizedAt`**: the theta datum
of `envD η` is normalised at `s^alg(x(G_K))` iff `x^*η` is cohomologous to an element of `Kμ`. -/
theorem isNormalizedEnv_envD_iff {η : PYdd → μ} (hη : IsCocycle (actDD aug ψ PYdd) η) :
    IsNormalizedEnv (envD G aug ψ Kum hψ hKum hle hη) (inlY aug ψ PY) (prY aug ψ PY) Kμ
        (evalSplit aug ψ hle x hx) ↔
      IsNormalizedAt ψ x hx Kμ η :=
  isNormalizedEnv_modelEnv_iff aug ψ hle Kum hψ hKum hx hxs Kμ hη

include hxs in
/-- **Normalised multiples by constants for `envD` at a fixed evaluation splitting** (not
[EtTh], Cor. 2.19(iii)): if the theta datum of `envD η` is normalised at the evaluation
splitting `E = s^alg(x(G_K))` (hypothesis `hn`), then for a Kummer cocycle `κ ∈ Kum` the theta
datum of the `K^×`-multiple `envD (η·(κ∘aug))` (isomorphic to `envD η`, `Env.kummerIso`) is
normalised at the same `E` iff `κ` is cohomologous to an element of `Kμ`. -/
theorem isNormalizedEnv_envD_mul_kummer_iff {η : PYdd → μ}
    (hη : IsCocycle (actDD aug ψ PYdd) η)
    (hn : IsNormalizedEnv (envD G aug ψ Kum hψ hKum hle hη) (inlY aug ψ PY) (prY aug ψ PY) Kμ
      (evalSplit aug ψ hle x hx))
    {κ : Gk → μ} (hκ : κ ∈ Kum) :
    IsNormalizedEnv (envD G aug ψ Kum hψ hKum hle (isCocycle_mul_kummer hη (hKum κ hκ)))
        (inlY aug ψ PY) (prY aug ψ PY) Kμ (evalSplit aug ψ hle x hx) ↔
      ∃ κ' ∈ Kμ, Cohomologous ψ κ' κ := by
  rw [isNormalizedEnv_envD_iff aug ψ Kum hψ hKum hle hx hxs Kμ]
  exact isNormalizedAt_mul_kummer_iff_cohomologous_mem ψ hxs Kμ
    ((isNormalizedEnv_envD_iff aug ψ Kum hψ hKum hle hx hxs Kμ hη).1 hn) κ

include hxs in
/-- **Uniqueness of the normalised `K^×`-multiple up to `Kμ`**: if the `K^×`-multiples
`envD (η·(κ₁∘aug))` and `envD (η·(κ₂∘aug))` are both normalised at the evaluation splitting
`s^alg(x(G_K))`, then `κ₂·κ₁⁻¹` is cohomologous to an element of `Kμ`. -/
theorem isNormalizedEnv_envD_mul_kummer_unique {η : PYdd → μ}
    (hη : IsCocycle (actDD aug ψ PYdd) η) {κ₁ κ₂ : Gk → μ} (hκ₁ : κ₁ ∈ Kum) (hκ₂ : κ₂ ∈ Kum)
    (h₁ : IsNormalizedEnv (envD G aug ψ Kum hψ hKum hle (isCocycle_mul_kummer hη (hKum κ₁ hκ₁)))
      (inlY aug ψ PY) (prY aug ψ PY) Kμ (evalSplit aug ψ hle x hx))
    (h₂ : IsNormalizedEnv (envD G aug ψ Kum hψ hKum hle (isCocycle_mul_kummer hη (hKum κ₂ hκ₂)))
      (inlY aug ψ PY) (prY aug ψ PY) Kμ (evalSplit aug ψ hle x hx)) :
    ∃ κ' ∈ Kμ, Cohomologous ψ κ' (κ₂ * κ₁⁻¹) := by
  rw [isNormalizedEnv_envD_iff aug ψ Kum hψ hKum hle hx hxs Kμ] at h₁ h₂
  have he : (fun g : PYdd => (η g * κ₁ (aug g)) * (κ₂ * κ₁⁻¹) (aug g)) =
      fun g => η g * κ₂ (aug g) := by
    funext g
    rw [Pi.mul_apply, Pi.inv_apply, mul_mul_mul_comm, mul_inv_cancel, mul_one]
  rw [← isNormalizedAt_mul_kummer_iff_cohomologous_mem ψ hxs Kμ h₁ (κ₂ * κ₁⁻¹), he]
  exact h₂

end Etale

/-! ### The Frobenius-like environment -/

section Frobenius

variable {T : TemperedFrobenioidData G} (Θ : FrobThetaData T) (htf : Θ.NoTorsion)
  {Gk μ : Type u} [Group Gk] [CommGroup μ] [TopologicalSpace μ] [DiscreteTopology μ]
  (aug : G →* Gk) (ψ : Gk →* MulAut μ) (Kum : Subgroup (Gk → μ))
  (hψ : IsOpen ((act aug ψ).ker : Set G)) (hKum : ∀ κ ∈ Kum, IsCocycle ψ κ)
  (ι : Θ.mu ≃* μ)

/-- The cyclotome `μ ≅ μ_N(Y) ⊆ E^Π_N` of the Frobenius-like environment (through `ι`). -/
def incF : μ →* (envF Θ htf).G := Θ.inlE.comp ι.symm.toMonoidHom

/-- The augmentation `E^Π_N → G → G_K`, `(e, p) ↦ aug p`, of the Frobenius-like environment. -/
def prF : (envF Θ htf).G →* Gk := aug.comp ((MonoidHom.snd (Aut Θ.Y) G).comp Θ.EPi.subtype)

/-- **The Frobenius-like evaluation splitting** `s⊓-Π_N(x(G_K)) ⊆ E^Π_N`: the image under the
algebraic section of the Frobenioid of an evaluation section `x : G_K → Π_Ÿ`. -/
def evalSplitF (x : Gk →* G) (hx : ∀ σ, x σ ∈ Θ.PYdd) : Subgroup (envF Θ htf).G :=
  (Θ.sPi.comp (x.codRestrict Θ.PYdd hx)).range

variable
  (hact : ∀ (x : G) (m : Θ.mu), ((psiF Θ ψ ι (aug x) m : Θ.mu) : Aut Θ.Y) =
    sgp Θ.hs Θ.π Θ.hsfix x * m * (sgp Θ.hs Θ.π Θ.hsfix x)⁻¹)
  (hKumF : ∀ c : constRoots Θ.N Θ.Kcst, ∃ κ ∈ kumF Θ Kum ι,
    ∀ x, κ (aug x) = kapC Θ.hs Θ.π Θ.hsfix Θ.N Θ.Kcst Θ.hKfix htf c x)
  (hKumF' : ∀ κ ∈ kumF Θ Kum ι, ∃ c : constRoots Θ.N Θ.Kcst,
    ∀ x, κ (aug x) = kapC Θ.hs Θ.π Θ.hsfix Θ.N Θ.Kcst Θ.hKfix htf c x)
  {η : Θ.PYdd → μ} (hη : IsCocycle (actDD aug ψ Θ.PYdd) η)
  (hKummer : Cohomologous (actDD aug ψ Θ.PYdd) (etaF Θ ι) η)
  {x : Gk →* G} (hx : ∀ σ, x σ ∈ Θ.PYdd) (hxs : ∀ σ, aug (x σ) = σ) (Kμ : Subgroup (Gk → μ))

/-- **The Kummer isomorphism maps the Frobenius-like evaluation splitting onto the étale-like
one**: `kummer(s⊓-Π_N(x(G_K))) = s^alg(x(G_K))` (by `kummer_sPi`). -/
theorem kummer_map_evalSplitF :
    (evalSplitF Θ htf x hx).map
        (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e.toMulEquiv.toMonoidHom =
      evalSplit aug ψ Θ.hle x hx := by
  ext z
  constructor
  · rintro ⟨_, ⟨σ, rfl⟩, rfl⟩
    exact ⟨σ, (kummer_sPi Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer _).symm⟩
  · rintro ⟨σ, rfl⟩
    exact ⟨_, ⟨σ, rfl⟩, kummer_sPi Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer _⟩

include Kum hψ hKum hact hKumF hKumF' hη hKummer hxs in
/-- **Normalisation of the Frobenius-like environment** (towards [EtTh], Cor. 2.19(iii), on the
Frobenius-like side): the theta datum of `envF` is normalised at the Frobenius-like evaluation
splitting `s⊓-Π_N(x(G_K))` iff the étale theta cocycle `η` is normalised at `x`. The proof
transports along the Kummer isomorphism `kummer` (IUT II, Prop. 1.3), which uses `hKummer`. -/
theorem isNormalizedEnv_envF_iff :
    IsNormalizedEnv (envF Θ htf) (incF Θ htf ι) (prF Θ htf aug) Kμ (evalSplitF Θ htf x hx) ↔
      IsNormalizedAt ψ x hx Kμ η := by
  set f := kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer with hf
  have hinc : ∀ m, f.e (incF Θ htf ι m) = inlY aug ψ Θ.PY m := by
    intro m
    rw [show incF Θ htf ι m = (Θ.inlE (ι.symm m) : (envF Θ htf).G) from rfl, hf, kummer_inlE,
      MulEquiv.apply_symm_apply]
  have hpr : ∀ y, prY aug ψ Θ.PY (f.e y) = prF Θ htf aug y := fun y =>
    congrArg aug (kummer_e_right Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer y)
  have h := f.isNormalizedEnv_iff hinc hpr Kμ (evalSplitF Θ htf x hx)
  rw [hf, kummer_map_evalSplitF Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer hx] at h
  exact h.symm.trans (isNormalizedEnv_envD_iff aug ψ Kum hψ hKum Θ.hle hx hxs Kμ hη)

end Frobenius

/-! ### Coset algebra relative to `hEvalKummer` (`hn` is not discharged) -/

section Values

open TateCurvesTheta

variable {Gk μ : Type u} [Group Gk] [CommGroup μ] (aug : G →* Gk) (ψ : Gk →* MulAut μ)
  {PYdd : Subgroup G} {x : Gk →* G} {hx : ∀ σ, x σ ∈ PYdd} (hxs : ∀ σ, aug (x σ) = σ)
  {K : Type*} [NormedField K] (t : TateParameter K)
  /- A Kummer map `K^× → H¹(G_K, μ)`, on the level of cocycles. -/
  (kum : Kˣ →* (Gk → μ)) {i : Kˣ} (hi0 : etaleTheta t i ≠ 0)
  {η : PYdd → μ}
  /- **`hn` restated** (named input, not a theorem): the restriction `x^*η` of the abstract
  cocycle `η` is cohomologous to `kum(Θ̈(i))`, for an arbitrary `kum` and `i` (no `i^2 = -1`).
  Discharging it for the genuine class needs MR15 Layer B. -/
  (hEvalKummer : Cohomologous ψ (kum (Units.mk0 _ hi0)) (evalRes x hx η))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hxs hEvalKummer in
/-- **Normalised multiples under `hEvalKummer`** (coset algebra and `normalized_iff`; does not
discharge `hn`): under `hEvalKummer`, the multiple `η·kum(c)` with `(c·Θ̈(i))^m = 1` is
normalised at `x` with respect to the Kummer classes `kum(μ_m)` of the `m`-th roots of unity. -/
theorem isNormalizedAt_mul_kummer_of_evalKummer (m : ℕ) {c : Kˣ}
    (hc : ((c : K) * etaleTheta t i) ^ m = 1) :
    IsNormalizedAt ψ x hx ((rootsOfUnity m K).map kum) (fun g => η g * kum c (aug g)) := by
  refine ⟨kum (c * Units.mk0 _ hi0), ⟨_, (mem_rootsOfUnity' m _).2 ?_, rfl⟩, ?_⟩
  · rwa [Units.val_mul, Units.val_mk0]
  · rw [evalRes_mul_kummer hxs, map_mul, mul_comm]
    exact hEvalKummer.mul (Cohomologous.refl _)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hxs hEvalKummer in
/-- In particular (`ThetaValues.normalized_iff`), the multiples `η·kum(ζ·Θ̈(i)⁻¹)`, `ζ^m = 1`, are
normalised at `x` with respect to `kum(μ_m)`. -/
theorem isNormalizedAt_mul_kummer_rootOfUnity (m : ℕ) {ζ : Kˣ} (hζ : (ζ : K) ^ m = 1) :
    IsNormalizedAt ψ x hx ((rootsOfUnity m K).map kum)
      (fun g => η g * kum (ζ * (Units.mk0 _ hi0)⁻¹) (aug g)) := by
  refine isNormalizedAt_mul_kummer_of_evalKummer aug ψ hxs t kum hi0 hEvalKummer m ?_
  rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
  exact (normalized_iff t hi0 m _).2 ⟨ζ, hζ, rfl⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] in
include hxs hEvalKummer in
/-- **Characterisation of the normalised multiples under `hEvalKummer`** (coset algebra; not
rigidity of multiples by constants): under `hEvalKummer`, `η·kum(c)` is normalised at `x`
with respect to `kum(μ_m)` iff `kum(c·Θ̈(i))` is cohomologous to an element of `kum(μ_m)`. -/
theorem isNormalizedAt_mul_kummer_iff_of_evalKummer (m : ℕ) (c : Kˣ) :
    IsNormalizedAt ψ x hx ((rootsOfUnity m K).map kum) (fun g => η g * kum c (aug g)) ↔
      ∃ κ' ∈ (rootsOfUnity m K).map kum, Cohomologous ψ κ' (kum (c * Units.mk0 _ hi0)) := by
  -- the normalised multiple `η·kum(Θ̈(i)⁻¹)`
  have hn := isNormalizedAt_mul_kummer_rootOfUnity aug ψ hxs t kum hi0 hEvalKummer m
    (ζ := 1) (by simp)
  have he : (fun g : PYdd => (η g * kum (1 * (Units.mk0 _ hi0)⁻¹) (aug g)) *
      kum (c * Units.mk0 _ hi0) (aug g)) = fun g => η g * kum c (aug g) := by
    funext g
    rw [one_mul, mul_assoc, ← Pi.mul_apply (kum _), ← map_mul, mul_comm c, ← mul_assoc,
      inv_mul_cancel, one_mul]
  rw [← he]
  exact isNormalizedAt_mul_kummer_iff_cohomologous_mem ψ hxs _ hn _

end Values

end TemperedFrobenioidData

end Frobenioid

end Iut

end
