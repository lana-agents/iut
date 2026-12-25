/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.Lift
import Iut.EtaleTheta.Env.ThetaTower
import Iut.EtaleTheta.Env.Transport

/-!
# The mono-theta environment of `Π^tp_X` ([EtTh], Cor. 2.18(i), (ii), (iv); MR15 Layer B)

[EtTh], Cor. 2.18(ii) asserts that the mono-theta environment `M^Θ_N(Π^•)` is constructed from any
topological group `Π^•` isomorphic to `Π^tp_X̲` by a *functorial group-theoretic algorithm*, and
Cor. 2.18(iv) that every isomorphism `Π^•_α ≅ Π^•_β` lifts to an isomorphism of the environments.
As in `Env/Transport.lean`, we separate the formal part of such an algorithm from its content.

**The algorithm (formal).** For a reference theta setting on `PX` (`Env/Model.lean`) and a
topological group `P` with an isomorphism `e : P ≃ₜ* PX`, the theta setting is transported to `P`
(`pullAug`, `pullSub`, `pullEtaT`) and `envOf e` is the model environment of the transported
setting. `monoThetaEnv P hP` uses a chosen isomorphism (`hP : Nonempty (P ≃ₜ* PX)`). It is
isomorphic to the reference model, along `e` (`envOfIso`, `monoThetaEnv_equiv`). This part is
proved and does not use any hypothesis, but it says nothing about the choice of `e`.

**The content (functoriality, Cor. 2.18(ii), (iv)).** The construction is independent of `e` and
functorial in all isomorphisms `f : P ≃ₜ* P'` (an isomorphism of environments lying over `f`,
`exists_iso_envOf`, `exists_iso_monoThetaEnv`) **if and only if** every automorphism of the
topological group `PX` lifts to an automorphism of the reference model environment lying over
it (`AutLiftsToEnv`; `autLiftsToEnv_iff_functorial`). So the content of Cor. 2.18(ii) for the
genuine `Π^tp_X` is exactly the Prop `AutLiftsToEnv` for the genuine theta setting. A sufficient
condition in terms of the theta class (`ThetaAutLift`: every automorphism of `PX` preserves
`Π_Y`, `Π_Ÿ`, the Kummer cocycles and maps the class of `η` to itself up to a Kummer class and an
admissible shift, [EtTh] Cor. 2.18(i) + Thm. 1.6 / Cor. 2.19(iii)) is
`autLiftsToEnv_of_thetaAutLift` (from `exists_aut_autPY_eq`, `Env/Lift.lean`).

**The genuine environment** (`X = E_q ∖ {O}`, `Δ_Θ`, the setting of `Env/ThetaSystem.lean`):
`monoThetaEnvTemp T hL n x P hP` for `P ≅ Π^tp_X` and `x ∈ H¹(Π^tp_Ÿ, μ_n)` (the étale theta
class `thetaClassTemp`), `monoThetaEnvTemp_equiv : monoThetaEnvTemp … ≅ thetaEnv T hL n x`
(the model environment), `monoThetaEnvTemp_self` (`P = Π^tp_X`). Functoriality
(`exists_iso_monoThetaEnvTemp`) is conditional on the named debt `TempThetaAutLift`
(`AutLiftsToEnv` for the genuine setting: [EtTh] Cor. 2.18(iv), surjectivity, for `Π^tp_X`).
Rigidity of the genuine environments: cyclotomic rigidity `cyclotomicRigidity_monoThetaEnvTemp`
([EtTh] Cor. 2.19(i)) and discrete rigidity `discreteRigidity_monoThetaEnvTemp` (Cor. 2.19(ii)),
transported from `cyclotomicRigidity_thetaEnv` and `discreteRigidity_thetaEnv` with the same
named hypotheses. Constant multiple rigidity (Cor. 2.19(iii)) is **not** proved here (the
evaluation splitting is still a datum, `Env/Normalized.lean`), and `hn` (with its restatement in
`MonoTheta/ConstMult.lean`) is not discharged.
-/

open scoped commutatorElement

open CategoryTheory AlgebraicGeometry Polynomial Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TateParameter WeierstrassCurve.Affine
open TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

universe u

namespace Iut.EtaleTheta.Env

open SemidirectProduct

/-! ### Transport of the theta setting along an isomorphism -/

section Pull

variable {PX G μ : Type u} [Group PX] [Group G] [CommGroup μ] [TopologicalSpace PX]
  [IsTopologicalGroup PX] [TopologicalSpace μ] [DiscreteTopology μ]
  (aug : PX →* G) (ψ : G →* MulAut μ) (Kum : Subgroup (G → μ)) {PY PYdd : Subgroup PX}
  (hle : PYdd ≤ PY) (hψ : IsOpen ((act aug ψ).ker : Set PX)) (hKum : ∀ κ ∈ Kum, IsCocycle ψ κ)
  {η : PYdd → μ} (hη : IsCocycle (actDD aug ψ PYdd) η)
  {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (e : P ≃ₜ* PX)

/-- The augmentation of `P` transported along `e : P ≃ₜ* PX`. -/
def pullAug : P →* G := aug.comp e.toMulEquiv.toMonoidHom

omit [IsTopologicalGroup PX] [IsTopologicalGroup P] in
@[simp] lemma pullAug_apply (x : P) : pullAug aug e x = aug (e x) := rfl

/-- A subgroup of `PX` transported to `P` along `e` (`transportSub`). -/
abbrev pullSub (S : Subgroup PX) : Subgroup P := transportSub S e

omit [IsTopologicalGroup PX] [IsTopologicalGroup P] in
lemma pullSub_mono {S S' : Subgroup PX} (h : S ≤ S') : pullSub e S ≤ pullSub e S' :=
  Subgroup.comap_mono h

omit [IsTopologicalGroup PX] [TopologicalSpace μ] [DiscreteTopology μ] [IsTopologicalGroup P] in
include hψ in
lemma isOpen_ker_pull : IsOpen ((act (pullAug aug e) ψ).ker : Set P) := by
  have : ((act (pullAug aug e) ψ).ker : Set P) = e ⁻¹' ((act aug ψ).ker : Set PX) :=
    Set.ext fun _ => Iff.rfl
  rw [this]
  exact hψ.preimage e.continuous

/-- The cocycle `η ∘ e` on the transported `Π_Ÿ`. -/
def pullEtaT (η : PYdd → μ) (g : pullSub e PYdd) : μ := η ⟨e g, g.2⟩

omit [IsTopologicalGroup PX] [TopologicalSpace μ] [DiscreteTopology μ] [IsTopologicalGroup P] in
include hη in
lemma isCocycle_pullEtaT :
    IsCocycle (actDD (pullAug aug e) ψ (pullSub e PYdd)) (pullEtaT e η) := by
  intro g h
  have e1 := hη ⟨e g, g.2⟩ ⟨e h, h.2⟩
  have hgh : (⟨e ((g * h : pullSub e PYdd) : P), (g * h).2⟩ : PYdd) =
      ⟨e g, g.2⟩ * ⟨e h, h.2⟩ :=
    Subtype.ext (map_mul e (g : P) (h : P))
  change η ⟨e ((g * h : pullSub e PYdd) : P), (g * h).2⟩ =
    η ⟨e g, g.2⟩ * ψ (aug (e g)) (η ⟨e h, h.2⟩)
  rw [hgh, e1]
  rfl

/-- **The mono-theta environment of `P` along `e : P ≃ₜ* PX`**: the model environment
([EtTh], Def. 2.13(ii)) of the theta setting transported to `P`. -/
def envOf : MonoThetaEnv.{u} :=
  modelEnv (pullAug aug e) ψ Kum (pullSub_mono e hle) (isOpen_ker_pull aug ψ hψ e) hKum
    (isCocycle_pullEtaT aug ψ hη e)

omit [TopologicalSpace μ] [DiscreteTopology μ] in
lemma kumMap_refl_map : Kum.map (kumMap (MulEquiv.refl G) (MulEquiv.refl μ)) = Kum := by
  have : kumMap (MulEquiv.refl G) (MulEquiv.refl μ) = MonoidHom.id (G → μ) :=
    MonoidHom.ext fun _ => rfl
  rw [this, Subgroup.map_id]

/-- **`envOf e` is isomorphic to the reference model**, along `e` (`mapIso`). -/
def envOfIso :
    MonoThetaEnv.Iso (envOf aug ψ Kum hle hψ hKum hη e) (modelEnv aug ψ Kum hle hψ hKum hη) :=
  mapIso (aug := pullAug aug e) (ψ := ψ) (aug' := aug) (ψ' := ψ) (PY := pullSub e PY) (PY' := PY)
    (Kum := Kum) (Kum' := Kum) (PYdd := pullSub e PYdd) (PYdd' := PYdd)
    (η := pullEtaT e η) (η' := η)
    e (MulEquiv.refl G) (MulEquiv.refl μ) (fun _ => rfl) (fun _ _ => rfl) (fun _ => Iff.rfl)
    hKum hKum (kumMap_refl_map Kum) (pullSub_mono e hle) hle (fun _ => Iff.rfl)
    (isOpen_ker_pull aug ψ hψ e) hψ (isCocycle_pullEtaT aug ψ hη e) hη (fun _ => rfl)

/-- The underlying isomorphism of `Π_Y[μ]`-groups of an isomorphism between environments of the
form `envOf`, with explicit types. -/
abbrev envOfE {P' : Type u} [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
    {e' : P' ≃ₜ* PX}
    (i : MonoThetaEnv.Iso (envOf aug ψ Kum hle hψ hKum hη e) (envOf aug ψ Kum hle hψ hKum hη e')) :
    envY (pullAug aug e) ψ (pullSub e PY) ≃* envY (pullAug aug e') ψ (pullSub e' PY) :=
  i.e.toMulEquiv

/-- The underlying automorphism of `Π_Y[μ]` of an automorphism of the model environment, with
explicit types. -/
abbrev modelE (a : MonoThetaEnv.Iso (modelEnv aug ψ Kum hle hψ hKum hη)
    (modelEnv aug ψ Kum hle hψ hKum hη)) : envY aug ψ PY ≃* envY aug ψ PY :=
  a.e.toMulEquiv

/-- `envOfIso` lies over `e`. -/
lemma rightPY_envOfIso (z : envY (pullAug aug e) ψ (pullSub e PY)) :
    (rightPY aug ψ PY ((envOfIso aug ψ Kum hle hψ hKum hη e).e z) : PX) =
      e (rightPY (pullAug aug e) ψ (pullSub e PY) z : P) :=
  rfl

/-- The inverse of `envOfIso` lies over `e⁻¹`. -/
lemma rightPY_envOfIso_symm (w : envY aug ψ PY) :
    (rightPY (pullAug aug e) ψ (pullSub e PY) ((envOfIso aug ψ Kum hle hψ hKum hη e).symm.e w) :
      P) = e.symm (rightPY aug ψ PY w : PX) :=
  rfl

/-- **The mono-theta environment of a topological group isomorphic to `PX`**: `envOf` along the
chosen isomorphism `hP.some`, i.e. the reference model transported to `P`.

**By construction, not the algorithm of [EtTh] Cor. 2.18(ii).** Nothing (not `Π_Y`, `Π_Ÿ`, the
augmentation, the cyclotome or the class) is reconstructed from the group structure of `P`. The
content of Cor. 2.18(ii) (independence of the choice, functoriality) is
`exists_iso_monoThetaEnv`, under the debt `AutLiftsToEnv`. -/
def monoThetaEnv (hP : Nonempty (P ≃ₜ* PX)) : MonoThetaEnv.{u} :=
  envOf aug ψ Kum hle hψ hKum hη hP.some

/-- **`monoThetaEnv P ≅ modelEnv`** (for every `P` isomorphic to `PX`). Holds by construction
(`mapIso` with `rfl` compatibilities): `monoThetaEnv P` is the reference model transported along
`hP.some`, and nothing is reconstructed from `P`. It is not the content of [EtTh] Cor. 2.18(ii),
which is the debt `AutLiftsToEnv`. -/
def monoThetaEnv_equiv (hP : Nonempty (P ≃ₜ* PX)) :
    MonoThetaEnv.Iso (monoThetaEnv aug ψ Kum hle hψ hKum hη hP)
      (modelEnv aug ψ Kum hle hψ hKum hη) :=
  envOfIso aug ψ Kum hle hψ hKum hη hP.some

end Pull

/-! ### Functoriality: the content of Cor. 2.18(ii), (iv) -/

section Functorial

variable {PX G μ : Type u} [Group PX] [Group G] [CommGroup μ] [TopologicalSpace PX]
  [IsTopologicalGroup PX] [TopologicalSpace μ] [DiscreteTopology μ]
  (aug : PX →* G) (ψ : G →* MulAut μ) (Kum : Subgroup (G → μ)) {PY PYdd : Subgroup PX}
  (hle : PYdd ≤ PY) (hψ : IsOpen ((act aug ψ).ker : Set PX)) (hKum : ∀ κ ∈ Kum, IsCocycle ψ κ)
  {η : PYdd → μ} (hη : IsCocycle (actDD aug ψ PYdd) η)

/-- **Automorphisms of `PX` lift to the model environment** ([EtTh], Cor. 2.18(iv), surjectivity
of `Aut(M) → Aut(Π_X)`, for the reference theta setting): for every automorphism `α` of the
topological group `PX` there is an automorphism of the model environment lying over `α` (on
`Π_Y[μ] ↠ Π_Y`). By `autLiftsToEnv_iff_functorial` this is equivalent to the functoriality of
the algorithm `envOf`. -/
def AutLiftsToEnv : Prop :=
  ∀ α : PX ≃ₜ* PX, ∃ a : MonoThetaEnv.Iso (modelEnv aug ψ Kum hle hψ hKum hη)
      (modelEnv aug ψ Kum hle hψ hKum hη),
    ∀ w : envY aug ψ PY, (rightPY aug ψ PY (modelE aug ψ Kum hle hψ hKum hη a w) : PX) =
      α (rightPY aug ψ PY w)

variable {aug ψ Kum hle hψ hKum hη}
variable {P P' : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group P']
  [TopologicalSpace P'] [IsTopologicalGroup P']

/-- **Functoriality of `envOf`** ([EtTh], Cor. 2.18(ii), (iv)) under `AutLiftsToEnv`: every
isomorphism `f : P ≃ₜ* P'` lifts to an isomorphism `envOf e ≅ envOf e'` lying over `f`, for any
choices `e`, `e'`. -/
theorem exists_iso_envOf (hlift : AutLiftsToEnv aug ψ Kum hle hψ hKum hη) (f : P ≃ₜ* P')
    (e : P ≃ₜ* PX) (e' : P' ≃ₜ* PX) :
    ∃ i : MonoThetaEnv.Iso (envOf aug ψ Kum hle hψ hKum hη e) (envOf aug ψ Kum hle hψ hKum hη e'),
      ∀ z, (rightPY (pullAug aug e') ψ (pullSub e' PY) (envOfE aug ψ Kum hle hψ hKum hη e i z) :
        P') = f (rightPY (pullAug aug e) ψ (pullSub e PY) z : P) := by
  obtain ⟨a, ha⟩ := hlift ((e.symm.trans f).trans e')
  refine ⟨(envOfIso aug ψ Kum hle hψ hKum hη e).trans
    (a.trans (envOfIso aug ψ Kum hle hψ hKum hη e').symm), fun z => ?_⟩
  change (rightPY (pullAug aug e') ψ (pullSub e' PY) ((envOfIso aug ψ Kum hle hψ hKum hη e').symm.e
    (modelE aug ψ Kum hle hψ hKum hη a ((envOfIso aug ψ Kum hle hψ hKum hη e).e z))) : P') = _
  rw [rightPY_envOfIso_symm, ha, rightPY_envOfIso]
  change e'.symm (e' (f (e.symm (e _)))) = _
  rw [ContinuousMulEquiv.symm_apply_apply, ContinuousMulEquiv.symm_apply_apply]

/-- **Independence of the choice** ([EtTh], Cor. 2.18(ii)): under `AutLiftsToEnv`, the
environments along two isomorphisms `e, e' : P ≃ₜ* PX` are isomorphic over the identity of `P`. -/
theorem exists_iso_envOf_indep (hlift : AutLiftsToEnv aug ψ Kum hle hψ hKum hη)
    (e e' : P ≃ₜ* PX) :
    ∃ i : MonoThetaEnv.Iso (envOf aug ψ Kum hle hψ hKum hη e) (envOf aug ψ Kum hle hψ hKum hη e'),
      ∀ z, (rightPY (pullAug aug e') ψ (pullSub e' PY) (envOfE aug ψ Kum hle hψ hKum hη e i z) :
        P) = (rightPY (pullAug aug e) ψ (pullSub e PY) z : P) :=
  exists_iso_envOf hlift (ContinuousMulEquiv.refl P) e e'

/-- **Functoriality of `monoThetaEnv`** ([EtTh], Cor. 2.18(ii), (iv)) under `AutLiftsToEnv`. -/
theorem exists_iso_monoThetaEnv (hlift : AutLiftsToEnv aug ψ Kum hle hψ hKum hη)
    (hP : Nonempty (P ≃ₜ* PX)) (hP' : Nonempty (P' ≃ₜ* PX)) (f : P ≃ₜ* P') :
    ∃ i : MonoThetaEnv.Iso (monoThetaEnv aug ψ Kum hle hψ hKum hη hP)
      (monoThetaEnv aug ψ Kum hle hψ hKum hη hP'),
      ∀ z, (rightPY (pullAug aug hP'.some) ψ (pullSub hP'.some PY)
        (envOfE aug ψ Kum hle hψ hKum hη hP.some i z) : P') =
          f (rightPY (pullAug aug hP.some) ψ (pullSub hP.some PY) z : P) :=
  exists_iso_envOf hlift f hP.some hP'.some

/-- **`AutLiftsToEnv` is equivalent to the functoriality of the algorithm**: it holds iff every
automorphism `α` of `PX` lifts to an automorphism of `envOf (refl)` lying over `α`. So the named
debt `TempThetaAutLift` below asks for exactly the content of [EtTh], Cor. 2.18(ii), (iv). -/
theorem autLiftsToEnv_iff_functorial :
    AutLiftsToEnv aug ψ Kum hle hψ hKum hη ↔ ∀ α : PX ≃ₜ* PX,
      ∃ i : MonoThetaEnv.Iso (envOf aug ψ Kum hle hψ hKum hη (ContinuousMulEquiv.refl PX))
        (envOf aug ψ Kum hle hψ hKum hη (ContinuousMulEquiv.refl PX)),
      ∀ z, (rightPY (pullAug aug (ContinuousMulEquiv.refl PX)) ψ
        (pullSub (ContinuousMulEquiv.refl PX) PY)
        (envOfE aug ψ Kum hle hψ hKum hη (ContinuousMulEquiv.refl PX) i z) : PX) =
          α (rightPY (pullAug aug (ContinuousMulEquiv.refl PX)) ψ
            (pullSub (ContinuousMulEquiv.refl PX) PY) z : PX) := by
  constructor
  · intro hlift α
    exact exists_iso_envOf hlift α _ _
  · intro h α
    obtain ⟨i, hi⟩ := h α
    refine ⟨((envOfIso aug ψ Kum hle hψ hKum hη (ContinuousMulEquiv.refl PX)).symm.trans i).trans
      (envOfIso aug ψ Kum hle hψ hKum hη (ContinuousMulEquiv.refl PX)), fun w => ?_⟩
    exact hi ((envOfIso aug ψ Kum hle hψ hKum hη (ContinuousMulEquiv.refl PX)).symm.e w)

/-- **`AutLiftsToEnv` contains [EtTh], Cor. 2.18(i) for `Π_Y`**: if every automorphism of `PX`
lifts to the model environment, then `Π_Y` is preserved by every automorphism of `PX`
(`IsCharacteristicT`), so `pullSub e PY` does not depend on `e` (`transportSub_indep`). -/
theorem isCharacteristicT_of_autLiftsToEnv (h : AutLiftsToEnv aug ψ Kum hle hψ hKum hη) :
    IsCharacteristicT PY := by
  have key : ∀ α : PX ≃ₜ* PX, ∀ y ∈ PY, α y ∈ PY := by
    intro α y hy
    obtain ⟨a, ha⟩ := h α
    have h1 : (rightPY aug ψ PY (modelE aug ψ Kum hle hψ hKum hη a (salg aug ψ PY ⟨y, hy⟩)) :
        PX) = α y := ha _
    exact h1 ▸ (rightPY aug ψ PY (modelE aug ψ Kum hle hψ hKum hη a (salg aug ψ PY ⟨y, hy⟩))).2
  intro α
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    exact key α y hy
  · intro y hy
    exact ⟨α.symm y, key α.symm y hy, α.apply_symm_apply y⟩

/-- **A sufficient condition in terms of the theta class** ([EtTh], Cor. 2.18(i) and the
rigidity of the theta class, Thm. 1.6 / Cor. 2.19(iii)): every automorphism `α` of `PX`, with
compatible automorphisms `σ` of `G` and `u` of `μ`, preserves `Π_Y`, `Π_Ÿ` and the Kummer
cocycles and maps the class of `η` to the class of `η · κ · δ⁻¹` for a Kummer cocycle `κ` and an
admissible shift `δ` (the hypotheses of `exists_aut_autPY_eq`). Not assumed anywhere; it implies
`AutLiftsToEnv` (`autLiftsToEnv_of_thetaAutLift`). -/
def ThetaAutLift (aug : PX →* G) (ψ : G →* MulAut μ) (Kum : Subgroup (G → μ))
    {PY PYdd : Subgroup PX} [PY.Normal] (hle : PYdd ≤ PY) (η : PYdd → μ) : Prop :=
  ∀ α : PX ≃ₜ* PX, ∃ (σ : G ≃* G) (u : μ ≃* μ) (_ : ∀ x, aug (α x) = σ (aug x))
    (_ : ∀ g m, u (ψ g m) = ψ (σ g) (u m)) (hPYdd : ∀ x, α x ∈ PYdd ↔ x ∈ PYdd),
    (∀ x, α x ∈ PY ↔ x ∈ PY) ∧ Kum.map (kumMap σ u) = Kum ∧
    ∃ κ ∈ Kum, ∃ δY : PY → μ, IsCocycle (actY aug ψ PY) δY ∧ Continuous δY ∧
      ShiftConj aug ψ Kum δY ∧
      Cohomologous (actDD aug ψ PYdd) (fun g => η g * κ (aug g) * (resDD hle δY g)⁻¹)
        (pullEta α u hPYdd η)

/-- **`ThetaAutLift` implies `AutLiftsToEnv`** (via `exists_aut_autPY_eq` and the fact that
automorphisms of topological groups of `Π_Y[μ]` preserve `μ`, `preservesMu_autE`), for finite
`μ`, normal `Π_Y` with `TempSlim Π_Y` and continuous Kummer cocycles. -/
theorem autLiftsToEnv_of_thetaAutLift [Finite μ] [PY.Normal]
    (hPYfi : Iut.EtaleTheta.TempSlim PY)
    (hKc : ∀ κ ∈ Kum, Continuous fun g : PX => κ (aug g))
    (h : ThetaAutLift aug ψ Kum hle η) : AutLiftsToEnv aug ψ Kum hle hψ hKum hη := by
  intro α
  obtain ⟨σ, u, haug, hu, hPYdd, hPY, hKumMap, κ, hκ, δY, hδY, hδc, hconj, hcoh⟩ := h α
  obtain ⟨a, ha⟩ := exists_aut_autPY_eq α σ u haug hu hPYdd hKum hKc hle hψ hη hPYfi hPY hKumMap
    hκ hδY hδc hconj hcoh
  refine ⟨MonoThetaEnv.homIso a.hom, fun w => ?_⟩
  rw [rightPY_apply aug ψ (apply_mem_range_inlY_iff aug ψ hψ hPYfi (MonoThetaEnv.homIso a.hom).e)]
  exact ha (rightPY aug ψ PY w)

end Functorial

/-! ### The genuine mono-theta environment of `Π^tp_X` -/

section Genuine

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} {ht : Transcendental k t}
  [IsGalois (K₀ k t) Ω] [CharZero k] [IsAlgClosed Ω]
  {LX : IntermediateField (K₀ k t) Ω} {hLX : IsOpen (LX.fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω))}
  {O : ValuationSubring k} {V : ValuationSubring Ω} {hV : V.comap (algebraMap k Ω) = O}
  {T : TemperedFundamentalGroups.TateObject.Data O (fieldData ht LX hLX).R}
  {L : ℕ → IntermediateField (K₀ k t) Ω}
  {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω))}
  [hX : ∀ j, Fact (LX ≤ L j)]

local notation "DXg" => fieldData ht LX hLX
local notation "PXg" => TempPi (fieldData ht LX hLX) O V hV
local notation "augg" => augT (fieldData ht LX hLX) O V hV
set_option quotPrecheck false in
local notation "PYg" => Iut.EtaleTheta.TateObject.piY
  (A := (fieldData ht LX hLX).A) T V hV
local notation "PYddg" => piYddotX V hV T hL

variable (n : ℕ) [NeZero n]

variable (T hL) in
/-- **The mono-theta environment of a topological group `P` isomorphic to `Π^tp_X`**
(`X = E_q ∖ {O}`, `Δ_Θ`; MR15 Layer B), for a class `x ∈ H¹(Π^tp_Ÿ, μ_n)` (for the theta
environment: the étale theta class `thetaClassTemp η n` of MR14): `monoThetaEnv` of the genuine
theta setting of `Env/ThetaSystem.lean`.

**By construction, not the algorithm of [EtTh] Cor. 2.18(ii).** This is the reference model
transported along the chosen isomorphism `hP.some`; nothing (not `Π_Y`, `Π_Ÿ`, the cyclotome or the
class `x`) is reconstructed from `P`. The content of Cor. 2.18(ii) is the debt
`TempThetaAutLift`. -/
def monoThetaEnvTemp (x : ContH1 PYddg (Mu n Ω)) (P : Type u) [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] (hP : Nonempty (P ≃ₜ* PXg)) : MonoThetaEnv.{u} :=
  monoThetaEnv augg (psiMu n) (contCocycles (psiMu n)) (piYddotX_le_piY T hL)
    (isOpen_ker_act_augT DXg O V hV n) (isCocycle_of_mem_contCocycles _)
    (isCocycle_repCocycle_theta n x) hP

/-- **`monoThetaEnvTemp P ≅ thetaEnv`** for the genuine theta setting: the environment is
isomorphic to the model environment `thetaEnv` of the class `x`. Holds by construction (`mapIso`
with `rfl` compatibilities), since `monoThetaEnvTemp` is the model transported along `hP.some`;
nothing is reconstructed from `P`. The content of [EtTh] Cor. 2.18(ii) is the debt
`TempThetaAutLift`. -/
def monoThetaEnvTemp_equiv (x : ContH1 PYddg (Mu n Ω)) (P : Type u) [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] (hP : Nonempty (P ≃ₜ* PXg)) :
    MonoThetaEnv.Iso (monoThetaEnvTemp T hL n x P hP) (thetaEnv T hL n x) :=
  monoThetaEnv_equiv augg (psiMu n) (contCocycles (psiMu n)) (piYddotX_le_piY T hL)
    (isOpen_ker_act_augT DXg O V hV n) (isCocycle_of_mem_contCocycles _)
    (isCocycle_repCocycle_theta n x) hP

/-- **`monoThetaEnvTemp` at `P = Π^tp_X` with `e = refl` is isomorphic to `thetaEnv`.** This is the
model transported along the identity, so it is true by construction and carries no content beyond
`monoThetaEnvTemp_equiv`. It does **not** discharge shell #28 or the MR15 "Done when" item
`monoThetaEnv_equiv`: nothing is reconstructed from `Π^tp_X`, and the class `x` is an input. The
content of [EtTh] Cor. 2.18(ii) is the debt `TempThetaAutLift`. -/
def monoThetaEnvTemp_self (x : ContH1 PYddg (Mu n Ω)) :
    MonoThetaEnv.Iso (monoThetaEnvTemp T hL n x PXg ⟨ContinuousMulEquiv.refl _⟩)
      (thetaEnv T hL n x) :=
  monoThetaEnvTemp_equiv n x PXg ⟨ContinuousMulEquiv.refl _⟩

variable (T hL) in
/-- **Named debt (MR15 Layer B): [EtTh], Cor. 2.18(iv), surjectivity, for `Π^tp_X`**: every
automorphism of the topological group `Π^tp_X` lifts to an automorphism of the model environment
`thetaEnv T hL n x` lying over it. By `autLiftsToEnv_iff_functorial` this is exactly the
functoriality of the algorithm `monoThetaEnvTemp` ([EtTh], Cor. 2.18(ii)). In [EtTh] it rests
on Cor. 2.18(i) (`Π^tp_Y`, `Π^tp_Ÿ` characteristic: Prop. 2.4, [SemiAnbd]), [AbsAnab] Lemma 1.3.8
(`Δ` and the cyclotomic character are preserved) and the rigidity of the étale theta class
(Thm. 1.6, Cor. 2.19(iii)); `autLiftsToEnv_of_thetaAutLift` reduces it to the class-level form
`ThetaAutLift`.

**Scope.** This is a statement about a given class `x`. It is intended (expected true) only for
`x` = the étale theta class `thetaClassTemp`. For a general `x` it is expected false (an
automorphism of `Π^tp_X` has no reason to preserve an arbitrary class), which makes the
conditional theorems vacuous for that `x`. [EtTh] Cor. 2.18 is stated for `X̲` and `l·Δ_Θ`; the
`X` / `Δ_Θ` form here is an adaptation, whose truth is plausible but unverified. -/
def TempThetaAutLift (x : ContH1 PYddg (Mu n Ω)) : Prop :=
  AutLiftsToEnv augg (psiMu n) (contCocycles (psiMu n)) (piYddotX_le_piY T hL)
    (isOpen_ker_act_augT DXg O V hV n) (isCocycle_of_mem_contCocycles _)
    (isCocycle_repCocycle_theta n x)

/-- **The debt `TempThetaAutLift` contains [EtTh], Cor. 2.18(i) for `Π^tp_Y`**: under it,
`Π^tp_Y` is preserved by every automorphism of the topological group `Π^tp_X`. -/
theorem isCharacteristicT_piY_of_tempThetaAutLift {x : ContH1 PYddg (Mu n Ω)}
    (hlift : TempThetaAutLift T hL n x) : IsCharacteristicT PYg :=
  isCharacteristicT_of_autLiftsToEnv hlift

/-- **Functoriality of the genuine environment** ([EtTh], Cor. 2.18(ii), (iv)) under the debt
`TempThetaAutLift`: every isomorphism `f : P ≃ₜ* P'` of groups isomorphic to `Π^tp_X` lifts to an
isomorphism `monoThetaEnvTemp P ≅ monoThetaEnvTemp P'` lying over `f`. -/
theorem exists_iso_monoThetaEnvTemp {x : ContH1 PYddg (Mu n Ω)}
    (hlift : TempThetaAutLift T hL n x) {P P' : Type u} [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [Group P'] [TopologicalSpace P'] [IsTopologicalGroup P']
    (hP : Nonempty (P ≃ₜ* PXg)) (hP' : Nonempty (P' ≃ₜ* PXg)) (f : P ≃ₜ* P') :
    ∃ i : MonoThetaEnv.Iso (monoThetaEnvTemp T hL n x P hP) (monoThetaEnvTemp T hL n x P' hP'),
      ∀ z, (rightPY (pullAug augg hP'.some) (psiMu n) (pullSub hP'.some PYg)
        (envOfE augg (psiMu n) (contCocycles (psiMu n)) (piYddotX_le_piY T hL)
          (isOpen_ker_act_augT DXg O V hV n) (isCocycle_of_mem_contCocycles _)
          (isCocycle_repCocycle_theta n x) hP.some i z) : P') =
        f (rightPY (pullAug augg hP.some) (psiMu n) (pullSub hP.some PYg) z : P) :=
  exists_iso_monoThetaEnv hlift hP hP' f

/-- **[EtTh], Cor. 2.19(i) (cyclotomic rigidity) for the genuine environment**: for any `M`
isomorphic to `monoThetaEnvTemp P` (through `f`) and input subgroups corresponding, along
`f` followed by `monoThetaEnvTemp_equiv`, to those of the model, the algorithmic isomorphism of
cyclotomes is `s^alg(l) ↦ x(l)⁻¹`. Same named hypotheses as `cyclotomicRigidity_thetaEnv`. -/
theorem cyclotomicRigidity_monoThetaEnvTemp (hPY : Iut.EtaleTheta.TempSlim PYg)
    (hG : ∀ τ : Gk k Ω, (∀ σ, τ * σ = σ * τ) → τ = 1)
    (hsurj : ∀ σ : Gk k Ω, ∃ h ∈ PYg, augg h = σ)
    (hLgen : Subgroup.closure {c | c ∈ thetaL T hL ∧ ∃ a b, augg a = 1 ∧ b ∈ PYg ∧ augg b = 1 ∧
      c = ⁅a, b⁆} ⊔ thetaK T hL = thetaL T hL)
    {x : ContH1 PYddg (Mu n Ω)}
    (hx13 : ∀ (γ : PYddg) (hγ : (γ : PXg) ∈ thetaKernelTemp DXg O V hV),
      ContH1.evalTriv γ (thetaKernelTemp_smul_mu hγ n) x = 1)
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] (hP : Nonempty (P ≃ₜ* PXg))
    {M : MonoThetaEnv.{u}} (f : MonoThetaEnv.Iso M (monoThetaEnvTemp T hL n x P hP))
    {Lsub Ksub Dsub : Subgroup M.G}
    (hLs : Lsub.map (f.trans (monoThetaEnvTemp_equiv n x P hP)).hom =
      rightSub augg (psiMu n) PYg (thetaL T hL))
    (hKs : Ksub.map (f.trans (monoThetaEnvTemp_equiv n x P hP)).hom =
      rightSub augg (psiMu n) PYg (thetaK T hL))
    (hDs : Dsub.map (f.trans (monoThetaEnvTemp_equiv n x P hP)).hom =
      geomSub augg (psiMu n) PYg) (t m : M.G) :
    M.IsCyc Lsub Ksub Dsub t m ↔ ∃ l : PYddg, ∃ hl : (l : PXg) ∈ thetaL T hL,
      (f.trans (monoThetaEnvTemp_equiv n x P hP)).e t =
        algSection augg (psiMu n) (piYddotX_le_piY T hL) l ∧
      (f.trans (monoThetaEnvTemp_equiv n x P hP)).e m =
        inlY augg (psiMu n) PYg (ContH1.evalTriv l (smul_eq_of_mem_thetaL hl n) x)⁻¹ :=
  cyclotomicRigidity_thetaEnv n hPY hG hsurj hLgen hx13
    (f.trans (monoThetaEnvTemp_equiv n x P hP)) hLs hKs hDs t m

end Genuine

section GenuineTower

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} {ht : Transcendental k t}
  [IsGalois (K₀ k t) Ω] [CharZero k] [IsAlgClosed Ω]
  {LX : IntermediateField (K₀ k t) Ω} {hLX : IsOpen (LX.fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω))}
  {O : ValuationSubring k} {V : ValuationSubring Ω} {hV : V.comap (algebraMap k Ω) = O}
  {T : TemperedFundamentalGroups.TateObject.Data O (fieldData ht LX hLX).R}
  {L : ℕ → IntermediateField (K₀ k t) Ω}
  {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω))}
  [hX : ∀ j, Fact (LX ≤ L j)]
  (x : ∀ n, ContH1 (piYddotX V hV T hL) (Mu (levelN n) Ω))
  (hx : ∀ n, transTemp T hL (levelN_dvd n) (x (n + 1)) = x n)
  (hPY : Iut.EtaleTheta.TempSlim
    (Iut.EtaleTheta.TateObject.piY (A := (fieldData ht LX hLX).A) T V hV))

/-- **[EtTh], Cor. 2.19(ii) (discrete rigidity) for the genuine environments**: every projective
system of mono-theta environments levelwise isomorphic to the genuine environments
`monoThetaEnvTemp P` of the classes `x n` (for any `P ≅ Π^tp_X`) is isomorphic to the model
system. Same named hypotheses as `discreteRigidity_thetaEnv`. -/
theorem discreteRigidity_monoThetaEnvTemp [((piYddotX V hV T hL).subgroupOf
      (Iut.EtaleTheta.TateObject.piY (A := (fieldData ht LX hLX).A) T V hV)).FiniteIndex]
    (hlift : ∀ n, (thetaAutPYN x hx hPY 0).range ≤ (thetaAutPYN x hx hPY n).range)
    {P : Type u} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (hP : Nonempty (P ≃ₜ* TempPi (fieldData ht LX hLX) O V hV))
    (S : (thetaTower x hx hPY).System)
    (hS : ∀ n, Nonempty (MonoThetaEnv.Iso (S.X n) (monoThetaEnvTemp T hL (levelN n) (x n) P hP))) :
    S.IsoModel :=
  discreteRigidity_thetaEnv x hx hPY hlift S fun n => (hS n).map fun i =>
    ((i.trans (monoThetaEnvTemp_equiv (levelN n) (x n) P hP)).toCatIso).trans
      (eqToIso (thetaTower_model x hx hPY n).symm)

end GenuineTower

end Iut.EtaleTheta.Env
