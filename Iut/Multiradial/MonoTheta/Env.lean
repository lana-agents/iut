/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Frobenioid.Tempered
import Iut.Frobenioid.Tempered.ThetaEnvModel

/-!
# Mono-theta environments of a tempered Frobenioid and of `Π` (IUT II, Prop. 1.1–1.3; MR23)

IUT II, §1 attaches to the data at `v ∈ V^bad` two kinds of mono-theta environments:

* **IUT II, Prop. 1.1** (étale-like): the mono-theta environment `M^Θ_*(Π_v)` constructed
  group-theoretically from the tempered fundamental group `Π_v` ([EtTh], Cor. 2.18, 2.19);
* **IUT II, Prop. 1.2** (Frobenius-like): the mono-theta environment `M^Θ_*(F_v)` constructed
  from the tempered Frobenioid `F_v` ([EtTh], Lemma 5.9(iv), Prop. 5.5);
* **IUT II, Prop. 1.3** (Kummer theory): the Kummer isomorphism `M^Θ_*(F_v) ≅ M^Θ_*(Π_v)`, and the
  compatibility of the cyclotomic rigidity isomorphisms of [EtTh], Cor. 2.19(i) with it; on the
  Frobenius-like side the cyclotomic rigidity isomorphism is the Kummer class of the theta
  function ([EtTh], Prop. 5.5; `Model.deltaE_eq_kummer`).

This file is the first step of MR23 (`Iut/Multiradial/ROADMAP.md` §6.4): it assembles these from
MR15's model environments (`Env.modelEnv`, `Env/Model.lean`), MR15's cyclotomic rigidity algorithm
(`MonoThetaEnv.IsCyc`, `Env/CycRigidity.lean`) and MR18's Frobenioid-theoretic environments
(`Model.frobEnv`, `Frobenioid/Tempered/ThetaEnvModel.lean`), for **one** tempered Frobenioid
`C₀ = T.Frob` of tempered Frobenioid data `T : TemperedFrobenioidData G` (e.g.
`HodgeTheater.tempFrob T v`, `G = Π_v`, see `HodgeTheater/TempEnv.lean`).

## Contents

* `Env.envYCyc`, `Env.modelEnvCycIso`: **change of cyclotome**. An isomorphism `ι : μ ≃* μ'`
  compatible with the actions, the Kummer cocycles and the theta cocycles induces an isomorphism
  of model environments `modelEnv(μ) ≅ modelEnv(μ')`, `(m, g) ↦ (ι m, g)`.
* `Env.modelEnvIsoOfCohomologous`: the identity of `Π_Y[μ]` is an isomorphism of model
  environments for cohomologous theta cocycles.
* `TemperedFrobenioidData.FrobThetaData T`: the Frobenioid-theoretic theta data on `C₀` of
  [EtTh], §5 (the `N`-th root `s⊓, s⊔ : X → Y` of a right fraction-pair of an `l`-th root of the
  theta function, a base-Frobenius section `σ`, the outer homomorphism `π : G → Aut(X)/O^×(X)`,
  `Π^tp_Ÿ ⊆ Π^tp_Y ⊆ G`, the image `Kcst` of `K^×`). Its `Prop` fields specify the data.
* **`envF Θ htf`** (IUT II, Prop. 1.2): the Frobenius-like mono-theta environment of `C₀`.
* **`envD`** (IUT II, Prop. 1.1): the étale-like mono-theta environment of the theta setting on
  `G` (augmentation `aug : G → G_K`, cyclotome `μ` with `ψ`, Kummer cocycles, étale theta cocycle
  `η`), with its inputs `envDInputs L Kθ` of the cyclotomic rigidity algorithm.
* **`kummer`** (IUT II, Prop. 1.3): the Kummer isomorphism `envF ≅ envD`, for an identification
  `ι : μ_N(Y) ≃* μ` of the Frobenius-like with the étale-like cyclotome.
* **`isCyc_envF_iff_envD`**: `cyclotomicRigidity envF = cyclotomicRigidity envD ∘ kummer` (the
  algorithm of [EtTh], Cor. 2.19(i) on `envF` with the inputs transported by `kummer` is the one
  of `envD` composed with `kummer`).
* **`isCyc_envF_iff`**, **`isCyc_envF_iff_kummerUnit`**: the cyclotomic rigidity isomorphism of
  `envF` sends `s⊓-Π_N(l)` (`l ∈ l·Δ_Θ`) to `δ(l)`, the inverse of the Kummer unit of the theta
  function ([EtTh], Prop. 5.5, Lemma 5.9(v)); under `kummer` this is `s^alg(l) ↦ η(l)⁻¹`.

## Debts (MR23)

The hypotheses of `kummer` and of the rigidity theorems are the existing named debts of MR15 and
MR18 (`STATUS` §2c): `hKummer` ([EtTh], Prop. 5.2(iii), MR18), `FISlim` (`hPY`, MR13), the
Layer-B obligations `hG`, `hsurj`, `hL`, `hη13` of `Env.cyclotomicRigidity_env` (MR15), and the
Kummer-theoretic identification `hKumF`, `hKumF'` of the Kummer cocycles of `(K^×)^{1/N}` with
the étale ones (as in `Model.frobEnvIso`). The data `T` and `Θ` are parameters; constructing
`Θ` on the genuine `tempFrobV` (MR18) and taking the projective system over `N` (IUT II,
Prop. 1.1–1.2, `M^Θ_*`) are the next MR23 steps.
-/

namespace Iut

open CategoryTheory SemidirectProduct

universe u

/-! ### Change of cyclotome and cohomologous cocycles for model environments -/

namespace EtaleTheta.Env

open scoped Envelope

section CycTransport

variable {PX G μ μ' : Type u} [Group PX] [Group G] [CommGroup μ] [CommGroup μ']
  (aug : PX →* G) (ψ : G →* MulAut μ) (ψ' : G →* MulAut μ') (ι : μ ≃* μ')
  (hι : ∀ σ m, ι (ψ σ m) = ψ' σ (ι m))

/-- **Change of cyclotome** on `Π_X[μ] = μ ⋊ PX`: `(m, g) ↦ (ι m, g)`. -/
def envXCyc : EnvX aug ψ ≃* EnvX aug ψ' :=
  SemidirectProduct.congr ι (MulEquiv.refl PX) fun g => by
    ext m
    exact hι (aug g) m

@[simp] lemma envXCyc_left (x : EnvX aug ψ) : (envXCyc aug ψ ψ' ι hι x).left = ι x.left := rfl

@[simp] lemma envXCyc_right (x : EnvX aug ψ) : (envXCyc aug ψ ψ' ι hι x).right = x.right := rfl

@[simp] lemma envXCyc_symm_left (x : EnvX aug ψ') :
    ((envXCyc aug ψ ψ' ι hι).symm x).left = ι.symm x.left := rfl

@[simp] lemma envXCyc_symm_right (x : EnvX aug ψ') :
    ((envXCyc aug ψ ψ' ι hι).symm x).right = x.right := rfl

/-- **Change of cyclotome** on `Π_Y[μ]`. -/
def envYCyc (PY : Subgroup PX) : envY aug ψ PY ≃* envY aug ψ' PY where
  toFun z := ⟨envXCyc aug ψ ψ' ι hι z, z.2⟩
  invFun z := ⟨(envXCyc aug ψ ψ' ι hι).symm z, z.2⟩
  left_inv z := Subtype.ext ((envXCyc aug ψ ψ' ι hι).symm_apply_apply _)
  right_inv z := Subtype.ext ((envXCyc aug ψ ψ' ι hι).apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul (envXCyc aug ψ ψ' ι hι) (x : EnvX aug ψ) y)

@[simp] lemma coe_envYCyc {PY : Subgroup PX} (z : envY aug ψ PY) :
    (envYCyc aug ψ ψ' ι hι PY z : EnvX aug ψ') = envXCyc aug ψ ψ' ι hι z := rfl

@[simp] lemma coe_envYCyc_symm {PY : Subgroup PX} (z : envY aug ψ' PY) :
    ((envYCyc aug ψ ψ' ι hι PY).symm z : EnvX aug ψ) = (envXCyc aug ψ ψ' ι hι).symm z := rfl

include hι in
lemma isCocycle_comp {κ : G → μ} (hκ : IsCocycle ψ κ) : IsCocycle ψ' fun σ => ι (κ σ) := by
  intro σ τ
  simp only [hκ σ τ, map_mul, hι]

/-- The change of cyclotome maps a Kummer twist to the Kummer twist of the transported
cocycle. -/
lemma envXCyc_twist {κ : G → μ} (hκ : IsCocycle ψ κ) (w : EnvX aug ψ') :
    envXCyc aug ψ ψ' ι hι (twist κ hκ ((envXCyc aug ψ ψ' ι hι).symm w)) =
      twist (fun σ => ι (κ σ)) (isCocycle_comp ψ ψ' ι hι hκ) w := by
  refine SemidirectProduct.ext ?_ rfl
  simp

/-- The change of cyclotome maps conjugation by `x` to conjugation by its image. -/
lemma envXCyc_conj (x : EnvX aug ψ) (w : EnvX aug ψ') :
    envXCyc aug ψ ψ' ι hι (MulAut.conj x ((envXCyc aug ψ ψ' ι hι).symm w)) =
      MulAut.conj (envXCyc aug ψ ψ' ι hι x) w := by
  simp [MulAut.conj_apply, map_mul, map_inv]

variable {aug ψ ψ'}

/-- The theta section is carried to the theta section of the transported cocycle. -/
lemma envYCyc_thetaSection {PY PYdd : Subgroup PX} (hle : PYdd ≤ PY) {η : PYdd → μ}
    (hη : IsCocycle (actDD aug ψ PYdd) η) {η' : PYdd → μ'}
    (hη' : IsCocycle (actDD aug ψ' PYdd) η') (hηη : ∀ g, η' g = ι (η g)) (g : PYdd) :
    envYCyc aug ψ ψ' ι hι PY (thetaSection aug ψ hle hη g) = thetaSection aug ψ' hle hη' g := by
  apply Subtype.ext
  refine SemidirectProduct.ext ?_ rfl
  simp [hηη]

/-- The algebraic section is carried to the algebraic section. -/
lemma envYCyc_algSection {PY PYdd : Subgroup PX} (hle : PYdd ≤ PY) (g : PYdd) :
    envYCyc aug ψ ψ' ι hι PY (algSection aug ψ hle g) = algSection aug ψ' hle g := by
  apply Subtype.ext
  refine SemidirectProduct.ext ?_ rfl
  simp

lemma envYCyc_inlY {PY : Subgroup PX} (m : μ) :
    envYCyc aug ψ ψ' ι hι PY (inlY aug ψ PY m) = inlY aug ψ' PY (ι m) := by
  apply Subtype.ext
  refine SemidirectProduct.ext ?_ rfl
  simp

variable [TopologicalSpace PX] [TopologicalSpace μ] [DiscreteTopology μ] [TopologicalSpace μ']
  [DiscreteTopology μ']

variable (aug ψ ψ') in
/-- **Change of cyclotome** on `Π_Y[μ]`, as topological groups. -/
def envYCycₜ (PY : Subgroup PX) : envY aug ψ PY ≃ₜ* envY aug ψ' PY where
  toMulEquiv := envYCyc aug ψ ψ' ι hι PY
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    change Continuous fun z : envY aug ψ PY =>
      (⟨ι (z : EnvX aug ψ).left, (z : EnvX aug ψ).right⟩ : EnvX aug ψ')
    refine Envelope.continuous_mk ?_ ?_
    · exact (continuous_of_discreteTopology (f := fun m : μ => ι m)).comp
        (Envelope.continuous_left.comp continuous_subtype_val)
    · exact Envelope.continuous_right.comp continuous_subtype_val
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    change Continuous fun z : envY aug ψ' PY =>
      (⟨ι.symm (z : EnvX aug ψ').left, (z : EnvX aug ψ').right⟩ : EnvX aug ψ)
    refine Envelope.continuous_mk ?_ ?_
    · exact (continuous_of_discreteTopology (f := fun m : μ' => ι.symm m)).comp
        (Envelope.continuous_left.comp continuous_subtype_val)
    · exact Envelope.continuous_right.comp continuous_subtype_val

@[simp] lemma envYCycₜ_apply {PY : Subgroup PX} (z : envY aug ψ PY) :
    envYCycₜ aug ψ ψ' ι hι PY z = envYCyc aug ψ ψ' ι hι PY z := rfl

variable [IsTopologicalGroup PX] (Kum : Subgroup (G → μ)) (Kum' : Subgroup (G → μ'))
  (hK : ∀ κ : G → μ, κ ∈ Kum ↔ (fun σ => ι (κ σ)) ∈ Kum') {PY PYdd : Subgroup PX}
  (hle : PYdd ≤ PY) (hψ : IsOpen ((act aug ψ).ker : Set PX))
  (hψ' : IsOpen ((act aug ψ').ker : Set PX)) (hKum : ∀ κ ∈ Kum, IsCocycle ψ κ)
  (hKum' : ∀ κ ∈ Kum', IsCocycle ψ' κ)

omit [TopologicalSpace PX] [TopologicalSpace μ] [DiscreteTopology μ] [TopologicalSpace μ']
  [DiscreteTopology μ'] [IsTopologicalGroup PX] in
lemma twist_congr' {κ κ' : G → μ'} (h : κ = κ') (hκ : IsCocycle ψ' κ) (hκ' : IsCocycle ψ' κ') :
    twist (aug := aug) κ hκ = twist κ' hκ' := by
  subst h
  rfl

omit [TopologicalSpace PX] [TopologicalSpace μ] [DiscreteTopology μ] [TopologicalSpace μ']
  [DiscreteTopology μ'] [IsTopologicalGroup PX] in
include hK in
/-- **The subgroups `D` correspond** under the change of cyclotome. -/
theorem map_DY_envYCyc :
    (DY aug ψ Kum PY hKum).map (MonoThetaEnv.conjAut (envYCyc aug ψ ψ' ι hι PY)) =
      DY aug ψ' Kum' PY hKum' := by
  apply le_antisymm
  · rintro _ ⟨α, ⟨β, ⟨κ, hκ, x, rfl⟩, hαβ⟩, rfl⟩
    refine ⟨twist (fun σ => ι (κ σ)) (hKum' _ ((hK κ).1 hκ)) *
      MulAut.conj (envXCyc aug ψ ψ' ι hι x), ⟨_, (hK κ).1 hκ, _, rfl⟩, fun w => ?_⟩
    change (envXCyc aug ψ ψ' ι hι (α ((envYCyc aug ψ ψ' ι hι PY).symm w)) : EnvX aug ψ') = _
    rw [hαβ, coe_envYCyc_symm, MulAut.mul_apply, MulAut.mul_apply]
    rw [← (envXCyc aug ψ ψ' ι hι).symm_apply_apply (MulAut.conj x _), envXCyc_twist,
      envXCyc_conj]
  · rintro α ⟨β, ⟨κ', hκ', x', rfl⟩, hαβ⟩
    have hκ : (fun σ => ι.symm (κ' σ)) ∈ Kum := (hK _).2 (by simpa using hκ')
    let β₀ : MulAut (EnvX aug ψ) := twist (fun σ => ι.symm (κ' σ)) (hKum _ hκ) *
      MulAut.conj ((envXCyc aug ψ ψ' ι hι).symm x')
    have hβ₀ : ∀ w : EnvX aug ψ', envXCyc aug ψ ψ' ι hι (β₀ ((envXCyc aug ψ ψ' ι hι).symm w)) =
        (twist κ' (hKum' κ' hκ') * MulAut.conj x') w := by
      intro w
      simp only [β₀, MulAut.mul_apply]
      rw [← (envXCyc aug ψ ψ' ι hι).symm_apply_apply (MulAut.conj
          ((envXCyc aug ψ ψ' ι hι).symm x') ((envXCyc aug ψ ψ' ι hι).symm w)),
        envXCyc_twist, envXCyc_conj, MulEquiv.apply_symm_apply,
        twist_congr' (funext fun σ => ι.apply_symm_apply (κ' σ)) _ (hKum' κ' hκ')]
    refine Subgroup.mem_map.2 ⟨MonoThetaEnv.conjAut (envYCyc aug ψ ψ' ι hι PY).symm α,
      ⟨β₀, ⟨_, hκ, _, rfl⟩, fun z => ?_⟩, ?_⟩
    · change ((envXCyc aug ψ ψ' ι hι).symm
          (α (envYCyc aug ψ ψ' ι hι PY z)) : EnvX aug ψ) = _
      rw [hαβ, coe_envYCyc, ← hβ₀, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
    · ext z : 1
      simp [MonoThetaEnv.conjAut]

include hK in
/-- **Change of cyclotome for model environments**: an isomorphism of cyclotomes `ι : μ ≃* μ'`
compatible with the actions (`hι`), the Kummer cocycles (`hK`) and the theta cocycles (`hηη`)
induces the isomorphism `(m, g) ↦ (ι m, g)` of model mono-theta environments. -/
def modelEnvCycIso {η : PYdd → μ} (hη : IsCocycle (actDD aug ψ PYdd) η) {η' : PYdd → μ'}
    (hη' : IsCocycle (actDD aug ψ' PYdd) η') (hηη : ∀ g, η' g = ι (η g)) :
    MonoThetaEnv.Iso (modelEnv aug ψ Kum hle hψ hKum hη) (modelEnv aug ψ' Kum' hle hψ' hKum' hη')
    where
  e := envYCycₜ aug ψ ψ' ι hι PY
  map_D := map_DY_envYCyc ι hι Kum Kum' hK hKum hKum'
  map_theta := by
    have key : ∀ ζ : μ, ((thetaSection aug ψ hle hη).range.map
        (MulAut.conj (inlY aug ψ PY ζ)).toMonoidHom).map
          (envYCyc aug ψ ψ' ι hι PY).toMonoidHom =
        (thetaSection aug ψ' hle hη').range.map (MulAut.conj (inlY aug ψ' PY (ι ζ))).toMonoidHom := by
      intro ζ
      rw [Subgroup.map_map, ← MonoidHom.range_comp, ← MonoidHom.range_comp]
      congr 1
      refine MonoidHom.ext fun g => ?_
      simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
        MulAut.conj_apply, map_mul, map_inv, envYCyc_inlY, envYCyc_thetaSection ι hι hle hη hη' hηη]
    ext H
    change H ∈ Subgroup.map (envYCyc aug ψ ψ' ι hι PY).toMonoidHom ''
      thetaSubgroups aug ψ hle hη ↔ H ∈ thetaSubgroups aug ψ' hle hη'
    constructor
    · rintro ⟨H₀, hH₀, rfl⟩
      obtain ⟨ζ, rfl⟩ := (mem_thetaSubgroups_iff aug ψ hle hη H₀).1 hH₀
      exact (mem_thetaSubgroups_iff aug ψ' hle hη' _).2 ⟨ι ζ, key ζ⟩
    · intro hH
      obtain ⟨ζ', rfl⟩ := (mem_thetaSubgroups_iff aug ψ' hle hη' H).1 hH
      refine ⟨_, (mem_thetaSubgroups_iff aug ψ hle hη _).2 ⟨ι.symm ζ', rfl⟩, ?_⟩
      rw [key, MulEquiv.apply_symm_apply]

@[simp] lemma modelEnvCycIso_e_apply {η : PYdd → μ} (hη : IsCocycle (actDD aug ψ PYdd) η)
    {η' : PYdd → μ'} (hη' : IsCocycle (actDD aug ψ' PYdd) η') (hηη : ∀ g, η' g = ι (η g))
    (z : envY aug ψ PY) :
    (modelEnvCycIso ι hι Kum Kum' hK hle hψ hψ' hKum hKum' hη hη' hηη).e z =
      envYCyc aug ψ ψ' ι hι PY z := rfl

end CycTransport

section Cohomologous

variable {PX G μ : Type u} [Group PX] [Group G] [CommGroup μ] (aug : PX →* G)
  (ψ : G →* MulAut μ) [TopologicalSpace PX] [IsTopologicalGroup PX] [TopologicalSpace μ]
  [DiscreteTopology μ] (Kum : Subgroup (G → μ)) {PY PYdd : Subgroup PX} (hle : PYdd ≤ PY)
  (hψ : IsOpen ((act aug ψ).ker : Set PX)) (hKum : ∀ κ ∈ Kum, IsCocycle ψ κ)

/-- **Cohomologous theta cocycles**: the identity of `Π_Y[μ]` is an isomorphism of the model
environments (the `μ`-conjugacy classes of the theta sections agree,
`thetaSubgroups_eq_iff`). -/
def modelEnvIsoOfCohomologous {η η' : PYdd → μ} (hη : IsCocycle (actDD aug ψ PYdd) η)
    (hη' : IsCocycle (actDD aug ψ PYdd) η') (h : Cohomologous (actDD aug ψ PYdd) η η') :
    MonoThetaEnv.Iso (modelEnv aug ψ Kum hle hψ hKum hη) (modelEnv aug ψ Kum hle hψ hKum hη')
    where
  e := (MonoThetaEnv.Iso.refl (modelEnv aug ψ Kum hle hψ hKum hη)).e
  map_D := (MonoThetaEnv.Iso.refl (modelEnv aug ψ Kum hle hψ hKum hη)).map_D
  map_theta := (MonoThetaEnv.Iso.refl (modelEnv aug ψ Kum hle hψ hKum hη)).map_theta.trans
    ((thetaSubgroups_eq_iff aug ψ hle hη hη').2 h)

@[simp] lemma modelEnvIsoOfCohomologous_e_apply {η η' : PYdd → μ}
    (hη : IsCocycle (actDD aug ψ PYdd) η) (hη' : IsCocycle (actDD aug ψ PYdd) η')
    (h : Cohomologous (actDD aug ψ PYdd) η η') (z : envY aug ψ PY) :
    (modelEnvIsoOfCohomologous aug ψ Kum hle hψ hKum hη hη' h).e z = z := rfl

end Cohomologous

end EtaleTheta.Env

/-! ### Frobenius-like and étale-like environments of one tempered Frobenioid -/

namespace Frobenioid

namespace TemperedFrobenioidData

open Iut.EtaleTheta Iut.EtaleTheta.Env Model

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Frobenioid-theoretic theta data** on the tempered Frobenioid `C₀ = T.Frob` ([EtTh], §5,
discussion after Remark 5.7.1; the input of IUT II, Prop. 1.2): the `N`-th root
`s⊓ = s, s⊔ = t : X → Y` of a right fraction-pair (base-equivalent pre-steps), a section `σ` of
`Aut(X) → Aut(X)/O^×(X)` from a base-Frobenius pair (fixing `Div(s⊓)`), the homomorphism
`π : G → Aut(X)/O^×(X)` with open kernel standing for the outer homomorphism
`Π^tp_X → Aut_D(A^bs_N)`, the subgroups `Π^tp_Ÿ ⊆ Π^tp_Y ⊆ G` (`PYdd ≤ PY`, `PY` normal), and
the image `Kcst ⊆ B(Y_D)` of `K^×`, fixed by the base automorphisms. The `Prop` fields specify
the data; they are the hypotheses of `Model.frobEnv`. -/
structure FrobThetaData (T : TemperedFrobenioidData G) where
  /-- The source `A_N` of the `N`-th root of the fraction-pair. -/
  X : T.Frob
  /-- The target `B_N`. -/
  Y : T.Frob
  /-- `s⊓_N`. -/
  s : X ⟶ Y
  /-- `s⊔_N`. -/
  t : X ⟶ Y
  [isIso_s : IsIso s.base]
  [isIso_t : IsIso t.base]
  hs : IsPreStep (toElem T.Φ₀ T.B₀ T.div₀) s
  ht : IsPreStep (toElem T.Φ₀ T.B₀ T.div₀) t
  hb : s.base = t.base
  /-- The section of the base-Frobenius pair. -/
  σ : Aut X ⧸ unitsAut X →* Aut X
  hsec : ∀ q, (QuotientGroup.mk (σ q) : Aut X ⧸ unitsAut X) = q
  hsfix : ∀ q, T.Φ₀.pb (σ q).hom.base s.div = s.div
  /-- `Π^tp_X → Aut_C(X)/O^×(X)`. -/
  π : G →* Aut X ⧸ unitsAut X
  hπ : IsOpen (π.ker : Set G)
  /-- `Π^tp_Y`. -/
  PY : Subgroup G
  /-- `Π^tp_Ÿ`. -/
  PYdd : Subgroup G
  [normal : PY.Normal]
  hle : PYdd ≤ PY
  /-- The level `N`. -/
  N : ℕ
  htfix : ∀ p : PYdd, T.Φ₀.pb (σ (π p)).hom.base t.div = t.div
  hFN : ∀ p : PYdd, T.B₀.pb (σ (π p)).hom.base (N • (s.u - t.u)) = N • (s.u - t.u)
  /-- The image of `K^×` in `B(Y_D)`. -/
  Kcst : AddSubgroup (T.B₀.obj Y.base)
  hKfix : ∀ k ∈ Kcst, ∀ p : G, T.B₀.pb (sgp hs π hsfix p).hom.base k = k

namespace FrobThetaData

attribute [instance] isIso_s isIso_t normal

variable {T : TemperedFrobenioidData G} (Θ : FrobThetaData T)

/-- `μ_N(Y)`, the Frobenius-like cyclotome. -/
abbrev mu : Subgroup (Aut Θ.Y) := muN Θ.Y Θ.N

/-- The hypothesis of `Model.frobEnv` that `Φ^gp(Y_D)` has no `N`-torsion (for the genuine data
on the elliptic prime set it holds: `PrimeDivAut.torsionFree_divMonoid`). -/
abbrev NoTorsion : Prop := ∀ a : T.Φ₀.obj Θ.Y.base, Θ.N • a = 0 → a = 0

/-- `E^Π_N ⊆ Aut_C(Y) × G` ([EtTh], §5). -/
abbrev EPi : Subgroup (Aut Θ.Y × G) := thetaEPi Θ.hs Θ.π Θ.hsfix Θ.PY Θ.N

/-- The algebraic section `s⊓-Π_N : Π^tp_Ÿ → E^Π_N`. -/
abbrev sPi : Θ.PYdd →* Θ.EPi := Model.sPi Θ.hs Θ.π Θ.hsfix Θ.N Θ.hle

/-- `μ_N(Y) ↪ E^Π_N`. -/
abbrev inlE : Θ.mu →* Θ.EPi := Model.inlE Θ.hs Θ.π Θ.hsfix Θ.PY Θ.N

/-- **The Frobenioid theta cocycle** `δ(q) = s⊔-gp(q) · s⊓-gp(q)^{-1} ∈ μ_N(Y)`. -/
abbrev delta : Θ.PYdd → Θ.mu := deltaE Θ.hs Θ.ht Θ.hb Θ.π Θ.hsfix Θ.N Θ.htfix Θ.hFN

/-- **The Kummer unit** of `q` ([EtTh], Prop. 4.3(iii)): `(1, id, 0, kummerUnit s⊓ s⊔ σπ(q))`. -/
abbrev kummerUnitAut (q : Θ.PYdd) : Aut Θ.Y :=
  unitAut Θ.Y (kummerUnit Θ.s Θ.t (Θ.σ (Θ.π q)))
    (divB_kummerUnit Θ.hs Θ.ht Θ.hb _ (Θ.hsfix _) (Θ.htfix q))

end FrobThetaData

variable {T : TemperedFrobenioidData G} (Θ : FrobThetaData T) (htf : Θ.NoTorsion)

/-- The discrete topology on `Aut_C(Y)` ([EtTh], Lemma 5.9(iv)). -/
abbrev autTop : TopologicalSpace (Aut Θ.Y) := ⊥

-- TODO(MR23): `Θ` is a parameter; build it from the theta function on MR18's genuine
-- `tempFrobV` (`PrimeStrip/PivTateFrob.lean`) and form the projective system `M^Θ_*` over `N`.
/-- **The Frobenius-like mono-theta environment** `M^Θ(C₀)` of the tempered Frobenioid `C₀`
(IUT II, Prop. 1.2; [EtTh], Lemma 5.9(iv)): `E^Π_N` with the subgroup `D` generated by the outer
actions of `l·ℤ` and `K^×`, and the `μ_N`-conjugates of the image of `s⊔-Π_N`. -/
def envF : MonoThetaEnv.{u} :=
  letI := autTop Θ
  haveI : DiscreteTopology (Aut Θ.Y) := ⟨rfl⟩
  frobEnv Θ.hs Θ.ht Θ.hb Θ.π Θ.hsfix Θ.N Θ.Kcst Θ.hKfix htf Θ.hle Θ.htfix Θ.hFN

lemma envF_G : (envF Θ htf).G = Θ.EPi := rfl

variable {Gk μ : Type u} [Group Gk] [CommGroup μ] [TopologicalSpace μ] [DiscreteTopology μ]
  (aug : G →* Gk) (ψ : Gk →* MulAut μ) (Kum : Subgroup (Gk → μ))
  (hψ : IsOpen ((act aug ψ).ker : Set G)) (hKum : ∀ κ ∈ Kum, IsCocycle ψ κ)

variable (G) in
/-- **The étale-like mono-theta environment** `M^Θ(Π)` (IUT II, Prop. 1.1; [EtTh], Def. 2.13(ii))
of the theta setting on `G = Π^tp_X`: augmentation `aug : G → G_K`, cyclotome `μ` with the
action `ψ` of `G_K`, Kummer cocycles `Kum`, `Π^tp_Ÿ ⊆ Π^tp_Y ⊆ G` and the étale theta cocycle
`η` (the model environment `Env.modelEnv`). -/
abbrev envD {PY PYdd : Subgroup G} (hle : PYdd ≤ PY) {η : PYdd → μ}
    (hη : IsCocycle (actDD aug ψ PYdd) η) : MonoThetaEnv.{u} :=
  modelEnv aug ψ Kum hle hψ hKum hη

variable (G) in
/-- **The inputs of the cyclotomic rigidity algorithm of `envD`** ([EtTh], Cor. 2.18(i)): the
preimages of `L = l·Δ_Θ`, of `Kθ = Ker(Π_Y ↠ (Π_Y)^Θ)` and of `Δ_Y`. -/
def envDInputs {PY PYdd : Subgroup G} (hle : PYdd ≤ PY) {η : PYdd → μ}
    (hη : IsCocycle (actDD aug ψ PYdd) η) (L Kθ : Subgroup G) :
    MonoThetaEnv.Inputs (envD G aug ψ Kum hψ hKum hle hη) where
  L := rightSub aug ψ PY L
  K := rightSub aug ψ PY Kθ
  D := geomSub aug ψ PY

/-! #### The Kummer isomorphism (IUT II, Prop. 1.3) -/

section Kummer

/-- The identification `ι : μ_N(Y) ≃* μ` of the Frobenius-like with the étale-like cyclotome. -/
variable (ι : Θ.mu ≃* μ)

/-- The action of `G_K` on `μ_N(Y)` transported along `ι`. -/
abbrev psiF : Gk →* MulAut Θ.mu := (MulAut.congr ι.symm).toMonoidHom.comp ψ

omit [IsTopologicalGroup G] [TopologicalSpace μ] [DiscreteTopology μ] in
lemma psiF_apply (σ : Gk) (m : Θ.mu) : psiF Θ ψ ι σ m = ι.symm (ψ σ (ι m)) := rfl

/-- The Kummer cocycles transported to `μ_N(Y)` along `ι`. -/
abbrev kumF : Subgroup (Gk → Θ.mu) := Kum.comap (MonoidHom.compLeft ι.toMonoidHom Gk)

omit [IsTopologicalGroup G] [TopologicalSpace μ] [DiscreteTopology μ] in
lemma mem_kumF (κ : Gk → Θ.mu) : κ ∈ kumF Θ Kum ι ↔ (fun σ => ι (κ σ)) ∈ Kum := Iff.rfl

omit [IsTopologicalGroup G] [TopologicalSpace μ] [DiscreteTopology μ] in
lemma ι_psiF (σ : Gk) (m : Θ.mu) : ι (psiF Θ ψ ι σ m) = ψ σ (ι m) := by
  rw [psiF_apply, MulEquiv.apply_symm_apply]

omit [IsTopologicalGroup G] [TopologicalSpace μ] [DiscreteTopology μ] in
include hKum in
lemma isCocycle_kumF : ∀ κ ∈ kumF Θ Kum ι, IsCocycle (psiF Θ ψ ι) κ := by
  intro κ hκ σ τ
  have h := hKum _ ((mem_kumF Θ Kum ι κ).1 hκ) σ τ
  apply ι.injective
  simp only [map_mul, ι_psiF] at h ⊢
  exact h

variable
  /- **Compatibility of `ι` with the Galois actions**: conjugation by `s⊓-gp(x)` on `μ_N(Y)` is
  the étale action `ψ(aug x)` transported by `ι`. -/
  (hact : ∀ (x : G) (m : Θ.mu), ((psiF Θ ψ ι (aug x) m : Θ.mu) : Aut Θ.Y) =
    sgp Θ.hs Θ.π Θ.hsfix x * m * (sgp Θ.hs Θ.π Θ.hsfix x)⁻¹)
  /- **Kummer theory** ([EtTh], Lemma 5.8): the Kummer cocycles of `(K^×)^{1/N}` are exactly the
  étale Kummer cocycles, transported by `ι`. -/
  (hKumF : ∀ c : constRoots Θ.N Θ.Kcst, ∃ κ ∈ kumF Θ Kum ι,
    ∀ x, κ (aug x) = kapC Θ.hs Θ.π Θ.hsfix Θ.N Θ.Kcst Θ.hKfix htf c x)
  (hKumF' : ∀ κ ∈ kumF Θ Kum ι, ∃ c : constRoots Θ.N Θ.Kcst,
    ∀ x, κ (aug x) = kapC Θ.hs Θ.π Θ.hsfix Θ.N Θ.Kcst Θ.hKfix htf c x)

omit [TopologicalSpace μ] [DiscreteTopology μ] in
include hact in
lemma isOpen_ker_psiF : IsOpen ((act aug (psiF Θ ψ ι)).ker : Set G) :=
  isOpen_ker_act Θ.hs Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact Θ.hπ

/-- The Frobenioid theta cocycle `δ⁻¹` transported to `μ` along `ι`. -/
abbrev etaF (g : Θ.PYdd) : μ :=
  ι (etaModel Θ.hs Θ.ht Θ.hb Θ.π Θ.hsfix Θ.N Θ.htfix Θ.hFN g)

omit [IsTopologicalGroup G] [TopologicalSpace μ] [DiscreteTopology μ] in
include hact in
lemma isCocycle_etaF : IsCocycle (actDD aug ψ Θ.PYdd) (etaF Θ ι) := by
  have h := isCocycle_etaModel Θ.hs Θ.ht Θ.hb Θ.hsec Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact Θ.hle
    Θ.htfix Θ.hFN
  intro g g'
  change ι _ = ι _ * ψ (aug g) (ι _)
  rw [h g g', map_mul]
  congr 1
  exact ι_psiF Θ ψ ι (aug g) _

-- TODO(MR18/MR23): `hKummer` ([EtTh], Prop. 5.2(iii)) and `hKumF`, `hKumF'` (Kummer theory of
-- `(K^×)^{1/N}`) are inputs; discharge them for the genuine tempered Frobenioid of `X̲_v`.
variable {η : Θ.PYdd → μ} (hη : IsCocycle (actDD aug ψ Θ.PYdd) η)
  /- **[EtTh], Proposition 5.2(iii)** (named input `hKummer`, MR18): the Frobenioid theta cocycle
  is cohomologous to the étale theta cocycle `η`. -/
  (hKummer : Cohomologous (actDD aug ψ Θ.PYdd) (etaF Θ ι) η)

/-- **The Kummer isomorphism** `M^Θ(C₀) ≅ M^Θ(Π)` (IUT II, Prop. 1.3; [EtTh], Lemma 5.9(iv),
Prop. 5.5): `E^Π_N ≅ Π_Y[μ_N(Y)]` (`Model.frobEnvIso`), followed by the change of cyclotome
`ι : μ_N(Y) ≃* μ` (`Env.modelEnvCycIso`) and the identity for the cohomologous étale theta
cocycle (`hKummer`, `Env.modelEnvIsoOfCohomologous`). -/
def kummer : MonoThetaEnv.Iso (envF Θ htf) (envD G aug ψ Kum hψ hKum Θ.hle hη) :=
  letI := autTop Θ
  haveI : DiscreteTopology (Aut Θ.Y) := ⟨rfl⟩
  ((frobEnvIso Θ.hs Θ.ht Θ.hb Θ.hsec Θ.π Θ.hsfix Θ.N Θ.Kcst Θ.hKfix htf aug (psiF Θ ψ ι) hact
      (kumF Θ Kum ι) (isCocycle_kumF Θ ψ Kum hKum ι) hKumF hKumF' Θ.hle Θ.htfix Θ.hFN
      Θ.hπ).trans
    (modelEnvCycIso ι (ι_psiF Θ ψ ι) (kumF Θ Kum ι) Kum (fun κ => Iff.rfl) Θ.hle
      (isOpen_ker_psiF Θ aug ψ ι hact) hψ (isCocycle_kumF Θ ψ Kum hKum ι) hKum
      (isCocycle_etaModel Θ.hs Θ.ht Θ.hb Θ.hsec Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact Θ.hle
        Θ.htfix Θ.hFN) (isCocycle_etaF Θ aug ψ ι hact) fun _ => rfl)).trans
    (modelEnvIsoOfCohomologous aug ψ Kum Θ.hle hψ hKum (isCocycle_etaF Θ aug ψ ι hact) hη
      hKummer)

/-- The underlying map of `kummer`: `(e, p) ↦ (ι(e · s⊓-gp(p)^{-1}), p)`. -/
lemma kummer_e_apply (x : (envF Θ htf).G) :
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e x =
      envYCyc aug (psiF Θ ψ ι) ψ ι (ι_psiF Θ ψ ι) Θ.PY
        (toEnvY Θ.hs Θ.hsec Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact x) := rfl

/-- `kummer` maps the algebraic section `s⊓-Π_N` to the algebraic section `s^alg`. -/
theorem kummer_sPi (q : Θ.PYdd) :
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e (Θ.sPi q) =
      algSection aug ψ Θ.hle q := by
  rw [kummer_e_apply]
  erw [toEnvY_sPi Θ.hs Θ.hsec Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact Θ.hle q]
  exact envYCyc_algSection ι (ι_psiF Θ ψ ι) Θ.hle q

/-- `kummer` is `ι` on the cyclotomes. -/
theorem kummer_inlE (m : Θ.mu) :
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e (Θ.inlE m) =
      inlY aug ψ Θ.PY (ι m) := by
  rw [kummer_e_apply]
  erw [toEnvY_inlE Θ.hs Θ.hsec Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact m]
  exact envYCyc_inlY ι (ι_psiF Θ ψ ι) m

omit [IsTopologicalGroup G] [TopologicalSpace μ] [DiscreteTopology μ] in
include hKummer in
/-- **The Frobenioid cyclotomic map is the étale one on the geometric part** ([EtTh],
Prop. 5.5): for `q` with `aug q = 1`, `ι(δ(q)) = η(q)⁻¹`. -/
theorem ι_delta_eq (q : Θ.PYdd) (hq : aug q = 1) : ι (Θ.delta q) = (η q)⁻¹ := by
  obtain ⟨ζ, hζ⟩ := hKummer
  have h1 : actDD aug ψ Θ.PYdd q = 1 := by
    change ψ (aug q) = 1
    rw [hq, map_one]
  rw [hζ q, h1, MulAut.one_apply, mul_comm ζ, mul_inv_cancel_right]
  change _ = (ι (Θ.delta q)⁻¹)⁻¹
  rw [map_inv, inv_inv]

/-! #### Cyclotomic rigidity (IUT II, Prop. 1.3; [EtTh], Cor. 2.19(i), Lemma 5.9(v)) -/

/-- **The inputs of the cyclotomic rigidity algorithm of `envF`**, transported from those of
`envD` along `kummer`. -/
def envFInputs (L Kθ : Subgroup G) : MonoThetaEnv.Inputs (envF Θ htf) where
  L := (envDInputs G aug ψ Kum hψ hKum Θ.hle hη L Kθ).L.comap
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).hom
  K := (envDInputs G aug ψ Kum hψ hKum Θ.hle hη L Kθ).K.comap
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).hom
  D := (envDInputs G aug ψ Kum hψ hKum Θ.hle hη L Kθ).D.comap
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).hom

lemma kummer_respects (L Kθ : Subgroup G) :
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).Respects
      (envFInputs Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer L Kθ)
      (envDInputs G aug ψ Kum hψ hKum Θ.hle hη L Kθ) := by
  have hsj : Function.Surjective
      (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).hom :=
    (kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e.surjective
  exact ⟨Subgroup.map_comap_eq_self_of_surjective hsj _,
    Subgroup.map_comap_eq_self_of_surjective hsj _,
    Subgroup.map_comap_eq_self_of_surjective hsj _⟩

/-- **`cyclotomicRigidity envF = cyclotomicRigidity envD ∘ kummer`** (IUT II, Prop. 1.3): the
cyclotomic rigidity isomorphism of [EtTh], Cor. 2.19(i) computed on the Frobenius-like
environment is the one computed on the étale-like environment, composed with the Kummer
isomorphism. -/
theorem isCyc_envF_iff_envD (L Kθ : Subgroup G) (t m : (envF Θ htf).G) :
    (envFInputs Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer L Kθ).IsCyc t m ↔
      (envDInputs G aug ψ Kum hψ hKum Θ.hle hη L Kθ).IsCyc
        ((kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e t)
        ((kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).e m) :=
  ((kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer).isCyc_inputs_iff
    (kummer_respects Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer L Kθ) t m).symm

open scoped commutatorElement in
/-- **Cyclotomic rigidity of the Frobenius-like environment** (IUT II, Prop. 1.3; [EtTh],
Cor. 2.19(i), Lemma 5.9(v), Prop. 5.5): the cyclotomic rigidity isomorphism of `envF` (with the
inputs transported by `kummer`) sends `s⊓-Π_N(l)`, `l ∈ L = l·Δ_Θ`, to `δ(l) ∈ μ_N(Y)`; under
`kummer` this is the étale-like `s^alg(l) ↦ η(l)⁻¹`. The hypotheses are those of
`Env.cyclotomicRigidity_env` (MR15's Layer-B obligations, `FISlim` = MR13). -/
theorem isCyc_envF_iff [Finite μ] (hPY : Envelope.FISlim Θ.PY)
    (hG : ∀ τ : Gk, (∀ σ, τ * σ = σ * τ) → τ = 1) (hsurj : ∀ σ : Gk, ∃ h ∈ Θ.PY, aug h = σ)
    (L Kθ : Subgroup G) (hKL : Kθ ≤ L) (hLdd : L ≤ Θ.PYdd) (hLg : ∀ l ∈ L, aug l = 1)
    (hη13 : ∀ k (hk : k ∈ Θ.PYdd), k ∈ Kθ → η ⟨k, hk⟩ = 1)
    (hL : Subgroup.closure {c | c ∈ L ∧ ∃ a b, aug a = 1 ∧ b ∈ Θ.PY ∧ aug b = 1 ∧ c = ⁅a, b⁆} ⊔
      Kθ = L)
    (t m : (envF Θ htf).G) :
    (envFInputs Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer L Kθ).IsCyc t m ↔
      ∃ l : Θ.PYdd, (l : G) ∈ L ∧ t = Θ.sPi l ∧ m = Θ.inlE (Θ.delta l) := by
  set k := kummer Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer
  have hr := kummer_respects Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer L Kθ
  refine (cyclotomicRigidity_env aug ψ Kum Θ.hle hψ hKum hη hPY hG hsurj L Kθ hKL hLdd hLg hη13
    hL k hr.1 hr.2.1 hr.2.2 t m).trans ?_
  refine exists_congr fun l => and_congr_right fun hl => and_congr ?_ ?_
  · rw [← kummer_sPi Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer l]
    exact k.e.injective.eq_iff
  · rw [← ι_delta_eq Θ aug ψ ι hKummer l (hLg _ hl),
      ← kummer_inlE Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer]
    exact k.e.injective.eq_iff

open scoped commutatorElement in
/-- **The cyclotomic rigidity isomorphism of `envF` is the Kummer class of the theta function**
([EtTh], Prop. 4.3(iii), Prop. 5.5): `s⊓-Π_N(l) ↦ δ(l)`, and `δ(l)` is the inverse of the Kummer
unit `kummerUnit s⊓ s⊔ (σ π l)` of `l`. -/
theorem isCyc_envF_iff_kummerUnit [Finite μ] (hPY : Envelope.FISlim Θ.PY)
    (hG : ∀ τ : Gk, (∀ σ, τ * σ = σ * τ) → τ = 1) (hsurj : ∀ σ : Gk, ∃ h ∈ Θ.PY, aug h = σ)
    (L Kθ : Subgroup G) (hKL : Kθ ≤ L) (hLdd : L ≤ Θ.PYdd) (hLg : ∀ l ∈ L, aug l = 1)
    (hη13 : ∀ k (hk : k ∈ Θ.PYdd), k ∈ Kθ → η ⟨k, hk⟩ = 1)
    (hL : Subgroup.closure {c | c ∈ L ∧ ∃ a b, aug a = 1 ∧ b ∈ Θ.PY ∧ aug b = 1 ∧ c = ⁅a, b⁆} ⊔
      Kθ = L)
    (t m : (envF Θ htf).G) :
    (envFInputs Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer L Kθ).IsCyc t m ↔
      ∃ l : Θ.PYdd, (l : G) ∈ L ∧ t = Θ.sPi l ∧ m = Θ.inlE (Θ.delta l) ∧
        ((Θ.delta l : Θ.mu) : Aut Θ.Y) = (Θ.kummerUnitAut l)⁻¹ := by
  rw [isCyc_envF_iff Θ htf aug ψ Kum hψ hKum ι hact hKumF hKumF' hη hKummer hPY hG hsurj L Kθ hKL
    hLdd hLg hη13 hL]
  refine exists_congr fun l => ⟨fun ⟨hl, ht, hm⟩ => ⟨hl, ht, hm, ?_⟩,
    fun ⟨hl, ht, hm, _⟩ => ⟨hl, ht, hm⟩⟩
  exact deltaE_eq_kummer Θ.hs Θ.ht Θ.hb Θ.π Θ.hsfix Θ.N aug (psiF Θ ψ ι) hact Θ.htfix Θ.hFN l
    (hLg _ hl)

end Kummer

end TemperedFrobenioidData

end Frobenioid

end Iut
