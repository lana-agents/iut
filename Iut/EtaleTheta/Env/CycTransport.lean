/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.Model

/-!
# Change of cyclotome for model mono-theta environments (MR23)

* `Env.envYCyc`, `Env.envYCycₜ`: for an isomorphism of cyclotomes `ι : μ ≃* μ'` compatible with
  the actions of `G` (`hι`), the isomorphism `(m, g) ↦ (ι m, g)` of `Π_Y[μ]` with `Π_Y[μ']`;
* `Env.map_DY_envYCyc`: it maps the subgroup `D` of Kummer twists and conjugations to the
  corresponding subgroup for the transported Kummer cocycles;
* `Env.modelEnvCycIso`: the induced **isomorphism of model mono-theta environments**
  `modelEnv(μ, η) ≅ modelEnv(μ', ι ∘ η)` ([EtTh], Def. 2.13(ii));
* `Env.modelEnvIsoOfCohomologous`: for cohomologous theta cocycles the identity of `Π_Y[μ]` is an
  isomorphism of model environments.

These are used for the Kummer isomorphism between the Frobenius-like and the étale-like
mono-theta environments (IUT II, Prop. 1.3; `Iut/Multiradial/MonoTheta/Env.lean`), where the
Frobenius-like cyclotome `μ_N(Y)` is identified with the étale-like one.
-/

namespace Iut

open SemidirectProduct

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
  left_inv _ := Subtype.ext ((envXCyc aug ψ ψ' ι hι).symm_apply_apply _)
  right_inv _ := Subtype.ext ((envXCyc aug ψ ψ' ι hι).apply_symm_apply _)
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
        ((twist κ' (hKum' κ' hκ') * MulAut.conj x' : MulAut (EnvX aug ψ')) w) := by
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
        (thetaSection aug ψ' hle hη').range.map
          (MulAut.conj (inlY aug ψ' PY (ι ζ))).toMonoidHom := by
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

end Iut
