/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.Genuine

/-!
# Pulling `ThetaAutLift` back along a map of theta settings (MR30 Phase I, WP-B0d)

`ThetaAutLift aug ψ Kum hle η` (`Env/Genuine.lean`) is the class-level form of [EtTh]
Thm. 1.6(iii) / Cor. 2.19(iii) used in this repository. This file proves, for abstract groups,
that it can be pulled back along a homomorphism `ι : PX → PX'` of theta settings. This is the
formal part of the deduction of [EtTh] Cor. 2.19(iii) for `X̲` (the curve of type `(1, ℤ/lℤ)`)
from Thm. 1.6(iii) for `X` (type `(1, 1)`) through [EtTh] Prop. 2.4.

The inputs are:

* `ι : PX →* PX'` continuous (in the application, `Π^tp_X̲ → Π^tp_X`);
* `gG : G ≃* G'` with `aug' ∘ ι = gG ∘ aug` (the two copies of `G_K`);
* `m : μ' ≃* μ` with `m (ψ' (gG g) ζ) = ψ g (m ζ)` (the two copies of `μ_N`);
* `hKum`: the Kummer cocycles correspond (`κ ∈ Kum ↔ m⁻¹ ∘ κ ∘ gG⁻¹ ∈ Kum'`);
* `hY`, `hYdd`: `ι⁻¹(PY') = PY` and `ι⁻¹(PYdd') = PYdd`;
* `hext`: every automorphism `α` of `PX` extends along `ι` to an automorphism `α'` of `PX'`
  (`α' ∘ ι = ι ∘ α`). In the application this is [EtTh] Prop. 2.4.

Results (all proved here, no hypothesis beyond the listed ones):

* **`thetaAutLift_pull`**: `ThetaAutLift` for `η'` on `PYdd'` implies `ThetaAutLift` for the
  pulled-back cocycle `m ∘ η' ∘ ι` on `PYdd`;
* **`thetaAutLift_of_cohomologous`**: `ThetaAutLift` depends only on the class of `η`;
* `cohomologous_cocyclesMap_repCocycle`: a representative of `ContH1.map … x` is cohomologous to
  the pull-back of a representative of `x` (so the two results combine for classes).

Nothing here is specific to [EtTh]; the content of the application lies in the hypotheses.
-/

noncomputable section

universe u

namespace Iut.EtaleTheta.Env

section Pull

variable {PX G μ PX' G' μ' : Type u} [Group PX] [Group G] [CommGroup μ] [TopologicalSpace PX]
  [TopologicalSpace μ]
  [Group PX'] [Group G'] [CommGroup μ'] [TopologicalSpace PX']
  [TopologicalSpace μ'] [DiscreteTopology μ']
  {aug : PX →* G} {ψ : G →* MulAut μ} {Kum : Subgroup (G → μ)}
  {PY PYdd : Subgroup PX} [PY.Normal] {hle : PYdd ≤ PY}
  {aug' : PX' →* G'} {ψ' : G' →* MulAut μ'} {Kum' : Subgroup (G' → μ')}
  {PY' PYdd' : Subgroup PX'} [PY'.Normal] {hle' : PYdd' ≤ PY'}
  (ι : PX →* PX') (gG : G ≃* G') (m : μ' ≃* μ)

/-- `kumMap σ u` is injective. -/
lemma kumMap_injective {G μ : Type u} [Group G] [CommGroup μ] (σ : G ≃* G) (u : μ ≃* μ) :
    Function.Injective (kumMap σ u) := fun κ κ' h => funext fun s => by
  have := congrFun h (σ s)
  simp only [kumMap, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.symm_apply_apply] at this
  exact u.injective this

/-- Membership in a subgroup preserved by `kumMap σ u` is invariant under `kumMap σ u`. -/
lemma kumMap_mem_iff {G μ : Type u} [Group G] [CommGroup μ] {σ : G ≃* G} {u : μ ≃* μ}
    {K : Subgroup (G → μ)} (hK : K.map (kumMap σ u) = K) (κ : G → μ) :
    kumMap σ u κ ∈ K ↔ κ ∈ K := by
  constructor
  · intro h
    rw [← hK] at h
    obtain ⟨κ₀, hκ₀, e⟩ := h
    rwa [← kumMap_injective σ u e]
  · intro h
    rw [← hK]
    exact ⟨κ, h, rfl⟩

/-- A subgroup is preserved by `kumMap σ u` as soon as membership is invariant under it. -/
lemma map_kumMap_eq_of_iff {G μ : Type u} [Group G] [CommGroup μ] {σ : G ≃* G} {u : μ ≃* μ}
    {K : Subgroup (G → μ)} (h : ∀ κ, kumMap σ u κ ∈ K ↔ κ ∈ K) : K.map (kumMap σ u) = K := by
  ext κ
  constructor
  · rintro ⟨κ₀, hκ₀, rfl⟩
    exact (h κ₀).2 hκ₀
  · intro hκ
    refine ⟨fun s => u.symm (κ (σ s)), (h _).1 ?_, ?_⟩ <;>
    · have e : kumMap σ u (fun s => u.symm (κ (σ s))) = κ := funext fun s => by
        simp [kumMap]
      first | exact e | rwa [e]

variable {ι gG m}

include hle hle' in
/-- **`ThetaAutLift` pulls back along a map of theta settings** (see the module docstring for the
hypotheses). The pulled-back cocycle is `g ↦ m (η' (ι g))` on `PYdd`. Proved; formal. -/
theorem thetaAutLift_pull (hι : Continuous ι) (haugι : ∀ x, aug' (ι x) = gG (aug x))
    (hψm : ∀ g ζ, m (ψ' (gG g) ζ) = ψ g (m ζ))
    (hKum : ∀ κ, κ ∈ Kum ↔ (fun s => m.symm (κ (gG.symm s))) ∈ Kum')
    (hY : ∀ x, ι x ∈ PY' ↔ x ∈ PY) (hYdd : ∀ x, ι x ∈ PYdd' ↔ x ∈ PYdd)
    (hext : ∀ α : PX ≃ₜ* PX, ∃ α' : PX' ≃ₜ* PX', ∀ x, α' (ι x) = ι (α x))
    {η' : PYdd' → μ'} (h : ThetaAutLift aug' ψ' Kum' hle' η') :
    ThetaAutLift aug ψ Kum hle (fun g => m (η' ⟨ι g, (hYdd g).2 g.2⟩)) := by
  intro α
  obtain ⟨α', hα'⟩ := hext α
  obtain ⟨σ', u', haug', hu', hPYdd', hPY', hKumMap', κ', hκ', δY', hδY', hδc', hconj', hcoh'⟩ :=
    h α'
  -- the transport `κ' ↦ m ∘ κ' ∘ gG` and its inverse
  have hm : ∀ g ζ, m.symm (ψ g ζ) = ψ' (gG g) (m.symm ζ) := fun g ζ => by
    rw [MulEquiv.symm_apply_eq, hψm, MulEquiv.apply_symm_apply]
  let σ : G ≃* G := gG.trans (σ'.trans gG.symm)
  let u : μ ≃* μ := m.symm.trans (u'.trans m)
  have haug : ∀ x, aug (α x) = σ (aug x) := fun x => by
    change aug (α x) = gG.symm (σ' (gG (aug x)))
    rw [MulEquiv.eq_symm_apply, ← haugι, ← hα', haug', haugι]
  have hu : ∀ g ζ, u (ψ g ζ) = ψ (σ g) (u ζ) := fun g ζ => by
    change m (u' (m.symm (ψ g ζ))) = ψ (gG.symm (σ' (gG g))) (m (u' (m.symm ζ)))
    rw [hm, hu', ← hψm, MulEquiv.apply_symm_apply]
  have hPYdd : ∀ x, α x ∈ PYdd ↔ x ∈ PYdd := fun x => by
    rw [← hYdd, ← hα', hPYdd', hYdd]
  have hPY : ∀ x, α x ∈ PY ↔ x ∈ PY := fun x => by
    rw [← hY, ← hα', hPY', hY]
  have hKumMap : Kum.map (kumMap σ u) = Kum := by
    refine map_kumMap_eq_of_iff fun κ => ?_
    have e : (fun s => m.symm (kumMap σ u κ (gG.symm s))) =
        kumMap σ' u' (fun s => m.symm (κ (gG.symm s))) := funext fun s => by
      simp [kumMap, σ, u]
    rw [hKum, hKum, e]
    exact kumMap_mem_iff hKumMap' _
  refine ⟨σ, u, haug, hu, hPYdd, hPY, hKumMap, fun s => m (κ' (gG s)), ?_,
    fun h => m (δY' ⟨ι h, (hY h).2 h.2⟩), ?_, ?_, ?_, ?_⟩
  · rw [hKum]
    convert hκ' using 1
    funext s
    simp
  · intro g h
    have e : (⟨ι ((g * h : PY) : PX), (hY _).2 (g * h).2⟩ : PY') =
        ⟨ι g, (hY _).2 g.2⟩ * ⟨ι h, (hY _).2 h.2⟩ := Subtype.ext (map_mul ι (g : PX) h)
    change m (δY' ⟨ι ((g * h : PY) : PX), _⟩) =
      m (δY' ⟨ι g, _⟩) * ψ (aug g) (m (δY' ⟨ι h, _⟩))
    rw [e, hδY', map_mul, ← hψm]
    change _ * m (ψ' (aug' (ι g)) _) = _
    rw [haugι]
  · exact continuous_of_discreteTopology.comp
      (hδc'.comp ((hι.comp continuous_subtype_val).subtype_mk _))
  · intro a
    obtain ⟨κ₁, hκ₁, ζ, hζ⟩ := hconj' (ι a)
    refine ⟨fun s => m (κ₁ (gG s)), ?_, m ζ, fun h => ?_⟩
    · rw [hKum]
      convert hκ₁ using 1
      funext s
      simp
    have e := congrArg m (hζ ⟨ι h, (hY h).2 h.2⟩)
    have hc : conjPY (ι a) ⟨ι h, (hY h).2 h.2⟩ =
        ⟨ι (conjPY a h : PX), (hY _).2 (conjPY a h).2⟩ :=
      Subtype.ext (by change _ = ι (a * h * a⁻¹); rw [map_mul, map_mul, map_inv]; rfl)
    have ha : ι a * ι h * (ι a)⁻¹ = ι (a * h * a⁻¹) := by rw [map_mul, map_mul, map_inv]
    rw [hc, ha] at e
    simp only [haugι, cob, map_mul m, map_inv m, hψm] at e
    simp only [cob]
    exact e
  · obtain ⟨ζ, hζ⟩ := hcoh'
    refine ⟨m ζ, fun g => ?_⟩
    have e := congrArg m (hζ ⟨ι g, (hYdd g).2 g.2⟩)
    have hg : (⟨ι (α g), (hYdd _).2 ((hPYdd g).2 g.2)⟩ : PYdd') =
        ⟨α' (ι g), (hPYdd' _).2 ((hYdd g).2 g.2)⟩ := Subtype.ext (hα' g).symm
    change m (u'.symm (m.symm (m (η' ⟨ι (α g), _⟩)))) = _
    rw [MulEquiv.symm_apply_apply, hg]
    change m (u'.symm (η' ⟨α' (ι g), _⟩)) = _ at e
    refine e.trans ?_
    simp only [map_mul, map_inv, resDD, actDD, act, MonoidHom.coe_comp, Function.comp_apply,
      Subgroup.coe_subtype, haugι, hψm]

include hle in
/-- **`ThetaAutLift` depends only on the class of `η`**: if `η₀` and `η` are cohomologous (for
the action of `PYdd` through `aug` and `ψ`), `ThetaAutLift` for `η₀` gives it for `η`. Proved. -/
theorem thetaAutLift_of_cohomologous {η₀ η : PYdd → μ}
    (hc : Cohomologous (actDD aug ψ PYdd) η₀ η) (h : ThetaAutLift aug ψ Kum hle η₀) :
    ThetaAutLift aug ψ Kum hle η := by
  intro α
  obtain ⟨σ, u, haug, hu, hPYdd, hPY, hKumMap, κ, hκ, δY, hδY, hδc, hconj, hcoh⟩ := h α
  refine ⟨σ, u, haug, hu, hPYdd, hPY, hKumMap, κ, hκ, δY, hδY, hδc, hconj, ?_⟩
  obtain ⟨ζ₀, hζ₀⟩ := hc
  obtain ⟨ζ, hζ⟩ := hcoh
  refine ⟨u.symm ζ₀ * ζ * ζ₀⁻¹, fun g => ?_⟩
  have hα : u.symm (ψ (aug (α g)) ζ₀) = ψ (aug g) (u.symm ζ₀) := by
    rw [MulEquiv.symm_apply_eq, hu, haug, MulEquiv.apply_symm_apply]
  have hp := hζ g
  change u.symm (η₀ ⟨α g, _⟩) = _ at hp
  change u.symm (η ⟨α g, _⟩) = _ * (η g * κ (aug g) * (resDD hle δY g)⁻¹) * _
  rw [hζ₀ ⟨α g, (hPYdd _).2 g.2⟩, hζ₀ g]
  simp only [actDD, act, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype] at hp ⊢
  rw [map_mul, map_mul, map_inv, hα, hp]
  simp only [map_mul, map_inv]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

end Pull

section Rep

variable {P μ : Type u} [Group P] [TopologicalSpace P] [CommGroup μ] [TopologicalSpace μ]
  [IsTopologicalGroup μ] [MulDistribMulAction P μ] {ρ : P →* MulAut μ}

/-- Two cocycles with the same class are cohomologous (for `ρ` inducing the action). -/
theorem cohomologous_of_mk_eq (hρ : ∀ g ζ, ρ g ζ = g • ζ) {c d : ContH1.cocycles P μ}
    (h : ContH1.mk c = ContH1.mk d) : Cohomologous ρ (c : P → μ) (d : P → μ) := by
  obtain ⟨z, hz⟩ := (ContH1.mk_eq_mk_iff c d).1 h
  refine ⟨z, fun g => ?_⟩
  have e := hz g
  rw [hρ]
  rw [div_eq_div_iff_mul_eq_mul] at e
  have e' : (d : P → μ) g = c g * z * (g • z)⁻¹ := by
    rw [← e]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  rw [e']
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- **A representative of `ContH1.map φ f x` is cohomologous to `f ∘ (a representative of x) ∘ φ`**
(proved, formal). -/
theorem cohomologous_repCocycle_map {Q ν : Type u} [Group Q] [TopologicalSpace Q] [CommGroup ν]
    [TopologicalSpace ν] [IsTopologicalGroup ν] [MulDistribMulAction Q ν]
    (hρ : ∀ g ζ, ρ g ζ = g • ζ) (φ : P →* Q) (hφ : Continuous φ) (f : ν →* μ) (hf : Continuous f)
    (hcomp : ∀ h m, f (φ h • m) = h • f m) (x : ContH1 Q ν) :
    Cohomologous ρ (fun g => f (repCocycle x (φ g)))
      (repCocycle (ContH1.map φ hφ f hf hcomp x)) := by
  have h : ContH1.mk (ContH1.cocyclesMap φ hφ f hf hcomp (Quotient.out x)) =
      ContH1.mk (Quotient.out (ContH1.map φ hφ f hf hcomp x)) := by
    rw [← ContH1.map_mk]
    change ContH1.map φ hφ f hf hcomp (Quotient.mk'' (Quotient.out x)) =
      Quotient.mk'' (Quotient.out (ContH1.map φ hφ f hf hcomp x))
    rw [Quotient.mk''_eq_mk, Quotient.mk''_eq_mk, Quotient.out_eq, Quotient.out_eq]
  exact cohomologous_of_mk_eq hρ h

end Rep

end Iut.EtaleTheta.Env
