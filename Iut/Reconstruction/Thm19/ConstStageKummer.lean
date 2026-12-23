/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.NFConjAssembly
import Iut.Reconstruction.Thm19.StageIso

/-!
# The conjugation property on `\bar{ℚ}` from the stages of constants (MR9 wave 9)

`Thm19/NFConjAssembly.lean` proves the conjugation property on `\bar{ℚ}` from a map `H` of the
whole colimit `lim→_V H¹(Π_V, Ẑ(1))` that intertwines the stage conjugations at **every** stage,
and an automorphism `σ` of `\bar{ℚ}` compatible with `H` on the Kummer classes of the algebraic
numbers. The proof (`coe_galois_of_kummerConstCompat`) only evaluates `H` at the **stages of
constants** `U_K` (`K / k` finite, the open `U` itself), on Kummer classes of constants. Here the
hypotheses are weakened accordingly, and the part about `H` is shown to hold for a canonical
family built from the automorphism alone:

* `constStage hτ K`: the stage `(K, τ)`, i.e. `U_K`; `ConstStageMaps hτ`: families of maps
  `H_K : H¹(Π_{U_K}, Ẑ(1)) →* lim→_V H¹(Π_V, Ẑ(1))`, one for each finite `K / k`;
* `ConstStageConjEquivariant αX H`: `StageConjEquivariant` asked only at the stages of constants;
  `KummerConstCompatConst N H σ`: `κ(σ c) = H_K (κ_K(c))` for the algebraic numbers `c ∈ K^×`;
* `restrictConst H`, **`constStageConjEquivariant_restrictConst`**,
  **`kummerConstCompatConst_restrictConst`**: a map `H` of the whole colimit with the properties
  of `NFConjAssembly.lean` restricts to a family with these weaker properties;
* **`constStageConjEquivariant_constStageMap`**: for an automorphism `αX` of `Π_U` over an
  automorphism `ψ` of `G_k` and any `αX`-equivariant automorphism `χ` of `Ẑ(1)`, the family
  `constStageMap` (`H_K = constH1Iso αX ψ χ K`, followed by the class map of the stage
  `U_{ψ(K)}`) has the stage-conjugation property at the stages of constants (`h1Congr_stageConj`
  with a lift of `αX(q)`; no Belyi cuspidalisation, no lift data);
* **`coe_galois_of_kummerConstCompatConst`**, **`exists_qbarConj_of_kummerConstCompatConst`**:
  the conclusions of `coe_galois_of_kummerConstCompat`, `exists_qbarConj_of_kummerConstCompat`
  from the weaker hypotheses.
-/

open CategoryTheory AlgebraicGeometry Pi1 Pi1.Orbifold KummerTheory KummerTheory.Curve
  AffOrbicurve WeilCurves.FunctionField CurvesJacobian CurvesJacobian.Kummer CurvesJacobian.Cusp
  CurvesJacobian.LocAn Belyi Belyi.Anabelian

universe u

noncomputable section

namespace Iut.Reconstruction.Thm19

set_option linter.unusedSectionVars false

/-- **`fieldOf H` is stable under an automorphism of `Ω` restricting to an element `g ∈ G_k`
that normalises `H`** (`mem_fieldOf_conj` for a normal `H`). -/
lemma mem_fieldOf_conj_of_normalizes {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
    (H : Subgroup (Gk k Ω)) (a : Ω ≃+* Ω) (g : Gk k Ω) (hag : ∀ y : kbar k Ω, a y = g y)
    (hH : ∀ h ∈ H, g⁻¹ * h * g ∈ H) {x : Ω} (hx : x ∈ fieldOf H) : a x ∈ fieldOf H := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hy' : y ∈ IntermediateField.fixedField H := hy
  rw [IntermediateField.mem_fixedField_iff] at hy'
  refine ⟨g y, (IntermediateField.mem_fixedField_iff _ _).2 fun h hh => ?_, (hag y).symm⟩
  have h2 : g⁻¹ (h (g y)) = y := hy' _ (hH h hh)
  have h3 : g (g⁻¹ (h (g y))) = g y := congrArg g h2
  exact (AlgEquiv.apply_symm_apply g _).symm.trans h3

section One

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsCurveOver k X] [IsIntegral X] {τ : X.functionField}
  {hτ : Transcendental k τ} [IsGalois (K₀ k (coordT τ)) (FFClosure X)] [CharZero (FFClosure X)]
  [IsAlgClosed (FFClosure X)]

variable (hτ) in
/-- **The stage of constants `(K, τ)`**: the open `U` itself, over the finite extension `K / k`. -/
abbrev constStage (K : IntermediateField k (FFClosure X)) [FiniteDimensional k K] :
    GStage k hτ :=
  ⟨K, τ, hτ, self_mem_chartRing k _⟩

variable (hτ) in
/-- Families of maps `H_K : H¹(Π_{U_K}, Ẑ(1)) →* lim→_V H¹(Π_V, Ẑ(1))` of the stages of
constants. -/
abbrev ConstStageMaps : Type u :=
  ∀ (K : IntermediateField k (FFClosure X)) [FiniteDimensional k K],
    H1G (constStage hτ K) →* H1Lim (curveGaloisData k hτ)

variable (hτ) in
/-- **`H` intertwines the stage conjugations along `αX` at the stages of constants**: as
`StageConjEquivariant`, but only for the stages `U_K` (the source stage of a conjugation is a
stage of constants; the target stage is arbitrary). -/
def ConstStageConjEquivariant (αX : Pi (curveGaloisData k hτ) ≃* Pi (curveGaloisData k hτ))
    (H : ConstStageMaps hτ) : Prop :=
  ∀ (q : Pi (curveGaloisData k hτ)) (a : FFClosure X ≃+* FFClosure X)
    (hfix : ∀ x ∈ F (curveGaloisData k hτ), a x = x),
    (∀ z : kbar k (FFClosure X), a z = piToGk (curveGaloisData k hτ) q z) →
    ∀ (K : IntermediateField k (FFClosure X)) [FiniteDimensional k K] (hK : ∀ x ∈ K, a x ∈ K)
      (w : H1G (constStage hτ K)),
      ∃ (g' : GStage k hτ) (a₂ : FFClosure X ≃+* FFClosure X)
        (hfix₂ : ∀ x ∈ F (curveGaloisData k hτ), a₂ x = x) (hK₂ : ∀ x ∈ g'.K, a₂ x ∈ g'.K)
        (w' : H1G g'),
        (∀ z : kbar k (FFClosure X), a₂ z = piToGk (curveGaloisData k hτ) (αX q) z) ∧
          H K w = ofG g' w' ∧
          H K ((constStage hτ K).conj a hfix hK w) = ofG g' (g'.conj a₂ hfix₂ hK₂ w')

/-- **`σ` is compatible with the maps of the stages of constants on the Kummer classes of the
algebraic numbers**: for `c ∈ K^×` algebraic and an NF-rational unit `u'` equal to `σ c`,
`κ(u') = H_K (κ_K(c))`. -/
def KummerConstCompatConst (N : NFModel (curveGaloisData k hτ)) (H : ConstStageMaps hτ)
    (σ : algebraicClosure ℚ (FFClosure X) ≃+* algebraicClosure ℚ (FFClosure X)) : Prop :=
  ∀ (K : IntermediateField k (FFClosure X)) [FiniteDimensional k K] (c : Kˣ)
    (y : algebraicClosure ℚ (FFClosure X)) (u' : (fnf N)ˣ),
    (y : FFClosure X) = algebraMap K (FFClosure X) c →
    ((u' : fnf N) : FFClosure X) = σ y →
      kummerNF N (mem_range_of_isAlgebraic_F k hτ) u' =
        H K (kummerMapZHat (constStage hτ K).data (constUnit _ c))

/-! ### The weaker hypotheses follow from those of `NFConjAssembly.lean` -/

/-- The restriction of a map of the colimit to the stages of constants. -/
def restrictConst (H : H1Lim (curveGaloisData k hτ) →* H1Lim (curveGaloisData k hτ)) :
    ConstStageMaps hτ :=
  fun K [FiniteDimensional k K] => H.comp (ofG (constStage hτ K))

/-- **The stage-conjugation property restricts to the stages of constants.** -/
theorem constStageConjEquivariant_restrictConst
    {αX : Pi (curveGaloisData k hτ) ≃* Pi (curveGaloisData k hτ)}
    {H : H1Lim (curveGaloisData k hτ) →* H1Lim (curveGaloisData k hτ)}
    (hH : StageConjEquivariant hτ αX H) : ConstStageConjEquivariant hτ αX (restrictConst H) := by
  intro q a hfix hag K _ hK w
  exact hH q a hfix hag (constStage hτ K) hK w

/-- **Kummer compatibility restricts to the stages of constants** (`kummerNF_eq_ofG_const`). -/
theorem kummerConstCompatConst_restrictConst [Fact (IsTorallyKummerFaithful k)]
    (N : NFModel (curveGaloisData k hτ))
    (H : H1Lim (curveGaloisData k hτ) →* H1Lim (curveGaloisData k hτ))
    (σ : algebraicClosure ℚ (FFClosure X) ≃+* algebraicClosure ℚ (FFClosure X))
    (hσ : KummerConstCompat N H σ) : KummerConstCompatConst N (restrictConst H) σ := by
  intro K _ c y u' hy hu'
  have hy0 : (y : FFClosure X) ≠ 0 := by
    rw [hy]
    exact fun h0 => c.ne_zero ((map_eq_zero_iff _ (algebraMap K (FFClosure X)).injective).1 h0)
  let u : (fnf N)ˣ := Units.mk0 (constQ N y) fun h0 => hy0 (congrArg Subtype.val h0 :)
  have e := kummerNF_eq_ofG_const N (constStage hτ K) c u hy
  exact (hσ y u u' rfl hu').trans (congrArg H e)

/-- `Π_U ↠ G_k` for the Galois model of a curve (`hToGk_surjective`). -/
lemma piToGk_surjective_galois : Function.Surjective (piToGk (curveGaloisData k hτ)) := by
  intro g
  obtain ⟨h, rfl⟩ := hToGk_surjective (curveGaloisData k hτ) (mem_range_of_isAlgebraic_F k hτ) g
  exact ⟨h, piToGk_mk _ h⟩

/-! ### The canonical family of the stages of constants -/

section Canonical

variable (αX : Pi (curveGaloisData k hτ) ≃ₜ* Pi (curveGaloisData k hτ))
  (ψ : Gk k (FFClosure X) ≃* Gk k (FFClosure X))
  (he : ∀ p, piToGk (curveGaloisData k hτ) (αX p) = ψ (piToGk (curveGaloisData k hτ) p))
  (χ : ZHatOne (F (curveGaloisData k hτ)) (FFClosure X) ≃ₜ*
    ZHatOne (F (curveGaloisData k hτ)) (FFClosure X))
  (hχ : ∀ p z, χ (p • z) = αX p • χ z)

/-- **The canonical maps of the stages of constants**: `H_K = constH1Iso αX ψ χ K` (the restriction
of `αX` to `Π_{U_K} ≃ Π_{U_{ψ(K)}}`, coefficients `χ`), followed by the class map of the stage
`U_{ψ(K)}`, `G_{ψ(K)} = ψ(G_K)`. -/
def constStageMap : ConstStageMaps hτ := fun K [FiniteDimensional k K] =>
  haveI := finiteDimensional_constField αX ψ he piToGk_surjective_galois K
  (ofG (constStage hτ (constField ψ K))).comp
    (constH1Iso αX ψ he piToGk_surjective_galois χ hχ K).toMonoidHom

set_option maxHeartbeats 1600000 in
-- the coefficients and the conjugations at the stages unify slowly (as in `nfConst_galois`)
set_option synthInstance.maxHeartbeats 400000 in
-- the group structures on the quotients `Π_{U_K}` and their actions are found slowly
/-- **The canonical family has the stage-conjugation property at the stages of constants.** For a
lift `a` of `q` with `a(K) ⊆ K`, a lift `a₂` of `αX(piOf a)` maps `ψ(K)` into itself (`ψ(q)`
normalises `ψ(G_K)`), acts on `k̄` as `αX(q)`, and the stage isomorphisms intertwine the
conjugations by `a` and `a₂` (`h1Congr_stageConj`). -/
theorem constStageConjEquivariant_constStageMap :
    ConstStageConjEquivariant hτ αX.toMulEquiv (constStageMap αX ψ he χ hχ) := by
  intro q a hfix hag K _ hK w
  haveI := finiteDimensional_constField αX ψ he piToGk_surjective_galois K
  -- a lift `a₂` of `αX(piOf a)`
  obtain ⟨ã₂, hã₂⟩ := QuotientGroup.mk_surjective
    (αX (piOf (curveGaloisData k hτ) a hfix))
  let a₂ : FFClosure X ≃+* FFClosure X :=
    (ã₂ : FFClosure X ≃ₐ[K₀ k (coordT τ)] FFClosure X).toRingEquiv
  have hfix₂ : ∀ x ∈ F (curveGaloisData k hτ), a₂ x = x := fun x hx =>
    fixes_of_mem_F ã₂.2 ⟨x, hx⟩
  -- `piOf a` and `q` have the same image in `G_k`
  have hpa : piToGk (curveGaloisData k hτ) (piOf (curveGaloisData k hτ) a hfix) =
      piToGk (curveGaloisData k hτ) q := by
    have h1 : piOf (curveGaloisData k hτ) a hfix =
        ((⟨algOf (curveGaloisData k hτ) a hfix, algOf_mem (curveGaloisData k hτ) a hfix⟩ :
          (curveGaloisData k hτ).H) : Pi (curveGaloisData k hτ)) := rfl
    rw [h1, piToGk_mk]
    apply AlgEquiv.ext
    intro z
    apply Subtype.ext
    rw [← hag z]
    exact algebraMap_hToGk_apply _ _ z
  have hgal : piToGk (curveGaloisData k hτ) (αX.toMulEquiv q) =
      piToGk (curveGaloisData k hτ) (αX (piOf (curveGaloisData k hτ) a hfix)) := by
    change piToGk (curveGaloisData k hτ) (αX q) = _
    rw [he, he, hpa]
  have hag₂ : ∀ z : kbar k (FFClosure X),
      a₂ z = piToGk (curveGaloisData k hτ) (αX.toMulEquiv q) z := fun z => by
    rw [hgal, ← hã₂, piToGk_mk]
    exact (algebraMap_hToGk_apply _ ã₂ z).symm
  -- `ψ(q)` normalises `ψ(G_K)`, so `a₂` maps `ψ(K)` into itself
  have hnorm : ∀ n ∈ (gkFix K).map ψ.toMonoidHom,
      (ψ (piToGk (curveGaloisData k hτ) q))⁻¹ * n * ψ (piToGk (curveGaloisData k hτ) q) ∈
        (gkFix K).map ψ.toMonoidHom := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Subgroup.mem_map.1 hn
    refine Subgroup.mem_map.2
      ⟨(piToGk (curveGaloisData k hτ) q)⁻¹ * m * piToGk (curveGaloisData k hτ) q, ?_,
        by simp only [MulEquiv.coe_toMonoidHom, map_mul, map_inv]⟩
    rw [mem_gkFix_iff] at hm ⊢
    intro c
    have h1 : piToGk (curveGaloisData k hτ) q
        (⟨algebraMap K (FFClosure X) c, algebraMap_mem_kbar c⟩ : kbar k (FFClosure X)) =
        (⟨algebraMap K (FFClosure X) ⟨a c, hK c c.2⟩,
          algebraMap_mem_kbar (⟨a c, hK c c.2⟩ : K)⟩ : kbar k (FFClosure X)) :=
      Subtype.ext (hag _).symm
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h1, hm, ← h1, AlgEquiv.aut_inv,
      AlgEquiv.symm_apply_apply]
  have hag₂' : ∀ z : kbar k (FFClosure X),
      a₂ z = ψ (piToGk (curveGaloisData k hτ) q) z := fun z => by
    rw [hag₂ z, show αX.toMulEquiv q = αX q from rfl, he]
  have hK₂ : ∀ x ∈ constField ψ K, a₂ x ∈ constField ψ K := fun x hx =>
    mem_fieldOf_conj_of_normalizes _ a₂ _ hag₂' hnorm hx
  have hea : αX (piOf (curveGaloisData k hτ) a hfix) = piOf (curveGaloisData k hτ) a₂ hfix₂ := by
    have e2 : piOf (curveGaloisData k hτ) a₂ hfix₂ = (ã₂ : Pi (curveGaloisData k hτ)) :=
      congrArg (fun σ : (curveGaloisData k hτ).H => (σ : Pi (curveGaloisData k hτ)))
        (Subtype.ext (AlgEquiv.ext fun _ => rfl))
    rw [e2, hã₂]
  refine ⟨constStage hτ (constField ψ K), a₂, hfix₂, hK₂,
    constH1Iso αX ψ he piToGk_surjective_galois χ hχ K w, hag₂, rfl, ?_⟩
  change ofG (constStage hτ (constField ψ K))
      (constH1Iso αX ψ he piToGk_surjective_galois χ hχ K
        ((constStage hτ K).conj a hfix hK w)) = _
  refine congrArg (ofG (constStage hτ (constField ψ K))) ?_
  exact h1Congr_stageConj αX ψ he piToGk_surjective_galois χ hχ K a hfix hK a₂ hfix₂ hK₂
    (curveGaloisData_H_le k hτ) (curveGaloisData_H_le k hτ) hea w

end Canonical

/-! ### The conjugation property from the stages of constants -/

set_option maxHeartbeats 1600000 in
-- the stages, their conjugations and the colimit unify slowly (as in `nfConst_galois`)
/-- **Galois equivariance on `\bar{ℚ}` from the stages of constants**
(`coe_galois_of_kummerConstCompat` with the weaker hypotheses): if the family `H` intertwines the
stage conjugations along `αX` at the stages of constants and `σ` is compatible with `H` on the
Kummer classes of the algebraic numbers, then `σ (q · y) = αX(q) · σ y` for `q ∈ Π_U` and
`y ∈ \bar{ℚ}`. -/
theorem coe_galois_of_kummerConstCompatConst [Fact (IsTorallyKummerFaithful k)]
    (N : NFModel (curveGaloisData k hτ))
    (αX : Pi (curveGaloisData k hτ) ≃* Pi (curveGaloisData k hτ)) (H : ConstStageMaps hτ)
    (hH : ConstStageConjEquivariant hτ αX H)
    (σ : algebraicClosure ℚ (FFClosure X) ≃+* algebraicClosure ℚ (FFClosure X))
    (hσ : KummerConstCompatConst N H σ) (q : Pi (curveGaloisData k hτ))
    (y y' : algebraicClosure ℚ (FFClosure X)) (hy : (y : FFClosure X) ∈ kbar k (FFClosure X))
    (hy' : (y' : FFClosure X) =
      (piToGk (curveGaloisData k hτ) q ⟨(y : FFClosure X), hy⟩ : FFClosure X))
    (hz : ((σ y : algebraicClosure ℚ (FFClosure X)) : FFClosure X) ∈ kbar k (FFClosure X)) :
    ((σ y' : algebraicClosure ℚ (FFClosure X)) : FFClosure X) =
      (piToGk (curveGaloisData k hτ) (αX q) ⟨((σ y : algebraicClosure ℚ (FFClosure X)) :
        FFClosure X), hz⟩ : FFClosure X) := by
  by_cases hy0 : y = 0
  · subst hy0
    have key : ∀ (r : Pi (curveGaloisData k hτ)) (c : algebraicClosure ℚ (FFClosure X)),
        c = 0 → ∀ h : (c : FFClosure X) ∈ kbar k (FFClosure X),
          (piToGk (curveGaloisData k hτ) r ⟨(c : FFClosure X), h⟩ : FFClosure X) = 0 := by
      rintro r c rfl h
      exact congrArg Subtype.val (map_zero (piToGk (curveGaloisData k hτ) r))
    have hy'0 : y' = 0 := Subtype.ext (hy'.trans (key q 0 rfl hy))
    subst hy'0
    exact (congrArg Subtype.val (map_zero σ)).trans (key (αX q) (σ 0) (map_zero σ) hz).symm
  -- a lift `a` of `q`
  obtain ⟨ã, rfl⟩ := QuotientGroup.mk_surjective q
  let a : FFClosure X ≃+* FFClosure X :=
    (ã : FFClosure X ≃ₐ[K₀ k (coordT τ)] FFClosure X).toRingEquiv
  have hfix : ∀ x ∈ F (curveGaloisData k hτ), a x = x := fun x hx => fixes_of_mem_F ã.2 ⟨x, hx⟩
  have hag : ∀ w : kbar k (FFClosure X),
      a w = piToGk (curveGaloisData k hτ) (ã : Pi (curveGaloisData k hτ)) w := fun w => by
    rw [piToGk_mk]
    exact (algebraMap_hToGk_apply _ ã w).symm
  -- the stage of constants `U_{K₁}`, `K₁ = fieldOf N₁ ∋ y` Galois over `k`
  have hya : IsAlgebraic k (y : FFClosure X) := mem_algebraicClosure_iff.1 hy
  obtain ⟨N₁, hN₁n, hN₁o, -, hyN₁⟩ :=
    (⟨⊥, τ, hτ, self_mem_chartRing k _⟩ : GStage k hτ).exists_fieldOf _ hya
  haveI : FiniteDimensional k (fieldOf N₁) := finiteDimensional_fieldOf hN₁o
  have hK₁ : ∀ x ∈ fieldOf N₁, a x ∈ fieldOf N₁ := fun x hx =>
    mem_fieldOf_conj N₁ a (piToGk (curveGaloisData k hτ) (ã : Pi (curveGaloisData k hτ))) hag hx
  have hyne : (y : FFClosure X) ≠ 0 := fun h0 => hy0 (Subtype.ext h0)
  have hya' : a (y : FFClosure X) = (y' : FFClosure X) := by
    rw [hy']
    exact hag ⟨(y : FFClosure X), hy⟩
  have hy'ne : (y' : FFClosure X) ≠ 0 := by
    rw [← hya']
    exact fun h0 => hyne ((map_eq_zero_iff a a.injective).1 h0)
  have hσne : ∀ c : algebraicClosure ℚ (FFClosure X), (c : FFClosure X) ≠ 0 →
      ((σ c : algebraicClosure ℚ (FFClosure X)) : FFClosure X) ≠ 0 := fun c hc h0 =>
    hc (congrArg Subtype.val ((map_eq_zero_iff σ σ.injective).1 (Subtype.ext h0)))
  have hy'N₁ : (y' : FFClosure X) ∈ fieldOf N₁ := by
    rw [← hya']
    exact hK₁ _ hyN₁
  let c₁ : (fieldOf N₁)ˣ := Units.mk0 ⟨y, hyN₁⟩ fun h0 => hyne (congrArg Subtype.val h0 :)
  let c₁' : (fieldOf N₁)ˣ := Units.mk0 ⟨y', hy'N₁⟩ fun h0 => hy'ne (congrArg Subtype.val h0 :)
  let w₁ : H1G (constStage hτ (fieldOf N₁)) :=
    kummerMapZHat (constStage hτ (fieldOf N₁)).data (constUnit _ c₁)
  -- conjugation by `a` at the stage of constants is the Kummer class of `a(y) = y'`
  have hconj : (constStage hτ (fieldOf N₁)).conj a hfix hK₁ w₁ =
      kummerMapZHat (constStage hτ (fieldOf N₁)).data (constUnit _ c₁') :=
    conjPiH1_kummerMapZHat _ _ _ _ _ _ _ _ (by exact hya'.symm)
  -- `H` carries the stage and the conjugation to a stage `g'` and a lift `a₂` of `αX(q)`
  obtain ⟨g', a₂, hfix₂, hK₂, w', hag₂, e1, e2⟩ := hH _ a hfix hag (fieldOf N₁) hK₁ w₁
  let fσ : (fnf N)ˣ := Units.mk0 (constQ N (σ y)) fun h0 => hσne y hyne (congrArg Subtype.val h0 :)
  let fσ' : (fnf N)ˣ := Units.mk0 (constQ N (σ y')) fun h0 =>
    hσne y' hy'ne (congrArg Subtype.val h0 :)
  have k2 : ofG g' w' = kummerNF N (mem_range_of_isAlgebraic_F k hτ) fσ :=
    e1.symm.trans (hσ (fieldOf N₁) c₁ y fσ rfl rfl).symm
  have k1 : kummerNF N (mem_range_of_isAlgebraic_F k hτ) fσ' =
      ofG g' (g'.conj a₂ hfix₂ hK₂ w') := by
    rw [hσ (fieldOf N₁) c₁' y' fσ' rfl rfl, ← hconj, e2]
  have hza : IsAlgebraic ℚ (a₂ ((σ y : algebraicClosure ℚ (FFClosure X)) : FFClosure X)) :=
    isAlgebraic_rat_map a₂.toRingHom (mem_algebraicClosure_iff.1 (σ y).2)
  have hzne : a₂ ((σ y : algebraicClosure ℚ (FFClosure X)) : FFClosure X) ≠ 0 := fun h0 =>
    hσne y hyne ((map_eq_zero_iff a₂ a₂.injective).1 h0)
  let fz : (fnf N)ˣ := Units.mk0 ⟨_, N.algebraic_mem _ hza⟩ fun h0 =>
    hzne (congrArg Subtype.val h0 :)
  have k3 := ofG_stageConj_eq a₂ hfix₂ N
    (piToGk (curveGaloisData k hτ) (αX (ã : Pi (curveGaloisData k hτ)))) hag₂ g' hK₂ w' fσ fz
    (mem_algebraicClosure_iff.1 hz) rfl k2
  have hinj := kummerNF_injective N (mem_range_of_isAlgebraic_F k hτ) (k1.trans k3)
  have e3 := congrArg (fun u : (fnf N)ˣ => ((u : fnf N) : FFClosure X)) hinj
  refine e3.trans ?_
  exact hag₂ ⟨((σ y : algebraicClosure ℚ (FFClosure X)) : FFClosure X), hz⟩

/-- **The conjugation property on `\bar{ℚ}` from the stages of constants** (the shape of `NFConj`,
`PrimeStrip/LocalArithBridge.lean`; `exists_qbarConj_of_kummerConstCompat` with the weaker
hypotheses). -/
theorem exists_qbarConj_of_kummerConstCompatConst [Fact (IsTorallyKummerFaithful k)]
    (N : NFModel (curveGaloisData k hτ))
    (αX : Pi (curveGaloisData k hτ) ≃* Pi (curveGaloisData k hτ)) (H : ConstStageMaps hτ)
    (hH : ConstStageConjEquivariant hτ αX H)
    (σ : algebraicClosure ℚ (FFClosure X) ≃+* algebraicClosure ℚ (FFClosure X))
    (hσ : KummerConstCompatConst N H σ) :
    ∃ σ' : algebraicClosure ℚ (kbar k (FFClosure X)) ≃+*
        algebraicClosure ℚ (kbar k (FFClosure X)),
      ∀ (q : Pi (curveGaloisData k hτ)) (x y : algebraicClosure ℚ (kbar k (FFClosure X))),
        (y : kbar k (FFClosure X)) = piToGk (curveGaloisData k hτ) q x →
          (σ' y : kbar k (FFClosure X)) = piToGk (curveGaloisData k hτ) (αX q) (σ' x) := by
  refine ⟨(qbarKbarEquiv k (FFClosure X)).trans (σ.trans (qbarKbarEquiv k (FFClosure X)).symm),
    fun q x y hxy => Subtype.ext ?_⟩
  exact coe_galois_of_kummerConstCompatConst N αX H hH σ hσ q (qbarKbarEquiv k (FFClosure X) x)
    (qbarKbarEquiv k (FFClosure X) y) (x : kbar k (FFClosure X)).2
    (congrArg Subtype.val hxy :) (mem_kbar_of_isAlgebraic (mem_algebraicClosure_iff.1
      (σ (qbarKbarEquiv k (FFClosure X) x)).2))

end One

end Iut.Reconstruction.Thm19
