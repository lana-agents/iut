/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.GalEquiv
import Iut.Reconstruction.Thm19.NFConstQbar

/-!
# The conjugation property on `\bar{ℚ}` from Kummer-compatible constants (MR9 wave 8, track B)

The global chain of [AbsTopIII] Thm 1.9 ends with two steps: `nfConst_galois`
(`Thm19/GalEquiv.lean`: the field isomorphism of the NF-portions is Galois equivariant on the
constants) and the restriction to the constants (`kbarRestrict`, `NFConstEquiv.lean`). Both use
only two properties of the data built before them: the field isomorphism is compatible, on the
Kummer classes of the constants, with the colimit map `H` of `lim→_V H¹(Π_V, Ẑ(1))` induced by
the automorphism; and `H` intertwines the conjugation of a stage by a lift of `q ∈ Π_U` with the
conjugation of another stage by a lift of `αX(q)`. This file proves the two steps from these two
properties, for one curve over any torally Kummer-faithful field `k` of characteristic `0`
(e.g. `k/ℚ_p` finite) and constants in `\bar{ℚ} ⊆ k̄` (the constants of the NF-portion):

* `StageConjEquivariant αX H`: the stage-conjugation property of `H` (the property
  `h1Congr_stageConj` gives the global `h1LimCycloEquiv` along its lift data);
* `KummerConstCompat N H σ`: `κ(σ c) = H (κ c)` for the Kummer classes of the algebraic numbers
  `c ≠ 0` (`kummerNF`; in the global chain `kummerNF_nfRingEquiv` restricted to constants);
* **`coe_galois_of_kummerConstCompat`**: then `σ (q · c) = αX(q) · σ c` for `q ∈ Π_U` and
  `c ∈ \bar{ℚ}` (the proof of `nfConst_galois`, for a single curve and `\bar{ℚ}` instead of `k̄`);
* `qbarKbarEquiv`: `\bar{ℚ}` inside `k̄` is `\bar{ℚ}` inside `Ω`;
* **`exists_qbarConj_of_kummerConstCompat`**: the conjugation property on `\bar{ℚ}` (the shape of
  `NFConj`, `PrimeStrip/LocalArithBridge.lean`);
* `kummerConstCompat_qbarRestrict`: a ring automorphism `ψ` of the NF-portion with
  `κ(ψ f) = H (κ f)` (the output `kummerNF_nfRingEquiv` of `RecTripleIso`) gives
  `KummerConstCompat N H (qbarRestrict N N ψ)`;
* `isTorallyKummerFaithful_of_finite_padic`: finite extensions of `ℚ_p` (given as `ℚ_p`-algebras)
  are torally Kummer-faithful.
-/

open CategoryTheory AlgebraicGeometry Pi1 Pi1.Orbifold KummerTheory KummerTheory.Curve
  AffOrbicurve WeilCurves.FunctionField CurvesJacobian CurvesJacobian.Kummer CurvesJacobian.Cusp
  CurvesJacobian.LocAn Belyi Belyi.Anabelian

universe u

noncomputable section

namespace Iut.Reconstruction.Thm19

/-- **Finite extensions of `ℚ_p` are torally Kummer-faithful** (`k` given as a finite
`ℚ_p`-algebra; from `isTorallyKummerFaithful_padic`, since a finite extension of `k` is one of
`ℚ_p`). -/
theorem isTorallyKummerFaithful_of_finite_padic (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] : IsTorallyKummerFaithful k := by
  intro L _ _ _
  letI : Algebra ℚ_[p] L := ((algebraMap k L).comp (algebraMap ℚ_[p] k)).toAlgebra
  haveI : IsScalarTower ℚ_[p] k L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : FiniteDimensional ℚ_[p] L := Module.Finite.trans k L
  exact isTorallyKummerFaithful_padic p L

section Qbar

variable (k Ω : Type u) [Field k] [Field Ω] [Algebra k Ω] [CharZero k] [CharZero Ω]

/-- **`\bar{ℚ}` inside `k̄` is `\bar{ℚ}` inside `Ω`** (`x ↦ x`). -/
def qbarKbarEquiv : algebraicClosure ℚ (kbar k Ω) ≃+* algebraicClosure ℚ Ω where
  toFun x := ⟨((x : kbar k Ω) : Ω), mem_algebraicClosure_iff.2
    (isAlgebraic_rat_map (algebraMap (kbar k Ω) Ω) (mem_algebraicClosure_iff.1 x.2))⟩
  invFun y := ⟨⟨y, mem_kbar_of_isAlgebraic (mem_algebraicClosure_iff.1 y.2)⟩,
    mem_algebraicClosure_iff.2 ((isAlgebraic_algHom_iff (algebraMap (kbar k Ω) Ω).toRatAlgHom
      (algebraMap (kbar k Ω) Ω).injective).1 (mem_algebraicClosure_iff.1 y.2))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

@[simp] lemma coe_qbarKbarEquiv (x : algebraicClosure ℚ (kbar k Ω)) :
    ((qbarKbarEquiv k Ω x : algebraicClosure ℚ Ω) : Ω) = ((x : kbar k Ω) : Ω) := rfl

@[simp] lemma coe_coe_qbarKbarEquiv_symm (y : algebraicClosure ℚ Ω) :
    (((qbarKbarEquiv k Ω).symm y : kbar k Ω) : Ω) = y := rfl

end Qbar

section One

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsCurveOver k X] [IsIntegral X] {τ : X.functionField}
  {hτ : Transcendental k τ} [IsGalois (K₀ k (coordT τ)) (FFClosure X)] [CharZero (FFClosure X)]
  [IsAlgClosed (FFClosure X)]

variable (hτ) in
/-- **`H` intertwines the stage conjugations along `αX`**: for `q ∈ Π_U`, a lift `a` of `q`
(fixing `F`, acting on `k̄` as `q`), a stage `g` with `a(K₁) ⊆ K₁` and `w ∈ H¹(Π_g, Ẑ(1))`, there
are a stage `g'`, a lift `a₂` of `αX(q)` (on `k̄`) with `a₂(K₁') ⊆ K₁'` and `w'` with
`H [g, w] = [g', w']` and `H [g, a_* w] = [g', (a₂)_* w']`. For the colimit map induced by an
isomorphism along lift data this is `h1Congr_stageConj` (as used in `nfConst_galois`). -/
def StageConjEquivariant (αX : Pi (curveGaloisData k hτ) ≃* Pi (curveGaloisData k hτ))
    (H : H1Lim (curveGaloisData k hτ) →* H1Lim (curveGaloisData k hτ)) : Prop :=
  ∀ (q : Pi (curveGaloisData k hτ)) (a : FFClosure X ≃+* FFClosure X)
    (hfix : ∀ x ∈ F (curveGaloisData k hτ), a x = x),
    (∀ z : kbar k (FFClosure X), a z = piToGk (curveGaloisData k hτ) q z) →
    ∀ (g : GStage k hτ) (hgK : ∀ x ∈ g.K, a x ∈ g.K) (w : H1G g),
      ∃ (g' : GStage k hτ) (a₂ : FFClosure X ≃+* FFClosure X)
        (hfix₂ : ∀ x ∈ F (curveGaloisData k hτ), a₂ x = x) (hK₂ : ∀ x ∈ g'.K, a₂ x ∈ g'.K)
        (w' : H1G g'),
        (∀ z : kbar k (FFClosure X), a₂ z = piToGk (curveGaloisData k hτ) (αX q) z) ∧
          H (ofG g w) = ofG g' w' ∧
          H (ofG g (g.conj a hfix hgK w)) = ofG g' (g'.conj a₂ hfix₂ hK₂ w')

/-- **`σ` is compatible with `H` on the Kummer classes of the algebraic numbers**: if the
NF-rational units `u`, `u'` are the constants `c ≠ 0` and `σ c`, then `κ(u') = H (κ(u))`. -/
def KummerConstCompat (N : NFModel (curveGaloisData k hτ))
    (H : H1Lim (curveGaloisData k hτ) →* H1Lim (curveGaloisData k hτ))
    (σ : algebraicClosure ℚ (FFClosure X) ≃+* algebraicClosure ℚ (FFClosure X)) : Prop :=
  ∀ (c : algebraicClosure ℚ (FFClosure X)) (u u' : (fnf N)ˣ),
    ((u : fnf N) : FFClosure X) = c → ((u' : fnf N) : FFClosure X) = σ c →
      kummerNF N (mem_range_of_isAlgebraic_F k hτ) u' =
        H (kummerNF N (mem_range_of_isAlgebraic_F k hτ) u)

/-- A ring automorphism of the NF-portion compatible with `H` on all Kummer classes (the output
`kummerNF_nfRingEquiv` of the `RecTripleIso` chain) is compatible on the constants, through its
restriction `qbarRestrict` to `\bar{ℚ}`. -/
theorem kummerConstCompat_qbarRestrict (N : NFModel (curveGaloisData k hτ))
    (H : H1Lim (curveGaloisData k hτ) →* H1Lim (curveGaloisData k hτ)) (ψ : fnf N ≃+* fnf N)
    (hψ : ∀ f : (fnf N)ˣ, kummerNF N (mem_range_of_isAlgebraic_F k hτ) (Units.map ψ.toMonoidHom f) =
      H (kummerNF N (mem_range_of_isAlgebraic_F k hτ) f)) :
    KummerConstCompat N H (qbarRestrict N N ψ) := by
  intro c u u' hu hu'
  have h : u' = Units.map ψ.toMonoidHom u := by
    apply Units.ext
    apply Subtype.ext
    have e1 : (u : fnf N) = constQ N c := Subtype.ext hu
    rw [hu', Units.coe_map]
    change _ = ((ψ (u : fnf N) : fnf N) : FFClosure X)
    rw [e1, apply_constQ, coe_constQ]
  rw [h, hψ]

set_option maxHeartbeats 1600000 in
-- the stages, their conjugations and the colimit unify slowly (as in `nfConst_galois`)
/-- **Galois equivariance on `\bar{ℚ}` from Kummer compatibility** (the proof of
`nfConst_galois` for one curve, constants in `\bar{ℚ}`): if `H` intertwines the stage conjugations
along `αX` and `σ` is compatible with `H` on the Kummer classes of the algebraic numbers, then
`σ (q · y) = αX(q) · σ y` for `q ∈ Π_U` and `y ∈ \bar{ℚ}`. A lift `a` of `q` acts on the Kummer
class of `y` at a Galois stage containing `y` by `q` (`ofG_stageConj_eq`); `H` carries this to the
action of a lift `a₂` of `αX(q)` on the class of `σ y` (`ofG_stageConj_eq` again); `kummerNF` is
injective. -/
theorem coe_galois_of_kummerConstCompat [Fact (IsTorallyKummerFaithful k)]
    (N : NFModel (curveGaloisData k hτ))
    (αX : Pi (curveGaloisData k hτ) ≃* Pi (curveGaloisData k hτ))
    (H : H1Lim (curveGaloisData k hτ) →* H1Lim (curveGaloisData k hτ))
    (hH : StageConjEquivariant hτ αX H)
    (σ : algebraicClosure ℚ (FFClosure X) ≃+* algebraicClosure ℚ (FFClosure X))
    (hσ : KummerConstCompat N H σ) (q : Pi (curveGaloisData k hτ))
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
  -- the source stage `g₁ = (fieldOf N₁, τ)`, `y ∈ fieldOf N₁`
  have hya : IsAlgebraic k (y : FFClosure X) := mem_algebraicClosure_iff.1 hy
  obtain ⟨N₁, hN₁n, hN₁o, -, hyN₁⟩ :=
    (⟨⊥, τ, hτ, self_mem_chartRing k _⟩ : GStage k hτ).exists_fieldOf _ hya
  let g₁ : GStage k hτ := (⟨⊥, τ, hτ, self_mem_chartRing k _⟩ : GStage k hτ).ofField N₁ hN₁o
  have hg₁K : ∀ x ∈ g₁.K, a x ∈ g₁.K := fun x hx =>
    mem_fieldOf_conj N₁ a (piToGk (curveGaloisData k hτ) (ã : Pi (curveGaloisData k hτ))) hag hx
  have hyne : (y : FFClosure X) ≠ 0 := fun h0 => hy0 (Subtype.ext h0)
  have hy'ne : (y' : FFClosure X) ≠ 0 := by
    rw [hy']
    intro h0
    have h1 : piToGk (curveGaloisData k hτ) (ã : Pi (curveGaloisData k hτ))
        ⟨(y : FFClosure X), hy⟩ = 0 := Subtype.ext h0
    rw [map_eq_zero_iff _ (piToGk (curveGaloisData k hτ) _).injective] at h1
    exact hyne (congrArg Subtype.val h1)
  have hσne : ∀ c : algebraicClosure ℚ (FFClosure X), (c : FFClosure X) ≠ 0 →
      ((σ c : algebraicClosure ℚ (FFClosure X)) : FFClosure X) ≠ 0 := fun c hc h0 =>
    hc (congrArg Subtype.val ((map_eq_zero_iff σ σ.injective).1 (Subtype.ext h0)))
  let c₁ : g₁.Kˣ := Units.mk0 ⟨y, hyN₁⟩ fun h0 => hyne (congrArg Subtype.val h0 :)
  let f : (fnf N)ˣ := Units.mk0 (constQ N y) fun h0 => hyne (congrArg Subtype.val h0 :)
  let f' : (fnf N)ˣ := Units.mk0 (constQ N y') fun h0 => hy'ne (congrArg Subtype.val h0 :)
  let w₁ : H1G g₁ := kummerMapZHat g₁.data (constUnit _ c₁)
  have hw₁ : ofG g₁ w₁ = kummerNF N (mem_range_of_isAlgebraic_F k hτ) f :=
    (kummerNF_eq_ofG_const N g₁ c₁ f rfl).symm
  have hsrc : ofG g₁ (g₁.conj a hfix hg₁K w₁) = kummerNF N (mem_range_of_isAlgebraic_F k hτ) f' :=
    ofG_stageConj_eq a hfix N (piToGk (curveGaloisData k hτ) (ã : Pi (curveGaloisData k hτ))) hag
      g₁ hg₁K w₁ f f' hya (by
        change (y' : FFClosure X) = a (y : FFClosure X)
        rw [hy']
        exact (hag ⟨(y : FFClosure X), hy⟩).symm) hw₁
  -- `H` carries the stage and the conjugation to a stage `g'` and a lift `a₂` of `αX(q)`
  obtain ⟨g', a₂, hfix₂, hK₂, w', hag₂, e1, e2⟩ := hH _ a hfix hag g₁ hg₁K w₁
  let fσ : (fnf N)ˣ := Units.mk0 (constQ N (σ y)) fun h0 => hσne y hyne (congrArg Subtype.val h0 :)
  let fσ' : (fnf N)ˣ := Units.mk0 (constQ N (σ y')) fun h0 =>
    hσne y' hy'ne (congrArg Subtype.val h0 :)
  have k2 : ofG g' w' = kummerNF N (mem_range_of_isAlgebraic_F k hτ) fσ := by
    rw [hσ y f fσ rfl rfl, ← hw₁, e1]
  have k1 : kummerNF N (mem_range_of_isAlgebraic_F k hτ) fσ' =
      ofG g' (g'.conj a₂ hfix₂ hK₂ w') := by
    rw [hσ y' f' fσ' rfl rfl, ← hsrc, e2]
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

/-- **The conjugation property on `\bar{ℚ}` from Kummer compatibility** (the shape of `NFConj`,
`PrimeStrip/LocalArithBridge.lean`): under the hypotheses of `coe_galois_of_kummerConstCompat`,
the automorphism `σ` of `\bar{ℚ}`, viewed inside `k̄`, satisfies `σ y = αX(q) · σ x` whenever
`y = q · x`. -/
theorem exists_qbarConj_of_kummerConstCompat [Fact (IsTorallyKummerFaithful k)]
    (N : NFModel (curveGaloisData k hτ))
    (αX : Pi (curveGaloisData k hτ) ≃* Pi (curveGaloisData k hτ))
    (H : H1Lim (curveGaloisData k hτ) →* H1Lim (curveGaloisData k hτ))
    (hH : StageConjEquivariant hτ αX H)
    (σ : algebraicClosure ℚ (FFClosure X) ≃+* algebraicClosure ℚ (FFClosure X))
    (hσ : KummerConstCompat N H σ) :
    ∃ σ' : algebraicClosure ℚ (kbar k (FFClosure X)) ≃+*
        algebraicClosure ℚ (kbar k (FFClosure X)),
      ∀ (q : Pi (curveGaloisData k hτ)) (x y : algebraicClosure ℚ (kbar k (FFClosure X))),
        (y : kbar k (FFClosure X)) = piToGk (curveGaloisData k hτ) q x →
          (σ' y : kbar k (FFClosure X)) = piToGk (curveGaloisData k hτ) (αX q) (σ' x) := by
  refine ⟨(qbarKbarEquiv k (FFClosure X)).trans (σ.trans (qbarKbarEquiv k (FFClosure X)).symm),
    fun q x y hxy => Subtype.ext ?_⟩
  have h := coe_galois_of_kummerConstCompat N αX H hH σ hσ q (qbarKbarEquiv k (FFClosure X) x)
    (qbarKbarEquiv k (FFClosure X) y) (x : kbar k (FFClosure X)).2
    (congrArg Subtype.val hxy :) (mem_kbar_of_isAlgebraic (mem_algebraicClosure_iff.1
      (σ (qbarKbarEquiv k (FFClosure X) x)).2))
  exact h

end One

end Iut.Reconstruction.Thm19
