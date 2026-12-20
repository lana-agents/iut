/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.EllipticNF
import Iut.Reconstruction.Thm19.NFModelLine

/-!
# The NF-model `\bar{ℚ}(x, y)` of `E ∖ {O}` over any field of characteristic zero (MR9 wave 7)

[AbsTopIII] Def. 1.7 (`Topics in Absolute Anabelian Geometry III.txt` l.2040–2050): for a curve
`X` over a sub-`p`-adic field `k` which is defined over a number field, the NF-portion of the
function field is the function field of the descent `X_{\bar{ℚ}}` of `X_{k̄}` to `\bar{ℚ} = k̄_NF`.
Over a number field this is `nfModelNF` (`F_NF = F k̄`); over `k = K_v` (`\bar{ℚ} ⊊ k̄`) it has to
be produced. For the coarse line it is `nfModelLine` (`\bar{ℚ}(t)`, `NFModelLine.lean`). Here, for
an elliptic curve `E` over a field `k` of characteristic `0` whose Weierstrass coefficients are
algebraic over `ℚ` (`AlgCoeffs E`, e.g. `E = (E₀)_k` with `E₀` over a number field,
`algCoeffs_map`), and the Galois model `curveGaloisData k (transcendental_xN E)` of `E ∖ {O}`
(coordinate `x`, `Ω = k(Ē)^alg`):

* `weq_xE_yE`: the Weierstrass equation of `x, y ∈ Ω`;
* **`not_mem_adjoin_of_weq`** (generic): if `x` is transcendental over `κ` (char `0`) and
  `y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` with `aᵢ ∈ κ`, then `y ∉ κ(x)` (otherwise
  `(2y + a₁x + a₃)² = 4x³ + …` would be a square in `κ(x)`, impossible by the parity of degrees);
* `fnfE`: the field `\bar{ℚ}(x) ⊕ \bar{ℚ}(x) y = \bar{ℚ}(x, y)` (as the set of `u + v y`,
  `u, v ∈ \bar{ℚ}(x)`; closed under inverses by the norm `u² - uv(a₁x + a₃) - v²(x³ + …)`);
* **`linearDisjoint_fnfE`**: `\bar{ℚ}(x, y)` and `k̄` are linearly disjoint over `\bar{ℚ}` (from
  `linearDisjoint_adjoin_kbarNF` for `\bar{ℚ}(x)` and `y ∉ k̄(x)`);
* **`adjoin_xFk_yFk_eq_top`**: `F k̄ = k̄(x, y)` (`[F k̄ : k̄(x)] = 2`, `finrank_F_xFk`, the generic
  form of `finrank_F_xF`);
* **`nfModelE`**: the NF-model `F_NF = \bar{ℚ}(x, y)` of the Galois model of `E ∖ {O}`
  (curves-jacobian `NFModel`), with `x, y ∈ F_NF`; `nfModelEMap` for `E = (E₀)_k`.

This is the first input of the local NF-stage chain (`LocalNFStageConj`,
`PrimeStrip/LocalNFStage.lean`): the generic reconstruction `recTriple N hkF`
(`Thm19/RecFunctionField.lean`, over any torally Kummer-faithful `k`, e.g. `k/ℚ_p` finite) applies
to `N = nfModelE E hE`.
-/

open CategoryTheory AlgebraicGeometry Pi1 Pi1.Orbifold KummerTheory KummerTheory.Curve
  AffOrbicurve WeilCurves.FunctionField CurvesJacobian CurvesJacobian.Kummer CurvesJacobian.Cusp
  Module Belyi Belyi.Anabelian Polynomial
open scoped IntermediateField

universe u

noncomputable section

namespace Iut.Reconstruction.Thm19

/-! ### `y ∉ κ(x)` -/

section NotMem

variable {κ Ω : Type*} [Field κ] [Field Ω] [Algebra κ Ω] [CharZero κ]

/-- **`y ∉ κ(x)` for a Weierstrass pair**: if `x` is transcendental over `κ` (of characteristic
`0`) and `(x, y)` satisfies a Weierstrass equation over `κ`, then `y ∉ κ(x)`: otherwise
`z = 2y + a₁x + a₃ ∈ κ(x)` has `z² = g(x)` with `g` a cubic, so `r² = g s²` in `κ[X]`, and
`2 deg r = 3 + 2 deg s` is impossible. -/
theorem not_mem_adjoin_of_weq {x y : Ω} (hx : Transcendental κ x) (a₁ a₂ a₃ a₄ a₆ : κ)
    (h : y ^ 2 + algebraMap κ Ω a₁ * x * y + algebraMap κ Ω a₃ * y =
      x ^ 3 + algebraMap κ Ω a₂ * x ^ 2 + algebraMap κ Ω a₄ * x + algebraMap κ Ω a₆) :
    y ∉ κ⟮x⟯ := by
  intro hy
  set z := y + y + algebraMap κ Ω a₁ * x + algebraMap κ Ω a₃ with hz
  have hxm : x ∈ κ⟮x⟯ := IntermediateField.mem_adjoin_simple_self κ x
  have hzm : z ∈ κ⟮x⟯ :=
    add_mem (add_mem (add_mem hy hy) (mul_mem (IntermediateField.algebraMap_mem _ a₁) hxm))
      (IntermediateField.algebraMap_mem _ a₃)
  let g : κ[X] := C 4 * X ^ 3 + C (a₁ ^ 2 + 4 * a₂) * X ^ 2 + C (2 * a₁ * a₃ + 4 * a₄) * X +
    C (a₃ ^ 2 + 4 * a₆)
  have hg3 : g.natDegree = 3 := natDegree_cubic (by norm_num)
  have hg0 : g ≠ 0 := fun h0 => by
    rw [h0, natDegree_zero] at hg3
    exact absurd hg3 (by norm_num)
  have hzg : z ^ 2 = aeval x g := by
    simp only [g, hz, map_add, map_mul, map_pow, aeval_C, aeval_X, map_ofNat]
    linear_combination 4 * h
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_simple_iff κ z).1 hzm
  by_cases hs : aeval x s = 0
  · rw [hs, div_zero] at hrs
    have h0 : aeval x g = aeval x (0 : κ[X]) := by
      rw [map_zero, ← hzg, hrs]
      ring
    exact hg0 (transcendental_iff_injective.1 hx h0)
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs (map_zero _)
  have key : aeval x (r ^ 2) = aeval x (g * s ^ 2) := by
    rw [map_pow, map_mul, map_pow, ← hzg, hrs, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hs)]
  have hdeg := congrArg natDegree (transcendental_iff_injective.1 hx key)
  rw [natDegree_pow, natDegree_mul hg0 (pow_ne_zero 2 hs0), natDegree_pow, hg3] at hdeg
  omega

omit [CharZero κ] in
/-- An algebra map sends `κ(x)` into `κ(f x)`. -/
lemma mem_adjoin_of_algHom {L M : Type*} [Field L] [Field M] [Algebra κ L] [Algebra κ M]
    (f : L →ₐ[κ] M) {x y : L} (hy : y ∈ κ⟮x⟯) : f y ∈ κ⟮f x⟯ := by
  have hle : κ⟮x⟯ ≤ (κ⟮f x⟯).comap f := by
    rw [IntermediateField.adjoin_simple_le_iff]
    exact IntermediateField.mem_adjoin_simple_self κ (f x)
  exact hle hy

omit [CharZero κ] in
/-- **`L = κ(x, y)` if `[L : κ(x)] = 2` and `y ∉ κ(x)`.** -/
theorem adjoin_pair_eq_top_of_finrank {L : Type*} [Field L] [Algebra κ L] {x y : L}
    (h2 : finrank κ⟮x⟯ L = 2) (hy : y ∉ κ⟮x⟯) : κ⟮x, y⟯ = ⊤ := by
  haveI : FiniteDimensional κ⟮x⟯ L := Module.finite_of_finrank_pos (by omega)
  have hM1 : finrank κ⟮x⟯ κ⟮x⟯⟮y⟯ ≠ 1 := by
    rw [Ne, IntermediateField.finrank_eq_one_iff, IntermediateField.adjoin_simple_eq_bot_iff,
      IntermediateField.mem_bot]
    rintro ⟨c, hc⟩
    have hc' : (c : L) = y := hc
    exact hy (hc' ▸ c.2)
  haveI : Module.Free κ⟮x⟯ κ⟮x⟯⟮y⟯ := Module.Free.of_divisionRing _ _
  haveI : Module.Free κ⟮x⟯⟮y⟯ L := Module.Free.of_divisionRing _ _
  have hmul := Module.finrank_mul_finrank κ⟮x⟯ κ⟮x⟯⟮y⟯ L
  rw [h2] at hmul
  have hd : finrank κ⟮x⟯ κ⟮x⟯⟮y⟯ ∣ 2 := ⟨_, hmul.symm⟩
  have hM2 : finrank κ⟮x⟯ κ⟮x⟯⟮y⟯ = 2 := ((Nat.dvd_prime Nat.prime_two).1 hd).resolve_left hM1
  have hM : κ⟮x⟯⟮y⟯ = ⊤ := IntermediateField.eq_of_le_of_finrank_eq le_top
    (by rw [hM2, IntermediateField.finrank_top', h2])
  rw [← IntermediateField.adjoin_simple_adjoin_simple, hM, IntermediateField.restrictScalars_top]

end NotMem

/-! ### `[F k̄ : k̄(x)] = 2` over any field of characteristic zero -/

section Elliptic

variable {k : Type u} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]

/-- `k(Ē)^alg` has characteristic zero. -/
instance charZero_FFClosure_curveE_of_charZero : CharZero (FFClosure (curveE E)) :=
  charZero_of_injective_algebraMap (algebraMap k (FFClosure (curveE E))).injective

attribute [local instance] isFunctionField_F

/-- `x ∈ F k̄`. -/
abbrev xFk : F (Kummer.baseChange (curveGaloisData k (transcendental_xN E))) :=
  tF (Kummer.baseChange (curveGaloisData k (transcendental_xN E)))

/-- `y ∈ F k̄`. -/
def yFk : F (Kummer.baseChange (curveGaloisData k (transcendental_xN E))) :=
  ⟨algebraMap _ _ (yN E), algebraMap_mem_F k (transcendental_xN E) (yN E)⟩

/-- `k(Ē) → F k̄`. -/
def ffToFk :
    (curveE E).functionField →+* F (Kummer.baseChange (curveGaloisData k (transcendental_xN E))) :=
  (algebraMap (curveE E).functionField (FFClosure (curveE E))).codRestrict
    (F (Kummer.baseChange (curveGaloisData k (transcendental_xN E))))
    (algebraMap_mem_F k (transcendental_xN E))

/-- **The Weierstrass equation in `F k̄`** (generic form of `weq_F`). -/
theorem weq_Fk : WEq₂ (E.map (algebraMap k (kbar k (FFClosure (curveE E))))) (xFk E) (yFk E) := by
  have h := EllipticJ.weq_map (ffToFk E) (algebraMap k (kbar k (FFClosure (curveE E))))
    (fun c => by
      apply Subtype.ext
      change algebraMap (curveE E).functionField (FFClosure (curveE E))
        (algebraMap k (curveE E).functionField c) = algebraMap k (FFClosure (curveE E)) c
      rw [← IsScalarTower.algebraMap_apply]) (show WEq₂ E (xN E) (yN E) from wEq_curveE E)
  exact h

/-- `[F : k(x)] = 2` for the Galois model of `Ē` (generic form of `index_curveGaloisData_H`). -/
theorem index_curveGaloisData_Hk :
    (curveGaloisData k (transcendental_xN E)).H.index = 2 := by
  rw [← fixingSubgroup_F, ← IntermediateField.finrank_eq_fixingSubgroup_index]
  exact finrank_hemiCurveData_L E

/-- **`[F k̄ : k̄(x)] = 2`** (generic form of `finrank_F_xF`). -/
theorem finrank_F_xFk :
    finrank (kbar k (FFClosure (curveE E)))⟮xFk E⟯
      (F (Kummer.baseChange (curveGaloisData k (transcendental_xN E)))) = 2 := by
  have h1 := finrank_tF_le_index (Kummer.baseChange (curveGaloisData k (transcendental_xN E)))
  have h2 := index_baseChange_H_le (curveGaloisData k (transcendental_xN E))
    (by rw [index_curveGaloisData_Hk]; norm_num)
  rw [index_curveGaloisData_Hk] at h2
  have h3 : finrank (kbar k (FFClosure (curveE E)))⟮xFk E⟯
      (F (Kummer.baseChange (curveGaloisData k (transcendental_xN E)))) ≤ 2 :=
    h1.trans (by omega)
  exact EllipticJ.finrank_eq_two_of_le (weq_Fk E) (transcendental_tF _) h3

/-! ### `x`, `y` in `Ω` -/

/-- `x ∈ Ω = k(Ē)^alg`. -/
abbrev xOm : FFClosure (curveE E) := coordT (xN E)

/-- `y ∈ Ω = k(Ē)^alg`. -/
abbrev yOm : FFClosure (curveE E) := coordT (yN E)

/-- **The Weierstrass equation of `x, y` in `Ω`.** -/
theorem weq_xE_yE :
    yOm E ^ 2 + algebraMap k (FFClosure (curveE E)) E.a₁ * xOm E * yOm E +
        algebraMap k (FFClosure (curveE E)) E.a₃ * yOm E =
      xOm E ^ 3 + algebraMap k (FFClosure (curveE E)) E.a₂ * xOm E ^ 2 +
        algebraMap k (FFClosure (curveE E)) E.a₄ * xOm E +
          algebraMap k (FFClosure (curveE E)) E.a₆ := by
  have h0 : yN E ^ 2 + algebraMap k (curveE E).functionField E.a₁ * xN E * yN E +
      algebraMap k (curveE E).functionField E.a₃ * yN E =
        xN E ^ 3 + algebraMap k (curveE E).functionField E.a₂ * xN E ^ 2 +
          algebraMap k (curveE E).functionField E.a₄ * xN E +
            algebraMap k (curveE E).functionField E.a₆ := wEq_curveE E
  have h := congrArg (algebraMap (curveE E).functionField (FFClosure (curveE E))) h0
  simp only [map_add, map_mul, map_pow, ← IsScalarTower.algebraMap_apply] at h
  exact h

/-- **`y ∉ k̄(x)`** in `Ω`. -/
theorem yE_not_mem_adjoin : yOm E ∉ (kbar k (FFClosure (curveE E)))⟮xOm E⟯ := by
  haveI : CharZero (kbar k (FFClosure (curveE E))) :=
    charZero_of_injective_algebraMap (algebraMap k (kbar k (FFClosure (curveE E)))).injective
  refine not_mem_adjoin_of_weq (transcendental_kbar (curveGaloisData k (transcendental_xN E)))
    (algebraMap k (kbar k (FFClosure (curveE E))) E.a₁)
    (algebraMap k (kbar k (FFClosure (curveE E))) E.a₂)
    (algebraMap k (kbar k (FFClosure (curveE E))) E.a₃)
    (algebraMap k (kbar k (FFClosure (curveE E))) E.a₄)
    (algebraMap k (kbar k (FFClosure (curveE E))) E.a₆) ?_
  simp only [← IsScalarTower.algebraMap_apply]
  exact weq_xE_yE E

/-- **`y ∉ k̄(x)` inside `F k̄`.** -/
theorem yFk_not_mem_adjoin : yFk E ∉ (kbar k (FFClosure (curveE E)))⟮xFk E⟯ := fun hy => by
  have h := mem_adjoin_of_algHom (IsScalarTower.toAlgHom (kbar k (FFClosure (curveE E)))
    (F (Kummer.baseChange (curveGaloisData k (transcendental_xN E)))) (FFClosure (curveE E))) hy
  have e1 : IsScalarTower.toAlgHom (kbar k (FFClosure (curveE E)))
      (F (Kummer.baseChange (curveGaloisData k (transcendental_xN E)))) (FFClosure (curveE E))
        (xFk E) = xOm E := rfl
  have e2 : IsScalarTower.toAlgHom (kbar k (FFClosure (curveE E)))
      (F (Kummer.baseChange (curveGaloisData k (transcendental_xN E)))) (FFClosure (curveE E))
        (yFk E) = yOm E := rfl
  rw [e1, e2] at h
  exact yE_not_mem_adjoin E h

/-- **`F k̄ = k̄(x, y)`**: `y ∉ k̄(x)` and `[F k̄ : k̄(x)] = 2`. -/
theorem adjoin_xFk_yFk_eq_top :
    IntermediateField.adjoin (kbar k (FFClosure (curveE E))) {xFk E, yFk E} = ⊤ :=
  adjoin_pair_eq_top_of_finrank (finrank_F_xFk E) (yFk_not_mem_adjoin E)

/-! ### The NF-portion `\bar{ℚ}(x, y)` -/

/-- **The Weierstrass coefficients of `E` are algebraic over `ℚ`** (`E` is defined over a number
field, `algCoeffs_map`). -/
def AlgCoeffs : Prop :=
  IsAlgebraic ℚ E.a₁ ∧ IsAlgebraic ℚ E.a₂ ∧ IsAlgebraic ℚ E.a₃ ∧ IsAlgebraic ℚ E.a₄ ∧
    IsAlgebraic ℚ E.a₆

/-- `\bar{ℚ}(x) ⊆ Ω`. -/
abbrev qbarX :
    IntermediateField (algebraicClosure ℚ (FFClosure (curveE E))) (FFClosure (curveE E)) :=
  IntermediateField.adjoin (algebraicClosure ℚ (FFClosure (curveE E))) {xOm E}

variable {E}

lemma algebraMap_mem_qbarX {c : k} (hc : IsAlgebraic ℚ c) :
    algebraMap k (FFClosure (curveE E)) c ∈ qbarX E :=
  (qbarX E).algebraMap_mem
    (⟨algebraMap k (FFClosure (curveE E)) c,
      mem_algebraicClosure_iff.2 (hc.algHom (algebraMap k (FFClosure (curveE E))).toRatAlgHom)⟩ :
        algebraicClosure ℚ (FFClosure (curveE E)))

variable (E)

lemma xE_mem_qbarX : xOm E ∈ qbarX E := IntermediateField.mem_adjoin_simple_self _ _

/-- `\bar{ℚ}(x) ⊆ k̄(x)`. -/
lemma qbarX_le {m : FFClosure (curveE E)} (hm : m ∈ qbarX E) :
    m ∈ (kbar k (FFClosure (curveE E)))⟮xOm E⟯ := by
  have hm' : m ∈ Subfield.closure
      (Set.range (algebraMap (algebraicClosure ℚ (FFClosure (curveE E))) _) ∪ {xOm E}) := hm
  refine (Subfield.closure_le (t := ((kbar k (FFClosure (curveE E)))⟮xOm E⟯).toSubfield)).2 ?_ hm'
  rintro w (⟨z, rfl⟩ | rfl)
  · exact IntermediateField.algebraMap_mem ((kbar k (FFClosure (curveE E)))⟮xOm E⟯)
      (⟨(z : FFClosure (curveE E)), mem_kbar_of_isAlgebraic (mem_algebraicClosure_iff.1 z.2)⟩ :
        kbar k (FFClosure (curveE E)))
  · exact IntermediateField.mem_adjoin_simple_self _ _

lemma yE_not_mem_qbarX : yOm E ∉ qbarX E := fun h => yE_not_mem_adjoin E (qbarX_le E h)

variable {E}

/-- `α = a₁ x + a₃ ∈ \bar{ℚ}(x)`. -/
lemma alphaE_mem (hE : AlgCoeffs E) :
    algebraMap k (FFClosure (curveE E)) E.a₁ * xOm E + algebraMap k (FFClosure (curveE E)) E.a₃ ∈
      qbarX E :=
  add_mem (mul_mem (algebraMap_mem_qbarX hE.1) (xE_mem_qbarX E)) (algebraMap_mem_qbarX hE.2.2.1)

/-- `β = x³ + a₂ x² + a₄ x + a₆ ∈ \bar{ℚ}(x)`. -/
lemma betaE_mem (hE : AlgCoeffs E) :
    xOm E ^ 3 + algebraMap k (FFClosure (curveE E)) E.a₂ * xOm E ^ 2 +
        algebraMap k (FFClosure (curveE E)) E.a₄ * xOm E +
          algebraMap k (FFClosure (curveE E)) E.a₆ ∈ qbarX E :=
  add_mem (add_mem (add_mem (pow_mem (xE_mem_qbarX E) 3)
    (mul_mem (algebraMap_mem_qbarX hE.2.1) (pow_mem (xE_mem_qbarX E) 2)))
    (mul_mem (algebraMap_mem_qbarX hE.2.2.2.1) (xE_mem_qbarX E))) (algebraMap_mem_qbarX hE.2.2.2.2)

variable (E) in
/-- `y² = β - α y`. -/
lemma yE_sq :
    yOm E ^ 2 = (xOm E ^ 3 + algebraMap k (FFClosure (curveE E)) E.a₂ * xOm E ^ 2 +
        algebraMap k (FFClosure (curveE E)) E.a₄ * xOm E +
          algebraMap k (FFClosure (curveE E)) E.a₆) -
      (algebraMap k (FFClosure (curveE E)) E.a₁ * xOm E +
        algebraMap k (FFClosure (curveE E)) E.a₃) *
        yOm E := by
  linear_combination weq_xE_yE E

/-- **`\bar{ℚ}(x, y) = \bar{ℚ}(x) ⊕ \bar{ℚ}(x) y`** as a subfield of `Ω`. -/
def fnfE (hE : AlgCoeffs E) : Subfield (FFClosure (curveE E)) where
  carrier := {m | ∃ u ∈ qbarX E, ∃ v ∈ qbarX E, m = u + v * yOm E}
  zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by ring⟩
  one_mem' := ⟨1, one_mem _, 0, zero_mem _, by ring⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    exact ⟨u + u', add_mem hu hu', v + v', add_mem hv hv', by ring⟩
  neg_mem' := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact ⟨-u, neg_mem hu, -v, neg_mem hv, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, v, hv, rfl⟩ ⟨u', hu', v', hv', rfl⟩
    refine ⟨u * u' + v * v' * (xOm E ^ 3 + algebraMap k (FFClosure (curveE E)) E.a₂ * xOm E ^ 2 +
        algebraMap k (FFClosure (curveE E)) E.a₄ * xOm E +
          algebraMap k (FFClosure (curveE E)) E.a₆),
      add_mem (mul_mem hu hu') (mul_mem (mul_mem hv hv') (betaE_mem hE)),
      u * v' + u' * v - v * v' * (algebraMap k (FFClosure (curveE E)) E.a₁ * xOm E +
        algebraMap k (FFClosure (curveE E)) E.a₃),
      sub_mem (add_mem (mul_mem hu hv') (mul_mem hu' hv)) (mul_mem (mul_mem hv hv')
        (alphaE_mem hE)), ?_⟩
    linear_combination (v * v') * yE_sq E
  inv_mem' := by
    rintro _ ⟨u, hu, v, hv, rfl⟩
    set α := algebraMap k (FFClosure (curveE E)) E.a₁ * xOm E +
      algebraMap k (FFClosure (curveE E)) E.a₃ with hα
    set β := xOm E ^ 3 + algebraMap k (FFClosure (curveE E)) E.a₂ * xOm E ^ 2 +
      algebraMap k (FFClosure (curveE E)) E.a₄ * xOm E +
        algebraMap k (FFClosure (curveE E)) E.a₆ with hβ
    have hαm : α ∈ qbarX E := alphaE_mem hE
    have hβm : β ∈ qbarX E := betaE_mem hE
    have hy2 : yOm E ^ 2 = β - α * yOm E := yE_sq E
    by_cases hm : u + v * yOm E = 0
    · exact ⟨0, zero_mem _, 0, zero_mem _, by rw [hm, inv_zero]; ring⟩
    set N := u ^ 2 - u * v * α - v ^ 2 * β with hN
    have hNm : N ∈ qbarX E :=
      sub_mem (sub_mem (pow_mem hu 2) (mul_mem (mul_mem hu hv) hαm)) (mul_mem (pow_mem hv 2) hβm)
    have key : (u + v * yOm E) * ((u - v * α) - v * yOm E) = N := by
      rw [hN]
      linear_combination (-v ^ 2) * hy2
    have hN0 : N ≠ 0 := by
      intro h0
      rw [h0] at key
      have hW : (u - v * α) - v * yOm E = 0 := (mul_eq_zero.1 key).resolve_left hm
      by_cases hv0 : v = 0
      · apply hm
        rw [hv0] at hW ⊢
        linear_combination hW
      · apply yE_not_mem_qbarX E
        have hy : yOm E = (u - v * α) * v⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hv0]
          linear_combination -hW
        rw [hy]
        exact mul_mem (sub_mem hu (mul_mem hv hαm)) (inv_mem hv)
    have hinv : (u + v * yOm E)⁻¹ = ((u - v * α) - v * yOm E) * N⁻¹ :=
      inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, key, mul_inv_cancel₀ hN0])
    exact ⟨(u - v * α) * N⁻¹, mul_mem (sub_mem hu (mul_mem hv hαm)) (inv_mem hNm),
      -v * N⁻¹, mul_mem (neg_mem hv) (inv_mem hNm), by rw [hinv]; ring⟩

lemma xE_mem_fnfE (hE : AlgCoeffs E) : xOm E ∈ fnfE hE :=
  ⟨xOm E, xE_mem_qbarX E, 0, zero_mem _, by ring⟩

lemma yE_mem_fnfE (hE : AlgCoeffs E) : yOm E ∈ fnfE hE :=
  ⟨0, zero_mem _, 1, one_mem _, by ring⟩

lemma algebraic_mem_fnfE (hE : AlgCoeffs E) (z : FFClosure (curveE E)) (hz : IsAlgebraic ℚ z) :
    z ∈ fnfE hE :=
  ⟨z, (qbarX E).algebraMap_mem
    (⟨z, mem_algebraicClosure_iff.2 hz⟩ : algebraicClosure ℚ (FFClosure (curveE E))), 0,
    zero_mem _, by ring⟩

/-- **`\bar{ℚ}(x, y)` and `k̄` are linearly disjoint over `\bar{ℚ}`.** -/
theorem linearDisjoint_fnfE (hE : AlgCoeffs E) :
    ((fnfE hE).toIntermediateField (K := algebraicClosure ℚ (FFClosure (curveE E))) fun z =>
      algebraic_mem_fnfE hE _ (mem_algebraicClosure_iff.1 z.2)).LinearDisjoint
        (kbarNF k (FFClosure (curveE E))) := by
  classical
  let b := Module.Basis.ofVectorSpace (algebraicClosure ℚ (FFClosure (curveE E)))
    (kbarNF k (FFClosure (curveE E)))
  have hA := (linearDisjoint_adjoin_kbarNF k
    (transcendental_kbar (curveGaloisData k (transcendental_xN E)))).linearIndependent_right
      b.linearIndependent
  refine IntermediateField.LinearDisjoint.of_basis_right b ?_
  rw [linearIndependent_iff']
  intro s g hg i hi
  have hrep : ∀ j, ∃ u ∈ qbarX E, ∃ v ∈ qbarX E, (g j : FFClosure (curveE E)) = u + v * yOm E :=
    fun j => (g j).2
  choose u hu v hv hgj using hrep
  have h0 : (∑ j ∈ s, (g j : FFClosure (curveE E)) * (b j : FFClosure (curveE E))) = 0 := by
    refine Eq.trans ?_ hg
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]
    rfl
  set P := ∑ j ∈ s, u j * (b j : FFClosure (curveE E))
  set Q := ∑ j ∈ s, v j * (b j : FFClosure (curveE E))
  have hPQ : P + Q * yOm E = 0 := by
    rw [← h0, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hgj j]
    ring
  have hbK : ∀ j, (b j : FFClosure (curveE E)) ∈ (kbar k (FFClosure (curveE E)))⟮xOm E⟯ := fun j =>
    IntermediateField.algebraMap_mem ((kbar k (FFClosure (curveE E)))⟮xOm E⟯)
      (⟨(b j : FFClosure (curveE E)), (b j).2⟩ : kbar k (FFClosure (curveE E)))
  have hPm : P ∈ (kbar k (FFClosure (curveE E)))⟮xOm E⟯ :=
    sum_mem fun j _ => mul_mem (qbarX_le E (hu j)) (hbK j)
  have hQm : Q ∈ (kbar k (FFClosure (curveE E)))⟮xOm E⟯ :=
    sum_mem fun j _ => mul_mem (qbarX_le E (hv j)) (hbK j)
  have hQ : Q = 0 := by
    by_contra hQ
    apply yE_not_mem_adjoin E
    have hy : yOm E = -P * Q⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hQ]
      linear_combination hPQ
    rw [hy]
    exact mul_mem (neg_mem hPm) (inv_mem hQm)
  have hP : P = 0 := by
    rw [hQ, zero_mul, add_zero] at hPQ
    exact hPQ
  have hcoef : ∀ (w : Module.Basis.ofVectorSpaceIndex (algebraicClosure ℚ (FFClosure (curveE E)))
      (kbarNF k (FFClosure (curveE E))) → FFClosure (curveE E)) (hw : ∀ j, w j ∈ qbarX E),
      ∑ j ∈ s, w j * (b j : FFClosure (curveE E)) = 0 → w i = 0 := by
    intro w hw hsum
    have h := linearIndependent_iff'.1 hA s (fun j => ⟨w j, hw j⟩) (by
      refine Eq.trans ?_ hsum
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def]
      rfl) i hi
    exact congrArg Subtype.val h
  have hui : u i = 0 := hcoef u hu hP
  have hvi : v i = 0 := hcoef v hv hQ
  exact Subtype.ext (by
    change (g i : FFClosure (curveE E)) = 0
    rw [hgj i, hui, hvi]
    ring)

/-- `\bar{ℚ}(x, y) ⊆ F k̄`. -/
lemma mem_F_of_mem_fnfE (hE : AlgCoeffs E) {z : FFClosure (curveE E)} (hz : z ∈ fnfE hE) :
    z ∈ F (Kummer.baseChange (curveGaloisData k (transcendental_xN E))) := by
  have hA : ∀ m ∈ qbarX E, m ∈ F (Kummer.baseChange (curveGaloisData k (transcendental_xN E))) := by
    intro m hm
    have hm' : m ∈ Subfield.closure
        (Set.range (algebraMap (algebraicClosure ℚ (FFClosure (curveE E))) _) ∪ {xOm E}) := hm
    refine (Subfield.closure_le (t := (F (Kummer.baseChange
      (curveGaloisData k (transcendental_xN E)))).toSubfield)).2 ?_ hm'
    rintro w (⟨c, rfl⟩ | rfl)
    · exact kbar_le_F_baseChange (curveGaloisData k (transcendental_xN E))
        (mem_kbar_of_isAlgebraic (mem_algebraicClosure_iff.1 c.2))
    · exact t_mem_F_baseChange (curveGaloisData k (transcendental_xN E))
  obtain ⟨u, hu, v, hv, rfl⟩ := hz
  exact add_mem (hA u hu) (mul_mem (hA v hv) (algebraMap_mem_F k (transcendental_xN E) (yN E)))

/-- **`F k̄ ⊆` the field generated by `\bar{ℚ}(x, y)` and `k̄`** (`F k̄ = k̄(x, y)`). -/
lemma mem_closure_fnfE (hE : AlgCoeffs E) {z : FFClosure (curveE E)}
    (hz : z ∈ F (Kummer.baseChange (curveGaloisData k (transcendental_xN E)))) :
    z ∈ Subfield.closure (((fnfE hE : Subfield (FFClosure (curveE E))) : Set _) ∪
      (kbar k (FFClosure (curveE E)) : Set (FFClosure (curveE E)))) := by
  set S := Subfield.closure (((fnfE hE : Subfield (FFClosure (curveE E))) : Set _) ∪
      (kbar k (FFClosure (curveE E)) : Set (FFClosure (curveE E))))
  let T : IntermediateField (kbar k (FFClosure (curveE E))) (FFClosure (curveE E)) :=
    S.toIntermediateField fun c => Subfield.subset_closure (Or.inr c.2)
  let f : F (Kummer.baseChange (curveGaloisData k (transcendental_xN E))) →ₐ[kbar k
      (FFClosure (curveE E))] FFClosure (curveE E) :=
    IsScalarTower.toAlgHom _ _ _
  have hle : IntermediateField.adjoin (kbar k (FFClosure (curveE E))) {xFk E, yFk E} ≤
      T.comap f := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact Subfield.subset_closure (Or.inl (xE_mem_fnfE hE))
    · exact Subfield.subset_closure (Or.inl (yE_mem_fnfE hE))
  have hw : (⟨z, hz⟩ : F (Kummer.baseChange (curveGaloisData k (transcendental_xN E)))) ∈
      IntermediateField.adjoin (kbar k (FFClosure (curveE E))) {xFk E, yFk E} := by
    rw [adjoin_xFk_yFk_eq_top E]
    exact IntermediateField.mem_top
  exact hle hw

variable (E) in
/-- **The NF-model `F_NF = \bar{ℚ}(x, y)` of the Galois model of `E ∖ {O}`** ([AbsTopIII] Def. 1.7
(i)) over any field of characteristic `0`, for `E` with algebraic Weierstrass coefficients. -/
def nfModelE (hE : AlgCoeffs E) : NFModel (curveGaloisData k (transcendental_xN E)) where
  FNF := fnfE hE
  algebraic_mem := algebraic_mem_fnfE hE
  mem_F _ hz := mem_F_of_mem_fnfE hE hz
  isAlgebraic_of_mem_kbar z hz hzk := by
    have hinf := (linearDisjoint_fnfE hE).inf_eq_bot
    have hmem : z ∈ ((fnfE hE).toIntermediateField
        (K := algebraicClosure ℚ (FFClosure (curveE E))) fun z =>
          algebraic_mem_fnfE hE _ (mem_algebraicClosure_iff.1 z.2)) ⊓
        kbarNF k (FFClosure (curveE E)) := ⟨hz, hzk⟩
    rw [hinf, IntermediateField.mem_bot] at hmem
    obtain ⟨y, rfl⟩ := hmem
    exact mem_algebraicClosure_iff.1 y.2
  mem_closure _ hz := mem_closure_fnfE hE hz
  cusp_nf _ _ ht := ⟨xOm E, xE_mem_fnfE hE, ht⟩
  linearDisjoint := linearDisjoint_fnfE hE

lemma xE_mem_nfModelE (hE : AlgCoeffs E) : xOm E ∈ (nfModelE E hE).FNF := xE_mem_fnfE hE

lemma yE_mem_nfModelE (hE : AlgCoeffs E) : yOm E ∈ (nfModelE E hE).FNF := yE_mem_fnfE hE

end Elliptic

/-! ### Curves defined over a number field -/

section Map

variable {k : Type u} [Field k] [CharZero k] {K₀ : Type u} [Field K₀] [NumberField K₀]
  [Algebra K₀ k] (E₀ : WeierstrassCurve K₀) [E₀.IsElliptic]

omit [E₀.IsElliptic] in
/-- **`(E₀)_k` has algebraic Weierstrass coefficients** (`E₀` over a number field). -/
theorem algCoeffs_map : AlgCoeffs (E₀.map (algebraMap K₀ k)) := by
  have h : ∀ c : K₀, IsAlgebraic ℚ (algebraMap K₀ k c) := fun c =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom (algebraMap K₀ k).toRatAlgHom
  exact ⟨h E₀.a₁, h E₀.a₂, h E₀.a₃, h E₀.a₄, h E₀.a₆⟩

/-- **The NF-model `\bar{ℚ}(x, y)` of `(E₀ ∖ {O})_k`** (`k` of characteristic `0` containing the
number field `K₀`, e.g. `k = K_v`). -/
abbrev nfModelEMap : NFModel (curveGaloisData k (transcendental_xN (E₀.map (algebraMap K₀ k)))) :=
  nfModelE (E₀.map (algebraMap K₀ k)) (algCoeffs_map E₀)

end Map

end Iut.Reconstruction.Thm19
