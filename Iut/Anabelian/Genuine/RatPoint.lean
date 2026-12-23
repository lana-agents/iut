/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Anabelian.Genuine.Orbifold
import CurvesJacobian.Kummer.JacobianPi1
import CurvesJacobian.LocAn.SectionBridgePlace
import EllipticCurves.FunctionField.MulByNPullback
import EllipticCurves.FunctionField.PlaceAtInfinity
import EllipticCurves.FunctionField.ValuationAtInfinity
import TemperedFundamentalGroups.Tempered.GaloisSurjective

/-!
# A rational point of the model curve `(E, ℓ, M, ±)` (MR20, `PivRatPoint`)

Let `E / k` be an elliptic curve over a field of characteristic `0` and `X = (E, ℓ, M, ±)` a
model orbicurve, with Galois data `galoisData E ℓ M pm` (`Genuine/Orbifold.lean`): `Ω` an
algebraic closure of `k(E)`, `F_X = Ω^H`, `H = Aut(Ω / F_X)` the automorphisms with
`σ(Q_ℓ) = ±Q_ℓ + T`, `T ∈ M ∩ E(k)[ℓ]`, where `Q_ℓ` is the chosen `ℓ`-division point of the
generic point `G = (x, y)` (`Qpt`).

This file proves (no hypotheses beyond `CharZero k` and `E.IsElliptic`):

* **`nonempty_ratPoint`**: `Nonempty (RatPoint (galoisData E ℓ M pm))`, i.e. there is a place `A`
  of `Ω` containing `k` whose residues on `F_X` lie in `k` (and `κ(A)` is algebraic over `k`).

The place is a place of `Ω` **over the origin of the curve with generic point `Q_ℓ`**:

* `exists_some_eq_Qpt`, `xG_mem_adjoin`: `Q_ℓ = (x_Q, y_Q)` is affine and `x ∈ k(x_Q, y_Q)`
  (`n • Q_ℓ = G` is computed in `E(k(x_Q, y_Q))`; Mathlib's `Point.map` is additive);
* `mem_adjoin_of_mem_F`: `F_X ⊆ k(x_Q, y_Q)` (the automorphisms fixing `x_Q, y_Q` lie in `H`,
  `QField_fixing_le`; infinite Galois theory for `Ω / k(x)`, `InfiniteGalois.fixedField_fixingSubgroup`);
* `ptHom`: the embedding `k(E) → Ω` sending the generic point to `Q_ℓ` (injective on the
  coordinate ring by Zariski's lemma, as `x` is transcendental over `k`; cf. `elliptic-curves`'
  `pointCoordHom_injective`), with image containing `k(x_Q, y_Q)`;
* `ratPointQ`: a Chevalley extension `A` to `Ω` of the place at infinity of `k(E)` along `ptHom`
  (tfg `ValuationSubring.exists_comap_eq`); a function regular at infinity is a constant plus a
  function vanishing there (`elliptic-curves`' `exists_const_ordInfty_sub_pos`), so the residues
  of `F_X ∩ A ⊆ k(x_Q, y_Q) ∩ A` are in `k` (the argument of `Env/CuspBasePoint.lean`'s
  `hrat_cusp`), and `κ(A)` is algebraic over `k` (`isIntegral_residueField_of_rational`).

This is elementary (no IUT input, no published theorem beyond what is formalised in Mathlib and the
dependencies cited above); the statement is the paper's "`X̲_v` has a `K_v`-rational point"
only in the form of tfg's `RatPoint` of the Galois model.
-/

namespace Iut.Anabelian.Genuine

universe u

open WeierstrassCurve Polynomial AffOrbicurve Pi1.Orbifold IsLocalRing CurvesJacobian.Kummer
  KummerTheory.Curve WeierstrassCurve.Affine CurvesJacobian.LocAn.SectionBridge

noncomputable section

attribute [local instance low] Classical.propDecidable

variable {k : Type u} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]

/-! ### The division point `Q_ℓ` -/

lemma effLevel_nsmul_Qpt (ℓ : ℕ) : effLevel ℓ • Qpt E ℓ = genericPoint E := by
  have hc := compatible_divSys_of_charZero E
  have h := hc.2 (effLevel ℓ) 1 (effLevel_pos ℓ) one_pos
  rw [mul_one] at h
  rw [Qpt, h, hc.1]

/-- `Q_ℓ` is an affine point `(x_Q, y_Q)`. -/
lemma exists_some_eq_Qpt (ℓ : ℕ) :
    ∃ (x y : Ω E) (h : (E⁄(Ω E)).toAffine.Nonsingular x y), Qpt E ℓ = .some x y h := by
  have hG := effLevel_nsmul_Qpt E ℓ
  rcases hQ : Qpt E ℓ with _ | ⟨x, y, h⟩
  · rw [hQ] at hG
    have h0 : genericPoint E = 0 := hG.symm.trans (by exact nsmul_zero _)
    rw [genericPoint] at h0
    cases h0
  · exact ⟨x, y, h, rfl⟩

omit [CharZero k] in
/-- **The generic `x` lies in `k(x_Q, y_Q)`** for any `n`-division point `(x_Q, y_Q)` of the generic
point: `n • Q = G` is computed in `E(k(x_Q, y_Q))`. -/
lemma xG_mem_adjoin {n : ℕ} {x y : Ω E} (h : (E⁄(Ω E)).toAffine.Nonsingular x y)
    (hn : n • (Affine.Point.some x y h : Pt E) = genericPoint E) :
    xG E ∈ IntermediateField.adjoin k ({x, y} : Set (Ω E)) := by
  set L := IntermediateField.adjoin k ({x, y} : Set (Ω E))
  have hx : x ∈ L := IntermediateField.subset_adjoin k _ (by simp)
  have hy : y ∈ L := IntermediateField.subset_adjoin k _ (by simp)
  have hinj : Function.Injective (L.val) := L.val.injective
  have h' : (E⁄L).toAffine.Nonsingular (⟨x, hx⟩ : L) ⟨y, hy⟩ :=
    (Affine.baseChange_nonsingular (W := E) (f := L.val) hinj ⟨x, hx⟩ ⟨y, hy⟩).mp h
  have hmap : Affine.Point.map (W' := E) L.val (n • Affine.Point.some _ _ h') = genericPoint E := by
    rw [map_nsmul, ← hn]
    rfl
  rcases hQ' : n • Affine.Point.some _ _ h' with _ | ⟨x', y', h''⟩
  · rw [hQ'] at hmap
    change (0 : Pt E) = _ at hmap
    rw [genericPoint] at hmap
    cases hmap
  · rw [hQ', Affine.Point.map_some] at hmap
    simp only [genericPoint, Affine.Point.some.injEq] at hmap
    change xG E ∈ L
    rw [← hmap.1]
    exact x'.2

/-! ### `F_X ⊆ k(x_Q, y_Q)` -/

/-- **`F_X ⊆ k(Q_ℓ)`**: every element of `F_X = Ω^H` lies in `k(x_Q, y_Q)`. -/
lemma mem_adjoin_of_mem_F (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point) (pm : Bool) {x y : Ω E}
    (h : (E⁄(Ω E)).toAffine.Nonsingular x y) (hQ : Qpt E ℓ = .some x y h)
    (a : F (galoisData E ℓ M pm)) :
    (a : Ω E) ∈ IntermediateField.adjoin k ({x, y} : Set (Ω E)) := by
  set L := IntermediateField.adjoin k ({x, y} : Set (Ω E))
  have hxG : xG E ∈ L := xG_mem_adjoin E h (hQ ▸ effLevel_nsmul_Qpt E ℓ)
  have hPL : baseField E ≤ L := by
    rw [hbase E]
    exact IntermediateField.adjoin_le_iff.mpr (by simpa using hxG)
  have hQF : (a : Ω E) ∈ QField E ℓ := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (QField E ℓ)]
    intro σ
    have hσ : galEquiv E σ ∈ (galoisData E ℓ M pm).H :=
      (mem_galoisData_H E (σ : Gal E)).mpr (QField_fixing_le E ℓ M pm σ.2)
    have := a.2 ⟨galEquiv E σ, hσ⟩
    change (galEquiv E σ) (a : Ω E) = a at this
    change (σ : Gal E) (a : Ω E) = a
    rwa [galEquiv_apply] at this
  have hle : QField E ℓ ≤ IntermediateField.extendScalars hPL := by
    refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro z (rfl | rfl)
    · rw [hQ]
      exact IntermediateField.subset_adjoin k _ (by simp [ptX])
    · rw [hQ]
      exact IntermediateField.subset_adjoin k _ (by simp [ptY])
  exact hle hQF

/-! ### The embedding `k(E) → Ω` at `Q_ℓ` -/

section PtHom

variable {E} {x y : Ω E} (h : (E⁄(Ω E)).toAffine.Nonsingular x y)

omit [CharZero k] [E.IsElliptic] in
include h in
lemma ptEq : (E.toAffine.polynomial).eval₂ (eval₂RingHom (algebraMap k (Ω E)) x) y = 0 := by
  rw [eval₂_eval₂RingHom_apply, ← map_polynomial]
  exact h.1

/-- The ring homomorphism `k[E] → Ω` sending the generic point to `(x, y)`. -/
def ptRingHom : E.toAffine.CoordinateRing →+* Ω E :=
  AdjoinRoot.lift (eval₂RingHom (algebraMap k (Ω E)) x) y (ptEq h)

/-- The coordinate ring `k[E] → Ω` sending the generic point to `(x, y)`. -/
def ptCoordHom : E.toAffine.CoordinateRing →ₐ[k] Ω E :=
  { ptRingHom h with
    commutes' := fun c => by
      have h1 : (algebraMap k E.toAffine.CoordinateRing c) =
          AdjoinRoot.of E.toAffine.polynomial (C c) := by
        rw [IsScalarTower.algebraMap_apply k k[X] E.toAffine.CoordinateRing,
          AdjoinRoot.algebraMap_eq, ← Polynomial.C_eq_algebraMap]
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, h1, ptRingHom, AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_C] }

omit [CharZero k] [E.IsElliptic] in
lemma ptCoordHom_X : ptCoordHom h (AdjoinRoot.of E.toAffine.polynomial Polynomial.X) = x := by
  change ptRingHom h _ = _
  rw [ptRingHom, AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_X]

omit [CharZero k] [E.IsElliptic] in
lemma ptCoordHom_root : ptCoordHom h (AdjoinRoot.root E.toAffine.polynomial) = y := by
  change ptRingHom h _ = _
  rw [ptRingHom, AdjoinRoot.lift_root]

/-- **Dominance**: `k[E] → Ω` at `(x, y)` is injective if `x ∈ k(x_Q, y_Q)` forces nothing
algebraic, i.e. as soon as the generic `x` lies in `k(x, y)`: otherwise its kernel is maximal
(`k[E]` has dimension `1`), so `x, y` are algebraic over `k` (Zariski, `isAlgebraic_of_ker_maximal`),
hence so is `k(x, y) ∋ xG`, contradicting `transcendental_xG`. -/
lemma ptCoordHom_injective (hG : xG E ∈ IntermediateField.adjoin k ({x, y} : Set (Ω E))) :
    Function.Injective (ptCoordHom h) := by
  by_contra hni
  have hne : RingHom.ker (ptCoordHom h) ≠ ⊥ := fun hk =>
    hni ((RingHom.injective_iff_ker_eq_bot _).mpr hk)
  haveI hprime : (RingHom.ker (ptCoordHom h)).IsPrime := RingHom.ker_isPrime _
  have hmax : (RingHom.ker (ptCoordHom h)).IsMaximal := hprime.isMaximal hne
  have hxa : IsAlgebraic k x := by
    simpa [ptCoordHom_X] using
      isAlgebraic_of_ker_maximal (ptCoordHom h) hmax (AdjoinRoot.of _ Polynomial.X)
  have hya : IsAlgebraic k y := by
    simpa [ptCoordHom_root] using
      isAlgebraic_of_ker_maximal (ptCoordHom h) hmax (AdjoinRoot.root _)
  haveI : Algebra.IsAlgebraic k (IntermediateField.adjoin k ({x, y} : Set (Ω E))) :=
    IntermediateField.isAlgebraic_adjoin (by
      rintro z (rfl | rfl)
      · exact hxa.isIntegral
      · exact hya.isIntegral)
  have := (Algebra.IsAlgebraic.isAlgebraic (R := k)
    (⟨xG E, hG⟩ : IntermediateField.adjoin k ({x, y} : Set (Ω E))))
  exact transcendental_xG E ((isAlgebraic_algHom_iff
    (IntermediateField.adjoin k ({x, y} : Set (Ω E))).val
    (IntermediateField.adjoin k ({x, y} : Set (Ω E))).val.injective).mpr this)

variable (hG : xG E ∈ IntermediateField.adjoin k ({x, y} : Set (Ω E)))

/-- **The embedding `k(E) → Ω` sending the generic point to `(x, y)`**. -/
def ptHom : E.toAffine.FunctionField →ₐ[k] Ω E :=
  { IsFractionRing.lift (ptCoordHom_injective h hG) with
    commutes' := fun c => by
      change IsFractionRing.lift _ (algebraMap k E.toAffine.FunctionField c) = _
      rw [IsScalarTower.algebraMap_apply k E.toAffine.CoordinateRing E.toAffine.FunctionField,
        IsFractionRing.lift_algebraMap]
      exact (ptCoordHom h).commutes c }

lemma ptHom_algebraMap (a : E.toAffine.CoordinateRing) :
    ptHom h hG (algebraMap _ E.toAffine.FunctionField a) = ptCoordHom h a :=
  IsFractionRing.lift_algebraMap (ptCoordHom_injective h hG) a

/-- `k(x, y)` lies in the image of `ptHom`. -/
lemma adjoin_le_fieldRange :
    IntermediateField.adjoin k ({x, y} : Set (Ω E)) ≤ (ptHom h hG).fieldRange := by
  refine IntermediateField.adjoin_le_iff.mpr ?_
  rintro z (rfl | rfl)
  · exact ⟨_, (ptHom_algebraMap h hG _).trans (ptCoordHom_X h)⟩
  · exact ⟨_, (ptHom_algebraMap h hG _).trans (ptCoordHom_root h)⟩

end PtHom

/-! ### The rational point -/

omit [CharZero k] [E.IsElliptic] in
lemma valuation_lt_one_iff_inv_notMem' (W : ValuationSubring (Ω E)) {z : Ω E} (hz : z ≠ 0) :
    W.valuation z < 1 ↔ z⁻¹ ∉ W := by
  rw [← ValuationSubring.valuation_le_one_iff, map_inv₀,
    inv_le_one₀ ((Valuation.pos_iff _).mpr hz), not_le]

section Place

variable {E} {x y : Ω E} (h : (E⁄(Ω E)).toAffine.Nonsingular x y)
  (hG : xG E ∈ IntermediateField.adjoin k ({x, y} : Set (Ω E)))

/-- **Places over the origin at `(x, y)` exist**: a Chevalley extension to `Ω` of the place at
infinity of `k(E)` along `ptHom`. -/
lemma exists_place_ptHom : ∃ W : ValuationSubring (Ω E),
    W.comap (ptHom h hG : E.toAffine.FunctionField →+* Ω E) =
      ordInftyValuationSubring E.toAffine := by
  letI : Algebra E.toAffine.FunctionField (Ω E) :=
    (ptHom h hG : E.toAffine.FunctionField →+* Ω E).toAlgebra
  exact ValuationSubring.exists_comap_eq (ordInftyValuationSubring E.toAffine) (L := Ω E)

variable {W : ValuationSubring (Ω E)}
  (hA : W.comap (ptHom h hG : E.toAffine.FunctionField →+* Ω E) =
    ordInftyValuationSubring E.toAffine)

include hA in
lemma hk_place (c : k) : algebraMap k (Ω E) c ∈ W := by
  have h1 : algebraMap k E.toAffine.FunctionField c ∈
      W.comap (ptHom h hG : E.toAffine.FunctionField →+* Ω E) :=
    hA ▸ algebraMap_mem_ordInftyValuationSubring c
  rw [ValuationSubring.mem_comap] at h1
  simpa using h1

/-- **Residues at a place over the origin are rational** on the image of `ptHom`. -/
lemma hrat_place (b : Ω E) (hb : b ∈ (ptHom h hG).fieldRange) (ha : b ∈ W) :
    letI := resAlg W (hk_place h hG hA)
    ∃ c : k, residue W ⟨b, ha⟩ = algebraMap k (ResidueField W) c := by
  letI := resAlg W (hk_place h hG hA)
  obtain ⟨g, hg⟩ := hb
  replace hg : ptHom h hG g = b := hg
  have hgO : g ∈ ordInftyValuationSubring E.toAffine := by
    rw [← hA, ValuationSubring.mem_comap]
    change ptHom h hG g ∈ W
    rw [hg]
    exact ha
  obtain ⟨c, hc⟩ := exists_const_ordInfty_sub_pos (mem_ordInftyValuationSubring.1 hgO)
  refine ⟨c, ?_⟩
  change residue W ⟨b, ha⟩ = residue W ⟨algebraMap k (Ω E) c, hk_place h hG hA c⟩
  rcases hc with hc | hc
  · congr 1
    apply Subtype.ext
    change b = algebraMap k (Ω E) c
    rw [← hg, hc, AlgHom.commutes]
  · rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    set d := g - algebraMap k E.toAffine.FunctionField c with hd
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, ordInfty_zero] at hc
      exact lt_irrefl 0 hc
    have hdinv : d⁻¹ ∉ ordInftyValuationSubring E.toAffine := by
      rw [mem_ordInftyValuationSubring, ordInfty_inv]
      omega
    have himg : ptHom h hG d = b - algebraMap k (Ω E) c := by
      rw [hd, map_sub, hg, AlgHom.commutes]
    have hne : ptHom h hG d ≠ 0 :=
      (map_ne_zero_iff _ (ptHom h hG).toRingHom.injective).2 hd0
    have hnot : (ptHom h hG d)⁻¹ ∉ W := by
      rw [← map_inv₀]
      intro h'
      apply hdinv
      rw [← hA]
      exact h'
    change W.valuation (b - algebraMap k (Ω E) c) < 1
    rw [← himg]
    exact (valuation_lt_one_iff_inv_notMem' E W hne).2 hnot

end Place

/-- **The rational point over the origin of the curve with generic point `Q_ℓ`**: a place of `Ω`
over the place at infinity of `k(E)` along `ptHom` at `Q_ℓ`, as a `RatPoint` of the Galois data of
`(E, ℓ, M, ±)`. -/
def ratPointQ (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point) (pm : Bool) {x y : Ω E}
    (h : (E⁄(Ω E)).toAffine.Nonsingular x y) (hQ : Qpt E ℓ = .some x y h)
    {W : ValuationSubring (Ω E)}
    (hA : W.comap (ptHom h (xG_mem_adjoin E h (hQ ▸ effLevel_nsmul_Qpt E ℓ)) :
      E.toAffine.FunctionField →+* Ω E) = ordInftyValuationSubring E.toAffine) :
    RatPoint (galoisData E ℓ M pm) :=
  have hG := xG_mem_adjoin E h (hQ ▸ effLevel_nsmul_Qpt E ℓ)
  have hrat : letI := resAlg W (hk_place h hG hA)
      ∀ (a : F (galoisData E ℓ M pm)) (ha : (a : Ω E) ∈ W),
        ∃ c : k, residue W ⟨_, ha⟩ = algebraMap k (ResidueField W) c := fun a ha =>
    hrat_place h hG hA _ (adjoin_le_fieldRange h hG (mem_adjoin_of_mem_F E ℓ M pm h hQ a)) ha
  { A := W
    hk := hk_place h hG hA
    isIntegral := by
      letI := resAlg W (hk_place h hG hA)
      haveI : Algebra.IsAlgebraic (F (galoisData E ℓ M pm)) (Ω E) :=
        Algebra.IsAlgebraic.tower_top (K := K₀ k (xG E)) _
      exact isIntegral_residueField_of_rational (E := F (galoisData E ℓ M pm)) W hrat
    hrat := hrat }

/-- **The model curve `(E, ℓ, M, ±)` has a rational point** (in the sense of tfg's `RatPoint` of
its Galois data). Proved, no hypotheses beyond `CharZero k` and `E.IsElliptic`. -/
theorem nonempty_ratPoint (ℓ : ℕ) (M : AddSubgroup E.toAffine.Point) (pm : Bool) :
    Nonempty (RatPoint (galoisData E ℓ M pm)) := by
  obtain ⟨x, y, h, hQ⟩ := exists_some_eq_Qpt E ℓ
  obtain ⟨W, hA⟩ := exists_place_ptHom h (xG_mem_adjoin E h (hQ ▸ effLevel_nsmul_Qpt E ℓ))
  exact ⟨ratPointQ E ℓ M pm h hQ hA⟩

end

end Iut.Anabelian.Genuine
