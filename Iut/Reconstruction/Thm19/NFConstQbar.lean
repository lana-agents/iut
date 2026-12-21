/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.NFConstEquiv

/-!
# Ring isomorphisms of NF-portions restrict to `\bar{ℚ}` over any base field (MR9 wave 8)

`Thm19/NFConstEquiv.lean` restricts a ring isomorphism `e : F_NF ≃+* F'_NF` of NF-portions to the
algebraic closures `k̄ ≃+* k̄'` of the base fields (`kbarRestrict`); this needs `k̄ = \bar{ℚ}`,
i.e. number fields `k`, `k'`. Over a field `k` that is not a number field (`k = K_v`) the
constants of the NF-portion are the algebraic numbers `\bar{ℚ} ⊆ k̄` ([AbsTopIII] Def 1.7:
`k_NF = \bar{ℚ} ∩ k̄`), and the reconstructed automorphism of [AbsTopIII] Thm 1.9 is one of
`\bar{ℚ}` (the statement `NFConj` of `PrimeStrip/LocalArithBridge.lean`). Here, for NF-models
`M`, `M'` of Galois models over arbitrary base fields:

* `constQ M`: an algebraic number as an NF-rational function (`NFModel.algebraic_mem`);
* **`qbarRestrict M M' e`**: `e` restricted to `\bar{ℚ} ≃+* \bar{ℚ}'`, with `apply_constQ`
  (`e (constQ M y) = constQ M' (qbarRestrict M M' e y)`) and `qbarRestrict_symm`.

This is the local replacement of `kbarRestrict` (class C of the wave 8 survey,
`Plans/MR9Plan.md`, "Wave 8").
-/

open CategoryTheory AlgebraicGeometry Pi1 Pi1.Orbifold KummerTheory KummerTheory.Curve
  AffOrbicurve WeilCurves.FunctionField CurvesJacobian CurvesJacobian.Kummer CurvesJacobian.Cusp
  CurvesJacobian.LocAn Belyi Belyi.Anabelian

universe u

noncomputable section

namespace Iut.Reconstruction.Thm19

section Qbar

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  {D : Pi1.Orbifold.GaloisData k t} [IsGalois (K₀ k t) Ω] [CharZero k] [CharZero Ω]
  {k' Ω' : Type u} [Field k'] [Field Ω'] [Algebra k' Ω'] {t' : Ω'}
  {D' : Pi1.Orbifold.GaloisData k' t'} [IsGalois (K₀ k' t') Ω'] [CharZero k'] [CharZero Ω']
  (M : NFModel D) (M' : NFModel D')

/-- **An algebraic number as an NF-rational function** (`\bar{ℚ} ⊆ F_NF`, any base field). -/
def constQ (y : algebraicClosure ℚ Ω) : fnf M :=
  ⟨y, M.algebraic_mem _ (mem_algebraicClosure_iff.1 y.2)⟩

@[simp] lemma coe_constQ (y : algebraicClosure ℚ Ω) : ((constQ M y : fnf M) : Ω) = y := rfl

lemma constQ_mul (y z : algebraicClosure ℚ Ω) : constQ M (y * z) = constQ M y * constQ M z := rfl

lemma constQ_add (y z : algebraicClosure ℚ Ω) : constQ M (y + z) = constQ M y + constQ M z := rfl

/-- A ring isomorphism of NF-portions maps algebraic numbers to algebraic numbers. -/
lemma mem_qbar_map_constQ (e : fnf M ≃+* fnf M') (y : algebraicClosure ℚ Ω) :
    ((e (constQ M y) : fnf M') : Ω') ∈ algebraicClosure ℚ Ω' :=
  mem_algebraicClosure_iff.2 (isAlgebraic_rat_map (algebraMap (fnf M') Ω')
    (isAlgebraic_rat_map e.toRingHom ((isAlgebraic_algHom_iff ((fnf M).val.restrictScalars ℚ)
      (fnf M).val.injective).1 (mem_algebraicClosure_iff.1 y.2))))

/-- **A ring isomorphism of NF-portions restricts to the algebraic numbers**,
`\bar{ℚ} ≃+* \bar{ℚ}'` (over any base fields; the analogue of `kbarRestrict`). -/
def qbarRestrict (e : fnf M ≃+* fnf M') : algebraicClosure ℚ Ω ≃+* algebraicClosure ℚ Ω' where
  toFun y := ⟨(e (constQ M y) : Ω'), mem_qbar_map_constQ M M' e y⟩
  invFun y := ⟨(e.symm (constQ M' y) : Ω), mem_qbar_map_constQ M' M e.symm y⟩
  left_inv y := Subtype.ext (by
    change ((e.symm (constQ M' ⟨(e (constQ M y) : Ω'), _⟩) : fnf M) : Ω) = y
    rw [show constQ M' ⟨(e (constQ M y) : Ω'), mem_qbar_map_constQ M M' e y⟩ =
      e (constQ M y) from rfl, RingEquiv.symm_apply_apply]
    rfl)
  right_inv y := Subtype.ext (by
    change ((e (constQ M ⟨(e.symm (constQ M' y) : Ω), _⟩) : fnf M') : Ω') = y
    rw [show constQ M ⟨(e.symm (constQ M' y) : Ω), mem_qbar_map_constQ M' M e.symm y⟩ =
      e.symm (constQ M' y) from rfl, RingEquiv.apply_symm_apply]
    rfl)
  map_mul' y z := Subtype.ext (by
    change ((e (constQ M (y * z)) : fnf M') : Ω') =
      ((e (constQ M y) : fnf M') : Ω') * ((e (constQ M z) : fnf M') : Ω')
    rw [constQ_mul, map_mul]
    rfl)
  map_add' y z := Subtype.ext (by
    change ((e (constQ M (y + z)) : fnf M') : Ω') =
      ((e (constQ M y) : fnf M') : Ω') + ((e (constQ M z) : fnf M') : Ω')
    rw [constQ_add, map_add]
    rfl)

lemma coe_qbarRestrict (e : fnf M ≃+* fnf M') (y : algebraicClosure ℚ Ω) :
    ((qbarRestrict M M' e y : algebraicClosure ℚ Ω') : Ω') = ((e (constQ M y) : fnf M') : Ω') :=
  rfl

/-- `e` on an algebraic number is its restriction. -/
lemma apply_constQ (e : fnf M ≃+* fnf M') (y : algebraicClosure ℚ Ω) :
    e (constQ M y) = constQ M' (qbarRestrict M M' e y) := rfl

/-- The restriction of `e⁻¹` is the inverse of the restriction of `e`. -/
lemma qbarRestrict_symm (e : fnf M ≃+* fnf M') :
    qbarRestrict M' M e.symm = (qbarRestrict M M' e).symm :=
  RingEquiv.ext fun _ => rfl

end Qbar

end Iut.Reconstruction.Thm19
