/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.KappaCoric
import Iut.Reconstruction.Thm19.EllipticNF
import Iut.Concrete.LocalConstruct.LocalField

/-!
# `C_v` over `(F_mod)_v`: its Galois model, NF-model and κ-coric sets (R8b steps 1–2)

IUT I, Remark 3.1.7 (i) (`Inter-universal Teichmuller Theory I.txt` l.4320–4345): `C_v` is the base
change of `C_{F_mod}` to `(F_mod)_v`, and `|C_L|` is the affine line over `L` (the `x`-line of
`E_L`, `C = (E ∖ {O}) / ±1`), so the rational functions on `C_v` are those of `(F_mod)_v(x)`.
Here, for an elliptic curve `E₀` over a number field `k₀` (`E_mod` over `F_mod`) and any field `Kv`
of characteristic `0` with `k₀ → Kv` (`(F_mod)_v`):

* `ev E₀ Kv = E₀ ×_{k₀} Kv`, `Ω = Kv(Ē_v)^alg`, `x ∈ Ω`;
* **`cvData E₀ Kv`**: the Galois model of `|C_v|` (`lineData` with `t = x`; its function field is
  `Kv(x)`, `mem_F_cvData_iff`), and `Kv` is algebraically closed in it (`hkF_cvData`);
* **`nfModelCv E₀ Kv`**: its NF-model `ℚ̄(x)` (`nfModelLine`);
* `twoTorsionNF E₀ Kv`: the 2-torsion polynomial of `E₀` (Mathlib `twoTorsionPolynomial`, whose
  roots are the `x`-coordinates of the non-zero 2-torsion points) with coefficients in `ℚ̄ ⊆ Ω`;
* **`mKappaV`, `mInfKappaV`, `mInfKappaTimesV`, `mKappaRatV`**: the κ-, ∞κ-, ∞κ×-coric and the
  `Kv`-rational κ-coric subsets of the reconstructed `recFunctionField` of `C_v` (IUT I, Def. 5.2
  (v): `M^κ_v, M^{∞κ}_v, M^{∞κ×}_v`), for `Kv` torally Kummer-faithful (e.g. a finite extension of
  `ℚ_p`);
* **`mKappaAt`, `mInfKappaAt`, `mInfKappaTimesAt`, `mKappaRatAt`**: the same sets for the genuine
  `(F_mod)_v = completionAt k₀ w` at a finite place `w` of `k₀`, where torally Kummer-faithfulness is
  inferred (`isTorallyKummerFaithful_completionAt`: `K_w` is a non-archimedean local field,
  `instIsNonarchimedeanLocalFieldCompletionAt`, hence `fact_isTorallyKummerFaithful_localField`).
-/

open CategoryTheory AlgebraicGeometry KummerTheory Curve AffOrbicurve WeilCurves.FunctionField
  CurvesJacobian.Kummer Polynomial CurvesJacobian CurvesJacobian.Cusp Belyi Belyi.Anabelian

universe u

noncomputable section

namespace Iut.Reconstruction.Thm19

namespace Cv

set_option linter.unusedSectionVars false

variable {k₀ : Type u} [Field k₀] [NumberField k₀] (E₀ : WeierstrassCurve k₀) [E₀.IsElliptic]
  (Kv : Type u) [Field Kv] [CharZero Kv] [Algebra k₀ Kv]

/-- `E_v = E₀ ×_{k₀} Kv`. -/
abbrev ev : WeierstrassCurve Kv := E₀.baseChange Kv

/-- `Ω = Kv(Ē_v)^alg`. -/
abbrev OmegaV : Type u := FFClosure (curveE (ev E₀ Kv))

instance charZero_omegaV : CharZero (OmegaV E₀ Kv) :=
  charZero_of_injective_algebraMap (algebraMap Kv (OmegaV E₀ Kv)).injective

/-- The coordinate `x` of `|C_v|` in `Ω`. -/
abbrev xV : OmegaV E₀ Kv := coordT (xN (ev E₀ Kv))

lemma transcendental_xV : Transcendental Kv (xV E₀ Kv) :=
  transcendental_image (transcendental_xN (ev E₀ Kv))

/-- **The Galois model of `|C_v|`** (the `x`-line over `Kv`). -/
abbrev cvData : Pi1.Orbifold.GaloisData Kv (xV E₀ Kv) := lineData Kv (transcendental_xV E₀ Kv)

/-- The function field of `cvData` is `Kv(x)`. -/
lemma mem_F_cvData_iff {y : OmegaV E₀ Kv} : y ∈ F (cvData E₀ Kv) ↔ y ∈ K₀ Kv (xV E₀ Kv) :=
  mem_F_lineData_iff _

/-- **`Kv` is algebraically closed in `Kv(x)`** (from `Kv(x) ⊆ Kv(E_v)`). -/
theorem hkF_cvData (y : F (cvData E₀ Kv)) (hy : IsAlgebraic Kv y) :
    y ∈ Set.range (algebraMap Kv (F (cvData E₀ Kv))) :=
  mem_range_of_isAlgebraic_F_lineData _ (hemiCurveData (ev E₀ Kv))
    (mem_range_of_isAlgebraic_F Kv (transcendental_xN (ev E₀ Kv))) y hy

/-- **The NF-model `ℚ̄(x)` of `|C_v|`.** -/
abbrev nfModelCv : NFModel (cvData E₀ Kv) := nfModelLine (transcendental_xV E₀ Kv)

lemma xV_mem_nfModelCv : xV E₀ Kv ∈ (nfModelCv E₀ Kv).FNF := t_mem_nfModelOfHTop _ rfl

/-- `k₀ → Kv → Ω` lands in `ℚ̄ ⊆ Ω` (`k₀` is a number field). -/
def constQbar : k₀ →+* algebraicClosure ℚ (OmegaV E₀ Kv) :=
  ((algebraMap Kv (OmegaV E₀ Kv)).comp (algebraMap k₀ Kv)).codRestrict _ fun c =>
    mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algHom
      ((algebraMap Kv (OmegaV E₀ Kv)).comp (algebraMap k₀ Kv)).toRatAlgHom)

/-- **The 2-torsion polynomial of `E₀`** over `ℚ̄ ⊆ Ω`: its zeroes at `x` are the strictly critical
points of `|C_v|^cpt`. -/
def twoTorsionNF : (algebraicClosure ℚ (OmegaV E₀ Kv))[X] :=
  E₀.twoTorsionPolynomial.toPoly.map (constQbar E₀ Kv)

section Kummer

variable [Fact (IsTorallyKummerFaithful Kv)]

/-- **`M^κ_v`**: the κ-coric classes of `|C_v|` in the reconstructed `recFunctionField`
(IUT I, Def. 5.2 (v); Rem. 3.1.7 (i)). -/
abbrev mKappaV := mKappa (nfModelCv E₀ Kv) (hkF_cvData E₀ Kv) (xV_mem_nfModelCv E₀ Kv)
  (twoTorsionNF E₀ Kv)

/-- **`M^{∞κ}_v`** (IUT I, Def. 5.2 (v); Rem. 3.1.7 (ii)). -/
abbrev mInfKappaV := mInfKappa (nfModelCv E₀ Kv) (hkF_cvData E₀ Kv) (xV_mem_nfModelCv E₀ Kv)
  (twoTorsionNF E₀ Kv)

/-- **`M^{∞κ×}_v`** (IUT I, Def. 5.2 (v); Rem. 3.1.7 (ii)), for `U_L ∩ ℚ̄(x)^×` given as `UL`. -/
abbrev mInfKappaTimesV (UL : Subgroup (fnf (nfModelCv E₀ Kv))ˣ) :=
  mInfKappaTimes (nfModelCv E₀ Kv) (hkF_cvData E₀ Kv) (xV_mem_nfModelCv E₀ Kv)
    (twoTorsionNF E₀ Kv) UL

/-- The `Kv`-rational κ-coric classes (the κ-coric functions on `C_v` itself). -/
abbrev mKappaRatV := mKappaRat (nfModelCv E₀ Kv) (hkF_cvData E₀ Kv) (xV_mem_nfModelCv E₀ Kv)
  (twoTorsionNF E₀ Kv)

end Kummer

/-! ### `C_v` over the genuine completion `(F_mod)_v = K_w` -/

section CompletionAt

variable (w : NumberField.FinitePlace k₀)

/-- **`(F_mod)_v` is torally Kummer-faithful**: the completion of the number field `k₀` at a finite
place is a non-archimedean local field of characteristic `0` (no hypothesis on `w`). -/
theorem isTorallyKummerFaithful_completionAt : IsTorallyKummerFaithful (completionAt k₀ w) :=
  Fact.out

/-- **`M^κ_v`** of `C_v` over `(F_mod)_v = K_w` (IUT I, Def. 5.2 (v); Rem. 3.1.7 (i)). -/
abbrev mKappaAt := mKappaV E₀ (completionAt k₀ w)

/-- **`M^{∞κ}_v`** of `C_v` over `(F_mod)_v = K_w` (IUT I, Def. 5.2 (v); Rem. 3.1.7 (ii)). -/
abbrev mInfKappaAt := mInfKappaV E₀ (completionAt k₀ w)

/-- **`M^{∞κ×}_v`** of `C_v` over `(F_mod)_v = K_w`, for `U_L ∩ ℚ̄(x)^×` given as `UL`. -/
abbrev mInfKappaTimesAt (UL : Subgroup (fnf (nfModelCv E₀ (completionAt k₀ w)))ˣ) :=
  mInfKappaTimesV E₀ (completionAt k₀ w) UL

/-- The `K_w`-rational κ-coric classes of `C_v` over `(F_mod)_v = K_w`. -/
abbrev mKappaRatAt := mKappaRatV E₀ (completionAt k₀ w)

end CompletionAt

end Cv

end Iut.Reconstruction.Thm19
