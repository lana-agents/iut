/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.ThetaLink.Gauss
import Iut.EtaleTheta.ThetaEvalPoints
import Iut.Cor312.ThetaData.BadPlaceNorm

/-!
# The Gaussian values `q_v^{j²}` from the evaluated theta class (MR30 WP-B2a)

`ThetaLink/Gauss.lean` *defines* the Gaussian generator `gaussGen D v j = q_v^{(j+1)²}`
(`EtaleTheta.lgpValue`). IUT II, Remark 2.5.1(i) says that the theta class, evaluated at the
evaluation points labelled `j` (IUT II, Cor. 2.5(ii)), gives the `μ_{2l}`-orbit of the theta value
`q_v^{j²}`. This file connects the two at a bad place `v` of initial Θ-data `D`:

* `sqrtQ_zpow_neg_sq`: the Gaussian factor `s^{−a²}` of the evaluated class
  (`EtaleTheta.exists_thetaClassTemp_evalPoints`, `s = q_v^ℓ` the square root of the Tate
  parameter, `EtaleTheta.sqrtQ`) at the label `a = j + 1` is `(gaussGen D v j)^{−ℓ}`.
* `pow_mul_evalFactor_eq_one_iff`: hence `gaussGen D v j` is, up to `μ_ℓ`, *the* `ℓ`-th root of
  the inverse of this factor: `ξ^ℓ·s^{−a²} = 1 ⟺ ξ = ζ·gaussGen D v j` with `ζ^ℓ = 1`; and
  `isValueProfile_iff_evalFactor`: the value profiles of `Gauss.lean` are exactly the families of
  such roots.
* **`thetaClassAtEvalPoints_badPlace`** (with `evalValue_eq_gaussGen`): at `K_v`, with
  `i ∈ K_v` the image of `√−1 ∈ F` (IUT I, Def. 3.1(a), `IsInitialThetaGlobalData.sqrt_neg_one`),
  and `‖2‖ = 1` from the odd residue
  characteristic of `V^bad` (`tameResidueChar_of_isBadPlace`): for MR14's tempered theta class of
  the Tate curve `E_{q_v}` over `K_v`, the restriction to the decomposition group of a rational
  point `x` lying over a `K_v`-point `u` of the level over the evaluation point labelled `j + 1`
  (residues of `x` = values at `u`) is the Kummer class of `(gaussGen D v j)^{−ℓ}·Θ̈(i)`.

So the values `q_v^{j²}` are no longer only a definition: their `ℓ`-th powers are *derived* as the
label-dependent part of the evaluated theta class. Inputs: `D` only through the Tate parameter
`q_v` at `v`, the chosen root `q_v = D.qroot v` (`q_v^{2ℓ} = q`), `√−1 ∈ F`, and the residue
characteristic of `v`; the unit ball `O ⊆ K_v` is passed with its characterising property.

## Honest scope

* As in `EtaleTheta/ThetaEvalPoints.lean`: the class is MR14's class of the **Tate curve over
  `K_v`**, not yet the class of the genuine `Π_v` (WP-B0b, PR #55). The instantiation at `envD` /
  the genuine theta class mod `N` is a **TODO after #55/#61**. C1 (`LevelsDominated`) is the
  binder `hC1` of MR14's system, proved there (`levelsDominated_tate`).
* Only the `ℓ`-th powers `q_v^{ℓ j²}` are derived; `q_v^{j²}` itself (the `l`-th root of
  `X̿_v`, `Env/ThetaLTors.lean`) is recovered only up to `μ_ℓ` by `pow_mul_evalFactor_eq_one_iff`,
  which is elementary algebra, not an evaluation of the root class.
* Evaluation points need a `K_v`-point of the level over them; if `K_v` has none, the statement
  at that level is vacuous over `K_v` (see `ThetaEvalPoints.lean`).
* Which scalar normalises the class (`Θ̈(i)`, IUT's `Θ_v = Θ̈(i)/Θ̈`) is visible but not
  removed: the scalar is the same for every label.
-/

noncomputable section

namespace Iut

namespace ThetaLink

open NumberField TateCurvesTheta
open CategoryTheory AlgebraicGeometry Polynomial Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateParameter WeierstrassCurve.Affine
open TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

variable (D : InitialThetaData.{0})

/-- **The Gaussian factor of the evaluated class is `gaussGen^{−ℓ}`**: for `s = q_v^ℓ`,
`s^{−(j+1)²} = (q_v^{(j+1)²})^{−ℓ}`. This holds by the definitions of `sqrtQ` (`= q_v^ℓ`) and
`gaussGen` (`= q_v^{(j+1)²}`): exponent arithmetic only, no theta-function content. -/
theorem sqrtQ_zpow_neg_sq (v : FinitePlace D.Kt) (j : Fin (Wall.nC D)) :
    ((EtaleTheta.sqrtQ D v : (completionAt D.Kt v)ˣ) : completionAt D.Kt v) ^
        (-((j.1 + 1 : ℕ) : ℤ) ^ 2) = (gaussGen D v j ^ D.ℓ)⁻¹ := by
  rw [EtaleTheta.sqrtQ, Units.val_pow_eq_pow_val, Units.val_mk0, gaussGen, EtaleTheta.lgpValue,
    ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_neg]
  congr 1
  push_cast
  ring

/-- **`gaussGen` is the `ℓ`-th root of the evaluated factor, up to `μ_ℓ`**:
`ξ^ℓ·s^{−(j+1)²} = 1 ⟺ ξ = ζ·gaussGen D v j`, `ζ^ℓ = 1`. -/
theorem pow_mul_evalFactor_eq_one_iff (v : FinitePlace D.Kt) (j : Fin (Wall.nC D))
    (ξ : completionAt D.Kt v) :
    ξ ^ D.ℓ * ((EtaleTheta.sqrtQ D v : (completionAt D.Kt v)ˣ) : completionAt D.Kt v) ^
        (-((j.1 + 1 : ℕ) : ℤ) ^ 2) = 1 ↔
      ∃ ζ : completionAt D.Kt v, ζ ^ D.ℓ = 1 ∧ ξ = ζ * gaussGen D v j := by
  have h0 : gaussGen D v j ≠ 0 := pow_ne_zero _ (D.qroot_ne_zero v)
  have h0' : gaussGen D v j ^ D.ℓ ≠ 0 := pow_ne_zero _ h0
  rw [sqrtQ_zpow_neg_sq, ← div_eq_mul_inv, div_eq_one_iff_eq h0']
  constructor
  · intro hx
    refine ⟨ξ / gaussGen D v j, ?_, by field_simp⟩
    rw [div_pow, hx, div_self h0']
  · rintro ⟨ζ, hζ, rfl⟩
    rw [mul_pow, hζ, one_mul]

/-- **The value profiles of `Gauss.lean` are the families of `ℓ`-th roots of the inverse
evaluated Gaussian factors** (at the labels `j + 1`). -/
theorem isValueProfile_iff_evalFactor {v : FinitePlace D.Kt} (hv : IsBadK D v)
    (ξ : Fin (Wall.nC D) → completionAt D.Kt v) :
    IsValueProfile D hv ξ ↔ ∀ j, ξ j ^ D.ℓ *
      ((EtaleTheta.sqrtQ D v : (completionAt D.Kt v)ˣ) : completionAt D.Kt v) ^
        (-((j.1 + 1 : ℕ) : ℤ) ^ 2) = 1 := by
  rw [isValueProfile_iff]
  exact forall_congr' fun j => (pow_mul_evalFactor_eq_one_iff D v j (ξ j)).symm

/-- `‖2‖ = 1` and `12 ≠ 0` at a bad place (odd residue characteristic of `V^bad_mod`). -/
theorem tame_of_isBadK {v : FinitePlace D.Kt} (hv : IsBadK D v) :
    TameResidueChar (completionAt D.Kt v) :=
  tameResidueChar_of_isBadPlace D.E D.prime.torsionField (fun w hw h => by
    have := D.global.bad_odd w hw
    rw [h] at this
    exact (Nat.not_odd_iff_even.2 even_two) this) hv

/-- **`√−1 ∈ K_v`**: the image of a square root of `−1` in `F` (IUT I, Def. 3.1(a)). -/
theorem exists_sqrt_neg_one (v : FinitePlace D.Kt) :
    ∃ i : (completionAt D.Kt v)ˣ, i ^ 2 = -1 := by
  obtain ⟨r, hr⟩ := D.global.sqrt_neg_one
  set f : D.F →+* completionAt D.Kt v :=
    (algebraMap D.Kt (completionAt D.Kt v)).comp (algebraMap D.F D.Kt)
  have hf : f r * f r = -1 := by rw [← map_mul, ← hr, map_neg, map_one]
  have h0 : f r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hf
    exact one_ne_zero (neg_eq_zero.1 hf.symm)
  exact ⟨Units.mk0 _ h0, Units.ext (by simp [sq, hf])⟩

/-- **The Gaussian values at a bad place, from the evaluated theta class** (IUT II, Cor. 2.5(ii),
Remark 2.5.1(i), for MR14's class of the Tate curve `E_{q_v}` over `K_v`): the statement
`EtaleTheta.ThetaClassAtEvalPoints` at `K = K_v`, `q = q_v^{2ℓ}` (`D.tate.S v hv`), `s = q_v^ℓ`
(`EtaleTheta.sqrtQ`), `i ∈ K_v` with `i² = −1` (e.g. from `exists_sqrt_neg_one`), and `O` the
unit ball of `K_v` (passed with its characterising property). It says that for every `K_v`-point
`u` of the level over the evaluation point labelled `a`, MR14's rational point `x` lies over `u`
(residues = values at `u`) and the class restricted to its decomposition group is the Kummer
class of `s^{−a²}·Θ̈(i)`; at the label `a = j + 1` this factor is `(gaussGen D v j)^{−ℓ}·Θ̈(i)`
(`sqrtQ_zpow_neg_sq`). C1 is the binder `hC1`, proved for MR14's system. A direct instance of
`EtaleTheta.exists_thetaClassTemp_evalPoints` (no new content beyond the generic theorem). -/
theorem thetaClassAtEvalPoints_badPlace {v : FinitePlace D.Kt} (hv : IsBadK D v)
    (O : ValuationSubring (completionAt D.Kt v))
    (hO : ∀ x : completionAt D.Kt v, x ∈ O ↔ ‖x‖ ≤ 1)
    {i : (completionAt D.Kt v)ˣ} (hi : i ^ 2 = -1) :
    haveI : (D.tate.S v hv).t.tateCurve.IsElliptic :=
      (D.tate.S v hv).t.tateCurve_isElliptic (tame_of_isBadK D hv).2
    EtaleTheta.ThetaClassAtEvalPoints (tame_of_isBadK D hv).1 (tame_of_isBadK D hv).2
      (EtaleTheta.sqrtQ_sq D hv) O hO hi :=
  haveI : (D.tate.S v hv).t.tateCurve.IsElliptic :=
    (D.tate.S v hv).t.tateCurve_isElliptic (tame_of_isBadK D hv).2
  EtaleTheta.exists_thetaClassTemp_evalPoints (tame_of_isBadK D hv).1 _ _ O hO hi

/-- **The evaluated value at the label `j + 1` is `(gaussGen D v j)^{−ℓ}·Θ̈(i)`**: the value in
`thetaClassAtEvalPoints_badPlace` at the evaluation point labelled `j + 1`, rewritten with
`sqrtQ_zpow_neg_sq`. -/
theorem evalValue_eq_gaussGen {v : FinitePlace D.Kt} (hv : IsBadK D v)
    (i : (completionAt D.Kt v)ˣ) (j : Fin (Wall.nC D)) :
    ((EtaleTheta.sqrtQ D v : (completionAt D.Kt v)ˣ) : completionAt D.Kt v) ^
        (-((j.1 + 1 : ℕ) : ℤ) ^ 2) * EtaleTheta.etaleTheta (D.tate.S v hv).t i =
      (gaussGen D v j ^ D.ℓ)⁻¹ * EtaleTheta.etaleTheta (D.tate.S v hv).t i := by
  rw [sqrtQ_zpow_neg_sq]

end ThetaLink

end Iut
