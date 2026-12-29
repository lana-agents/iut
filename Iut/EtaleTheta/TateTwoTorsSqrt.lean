/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import EllipticCurves.FunctionField.GenericDoubling
import EllipticCurves.FunctionField.TranslationAutomorphism
import EllipticCurves.FunctionField.TranslationComposition

/-!
# The square root of `[2]^*(x − e)` for a `2`-torsion point `(e, −e/2)` (WP-YDD)

Let `W : y² + xy = x³ + a₄x + a₆` be an elliptic curve in Tate normal form (`a₁ = 1`,
`a₂ = a₃ = 0`) over a field `F` with `2 ≠ 0`, and `P = (e, −e/2)` a `2`-torsion point. In the
function field `F(W)`, with `X = genX`, `Y = genY`, `d = 3e² + e/2 + a₄ = f'(e)` (`f` the cubic of
`(Y + X/2)² = f(X)`):

* `sqrtTT e := ((X − e)² − d)/(2Y + X)`;
* **`sqrtTT_sq`** (duplication): `sqrtTT e ² = [2]^*X − e` (`[2]^* = mulByTwoEndo`): the classical
  fact that `x∘[2] − x(P)` is a square ([Silverman, AEC] proof of Prop. X.1.4; here an explicit
  polynomial identity);
* **`translateEndo_sqrtTT`** (Weil pairing `e₂(P, T) = −1`): for a second `2`-torsion point
  `T = (t, −t/2)` with `t ≠ e`, translation by `T` sends `sqrtTT e` to `− sqrtTT e`
  ([Silverman, AEC] III.8: `e₂(P, T) = g(X + T)/g(X)` for `g² = [2]^*(x − e)`; here an explicit
  identity, the definition of the Weil pairing is not used).

Both are proved by clearing denominators and `linear_combination` with the Weierstrass equation of
the generic point and of `P`, `T` (the coefficients were computed by polynomial division).
-/

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing

noncomputable section

namespace Iut.EtaleTheta.TwoTors

variable {F : Type*} [Field F] [CharZero F] {W : Affine F} [W.IsElliptic]

/-- `d = f'(e) = 3e² + e/2 + a₄`. -/
def dTT (W : Affine F) (e : F) : F := 3 * e ^ 2 + e / 2 + W.a₄

variable (W) in
/-- **The square root of `[2]^*(x − e)`**: `((X − e)² − d)/(2Y + X)` in `F(W)`. -/
def sqrtTT (e : F) : W.FunctionField :=
  ((genX W - algebraMap F W.FunctionField e) ^ 2 - algebraMap F W.FunctionField (dTT W e)) /
    (2 * genY W + genX W)

variable (h₁ : W.a₁ = 1) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)

omit [CharZero F] [W.IsElliptic] in
include h₁ h₂ h₃ in
/-- The Weierstrass equation of the generic point. -/
lemma gen_eq : genY W ^ 2 + genX W * genY W = genX W ^ 3 +
    algebraMap F W.FunctionField W.a₄ * genX W + algebraMap F W.FunctionField W.a₆ := by
  have h := equation_gen (W := W)
  rw [Affine.equation_iff] at h
  simp only [Affine.map, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, h₁, h₂, h₃,
    map_one, map_zero] at h
  linear_combination h

omit [CharZero F] [W.IsElliptic] in
include h₁ h₃ in
lemma two_genY_add_genX_ne (h2 : (2 : F) ≠ 0) : 2 * genY W + genX W ≠ 0 := by
  intro h
  apply genY_ne_negY_gen (W := W) h2
  simp only [Affine.negY, Affine.map, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₃, h₁, h₃,
    map_one, map_zero]
  linear_combination h

omit [W.IsElliptic] in
include h₁ h₂ h₃ in
lemma twoTors_eq {e : F} (hP : W.Equation e (-e / 2)) :
    e ^ 3 + e ^ 2 / 4 + W.a₄ * e + W.a₆ = 0 := by
  rw [Affine.equation_iff, h₁, h₂, h₃] at hP
  linear_combination -hP

omit [W.IsElliptic] in
include h₁ h₂ h₃ in
/-- **Duplication**: `sqrtTT e ^ 2 = [2]^*X − e` for a `2`-torsion point `(e, −e/2)`. -/
theorem sqrtTT_sq (h2 : (2 : F) ≠ 0) {e : F} (hP : W.Equation e (-e / 2)) :
    sqrtTT W e ^ 2 = mulByTwoEndo h2 (genX W) - algebraMap F W.FunctionField e := by
  haveI : CharZero W.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap F W.FunctionField).injective
  rw [← addX_gen_eq_mulByTwo h2]
  have hsq : sqrtTT W e = ((genX W - algebraMap F W.FunctionField e) ^ 2 -
      (3 * algebraMap F W.FunctionField e ^ 2 + algebraMap F W.FunctionField e / 2 +
        algebraMap F W.FunctionField W.a₄)) / (2 * genY W + genX W) := by
    simp only [sqrtTT, dTT, map_add, map_mul, map_pow, map_div₀, map_ofNat]
  rw [hsq]
  simp only [Affine.addX, Affine.map, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, h₁, h₂,
    map_one, map_zero]
  have hc := gen_eq h₁ h₂ h₃
  have hden := two_genY_add_genX_ne h₁ h₃ h2
  have hFe := congrArg (algebraMap F W.FunctionField) (twoTors_eq h₁ h₂ h₃ hP)
  simp only [map_add, map_mul, map_pow, map_div₀, map_ofNat, map_zero] at hFe
  set X := genX W
  set Y := genY W
  set ε := algebraMap F W.FunctionField e
  set a := algebraMap F W.FunctionField W.a₄
  set b := algebraMap F W.FunctionField W.a₆
  set L := (W.map (algebraMap F W.FunctionField)).toAffine.slope X X Y Y with hLdef
  have hL : L * (2 * Y + X) = 3 * X ^ 2 + a - Y := by
    rw [hLdef, slope_of_Y_ne rfl (genY_ne_negY_gen h2)]
    simp only [Affine.negY, Affine.map, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, h₁, h₂, h₃, map_one, map_zero]
    have : Y - (-Y - 1 * X - 0) = 2 * Y + X := by ring
    rw [this, div_mul_cancel₀ _ hden]
    ring
  have key : ((X - ε) ^ 2 - (3 * ε ^ 2 + ε / 2 + a)) ^ 2 = (3 * X ^ 2 + a - Y) ^ 2 +
      (3 * X ^ 2 + a - Y) * (2 * Y + X) - (2 * X + ε) * (2 * Y + X) ^ 2 := by
    linear_combination (1 + 4 * ε + 8 * X) * hc + (1 + 4 * ε + 8 * X) * hFe
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hden)]
  linear_combination key - (L * (2 * Y + X) + (3 * X ^ 2 + a - Y) + (2 * Y + X)) * hL

set_option maxRecDepth 20000 in
include h₁ h₂ h₃ in
/-- **Translation by a second `2`-torsion point changes the sign of `sqrtTT`** (`e₂(P, T) = −1`):
for `2`-torsion points `P = (e, −e/2)`, `T = (t, −t/2)` with `e ≠ t`,
`τ_T^* (sqrtTT e) = − sqrtTT e`. -/
theorem translateEndo_sqrtTT (h2 : (2 : F) ≠ 0) {e t yT : F} (hP : W.Equation e (-e / 2))
    (hT : W.Equation t yT) (hyT : yT = -t / 2) (het : e ≠ t) :
    translateEndo hT (sqrtTT W e) = - sqrtTT W e := by
  subst hyT
  haveI : CharZero W.FunctionField :=
    charZero_of_injective_algebraMap (algebraMap F W.FunctionField).injective
  have hc := gen_eq h₁ h₂ h₃
  have hden := two_genY_add_genX_ne h₁ h₃ h2
  have hden' : translateEndo hT (2 * genY W + genX W) ≠ 0 :=
    (map_ne_zero (translateEndo hT)).2 hden
  have hG0 : e ^ 2 + e * t + t ^ 2 + (e + t) / 4 + W.a₄ = 0 := by
    have hPe := twoTors_eq h₁ h₂ h₃ hP
    have hTe := twoTors_eq h₁ h₂ h₃ hT
    have : (e - t) * (e ^ 2 + e * t + t ^ 2 + (e + t) / 4 + W.a₄) = 0 := by
      linear_combination hPe - hTe
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 het)
  have hG := congrArg (algebraMap F W.FunctionField) hG0
  have hFe := congrArg (algebraMap F W.FunctionField) (twoTors_eq h₁ h₂ h₃ hP)
  simp only [map_add, map_mul, map_pow, map_div₀, map_ofNat, map_zero] at hG hFe
  have hu : genX W - algebraMap F W.FunctionField t ≠ 0 := sub_ne_zero.2 (genX_ne t)
  set X := genX W
  set Y := genY W
  set ε := algebraMap F W.FunctionField e
  set τ := algebraMap F W.FunctionField t
  set a := algebraMap F W.FunctionField W.a₄
  set b := algebraMap F W.FunctionField W.a₆
  set u := X - τ with hudef
  set lamn := Y + τ / 2 with hlamn
  set L := (W.map (algebraMap F W.FunctionField)).toAffine.slope X τ Y
    (algebraMap F W.FunctionField (-t / 2)) with hLdef
  have hL : L * u = lamn := by
    rw [hLdef, slope_of_X_ne (genX_ne t)]
    simp only [map_div₀, map_neg, map_ofNat]
    rw [div_mul_cancel₀ _ hu]
    ring
  set X' := translateEndo hT X with hX'def
  set Y' := translateEndo hT Y with hY'def
  have hX'e : X' = L ^ 2 + L - X - τ := by
    rw [hX'def, translateEndo_genX hT, ← hLdef]
    simp only [Affine.addX, Affine.map, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, h₁, h₂,
      map_one, map_zero]
    ring
  have hY'e : Y' = -(L * (X' - X) + Y) - X' := by
    rw [hY'def, translateEndo_genY hT, ← hLdef]
    simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, Affine.map,
      WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, h₁, h₂, h₃,
      map_one, map_zero]
    rw [hX'e]
    ring
  set Xp := lamn ^ 2 + lamn * u - (X + τ) * u ^ 2 with hXp
  set N := lamn * (Xp - X * u ^ 2) + Y * u ^ 3 with hN
  set S := -2 * N - Xp * u with hS
  have hXu : X' * u ^ 2 = Xp := by
    rw [hX'e]; linear_combination (L * u + lamn + u) * hL
  have hSu : (2 * Y' + X') * u ^ 3 = S := by
    rw [hY'e]
    linear_combination (-2 * (X' * u ^ 2 - X * u ^ 2)) * hL + (-2 * lamn - u) * hXu
  have key : ((Xp - ε * u ^ 2) ^ 2 - (3 * ε ^ 2 + ε / 2 + a) * u ^ 4) * (2 * Y + X) +
      ((X - ε) ^ 2 - (3 * ε ^ 2 + ε / 2 + a)) * S * u = 0 := by
    rw [hS, hN, hXp, hlamn, hudef]
    linear_combination
      ((2 : W.FunctionField) * Y * b +
      (-2 : W.FunctionField) * Y * τ * a +
      (-1 : W.FunctionField) * Y * τ^2 +
      (-4 : W.FunctionField) * Y * τ^3 +
      (-1 : W.FunctionField) * Y * ε * τ +
      (-4 : W.FunctionField) * Y * ε * τ^2 +
      (-4 : W.FunctionField) * Y * ε^2 * τ +
      (2 : W.FunctionField) * Y^3 +
      (1 : W.FunctionField) * X * b +
      (-1 : W.FunctionField) * X * τ * a +
      (-1/2 : W.FunctionField) * X * τ^2 +
      (-2 : W.FunctionField) * X * τ^3 +
      (-1/2 : W.FunctionField) * X * ε * τ +
      (-2 : W.FunctionField) * X * ε * τ^2 +
      (-2 : W.FunctionField) * X * ε^2 * τ +
      (4 : W.FunctionField) * X * Y * a +
      (2 : W.FunctionField) * X * Y * τ +
      (4 : W.FunctionField) * X * Y * τ^2 +
      (1 : W.FunctionField) * X * Y * ε +
      (4 : W.FunctionField) * X * Y * ε * τ +
      (4 : W.FunctionField) * X * Y * ε^2 +
      (3 : W.FunctionField) * X * Y^2 +
      (2 : W.FunctionField) * X^2 * a +
      (1 : W.FunctionField) * X^2 * τ +
      (2 : W.FunctionField) * X^2 * τ^2 +
      (1/2 : W.FunctionField) * X^2 * ε +
      (2 : W.FunctionField) * X^2 * ε * τ +
      (2 : W.FunctionField) * X^2 * ε^2 +
      (1 : W.FunctionField) * X^2 * Y +
      (6 : W.FunctionField) * X^2 * Y * τ +
      (3 : W.FunctionField) * X^3 * τ +
      (-4 : W.FunctionField) * X^3 * Y +
      (-2 : W.FunctionField) * X^4) * hc +
      ((-2 : W.FunctionField) * Y * τ * b +
      (1/2 : W.FunctionField) * Y * τ^3 +
      (2 : W.FunctionField) * Y * τ^4 +
      (-2 : W.FunctionField) * Y * ε * b +
      (1/2 : W.FunctionField) * Y * ε * τ^2 +
      (2 : W.FunctionField) * Y * ε * τ^3 +
      (-1 : W.FunctionField) * X * τ * b +
      (1/4 : W.FunctionField) * X * τ^3 +
      (1 : W.FunctionField) * X * τ^4 +
      (-1 : W.FunctionField) * X * ε * b +
      (1/4 : W.FunctionField) * X * ε * τ^2 +
      (1 : W.FunctionField) * X * ε * τ^3 +
      (6 : W.FunctionField) * X * Y * b +
      (-2 : W.FunctionField) * X * Y * τ * a +
      (-2 : W.FunctionField) * X * Y * τ^2 +
      (-4 : W.FunctionField) * X * Y * τ^3 +
      (-1 : W.FunctionField) * X * Y * ε * τ +
      (1/2 : W.FunctionField) * X * Y * ε^2 +
      (2 : W.FunctionField) * X * Y * ε^3 +
      (3 : W.FunctionField) * X^2 * b +
      (-1 : W.FunctionField) * X^2 * τ * a +
      (-1 : W.FunctionField) * X^2 * τ^2 +
      (-2 : W.FunctionField) * X^2 * τ^3 +
      (-1/2 : W.FunctionField) * X^2 * ε * τ +
      (1/4 : W.FunctionField) * X^2 * ε^2 +
      (1 : W.FunctionField) * X^2 * ε^3 +
      (4 : W.FunctionField) * X^2 * Y * a +
      (2 : W.FunctionField) * X^2 * Y * τ +
      (-6 : W.FunctionField) * X^2 * Y * τ^2 +
      (-6 : W.FunctionField) * X^2 * Y * ε * τ +
      (2 : W.FunctionField) * X^3 * a +
      (1 : W.FunctionField) * X^3 * τ +
      (-3 : W.FunctionField) * X^3 * τ^2 +
      (-3 : W.FunctionField) * X^3 * ε * τ +
      (14 : W.FunctionField) * X^3 * Y * τ +
      (2 : W.FunctionField) * X^3 * Y * ε +
      (7 : W.FunctionField) * X^4 * τ +
      (1 : W.FunctionField) * X^4 * ε +
      (-4 : W.FunctionField) * X^4 * Y +
      (-2 : W.FunctionField) * X^5) * hG +
      ((2 : W.FunctionField) * Y * b +
      (-1/2 : W.FunctionField) * Y * τ^2 +
      (-2 : W.FunctionField) * Y * τ^3 +
      (1 : W.FunctionField) * X * b +
      (-1/4 : W.FunctionField) * X * τ^2 +
      (-1 : W.FunctionField) * X * τ^3 +
      (1/2 : W.FunctionField) * X * Y * τ +
      (-2 : W.FunctionField) * X * Y * τ^2 +
      (-1/2 : W.FunctionField) * X * Y * ε +
      (-2 : W.FunctionField) * X * Y * ε * τ +
      (-2 : W.FunctionField) * X * Y * ε^2 +
      (1/4 : W.FunctionField) * X^2 * τ +
      (-1 : W.FunctionField) * X^2 * τ^2 +
      (-1/4 : W.FunctionField) * X^2 * ε +
      (-1 : W.FunctionField) * X^2 * ε * τ +
      (-1 : W.FunctionField) * X^2 * ε^2 +
      (6 : W.FunctionField) * X^2 * Y * τ +
      (3 : W.FunctionField) * X^3 * τ +
      (-2 : W.FunctionField) * X^3 * Y +
      (-1 : W.FunctionField) * X^4) * hFe
  have e1 : u ^ 4 * (((X' - ε) ^ 2 - (3 * ε ^ 2 + ε / 2 + a)) * (2 * Y + X) +
      ((X - ε) ^ 2 - (3 * ε ^ 2 + ε / 2 + a)) * (2 * Y' + X')) =
      ((X' * u ^ 2 - ε * u ^ 2) ^ 2 - (3 * ε ^ 2 + ε / 2 + a) * u ^ 4) * (2 * Y + X) +
      ((X - ε) ^ 2 - (3 * ε ^ 2 + ε / 2 + a)) * ((2 * Y' + X') * u ^ 3) * u := by ring
  rw [hXu, hSu, key] at e1
  have e2 := (mul_eq_zero.1 e1).resolve_left (pow_ne_zero 4 hu)
  have hden'' : 2 * Y' + X' ≠ 0 := by
    simpa only [map_add, map_mul, map_ofNat] using hden'
  have hlhs : translateEndo hT (sqrtTT W e) =
      ((X' - ε) ^ 2 - (3 * ε ^ 2 + ε / 2 + a)) / (2 * Y' + X') := by
    simp only [sqrtTT, dTT, map_div₀, map_sub, map_pow, map_add, map_mul, map_ofNat,
      translateEndo_algebraMap_base]
    rfl
  have hrhs : sqrtTT W e = ((X - ε) ^ 2 - (3 * ε ^ 2 + ε / 2 + a)) / (2 * Y + X) := by
    simp only [sqrtTT, dTT, map_div₀, map_pow, map_add, map_mul, map_ofNat]
    rfl
  rw [hlhs, hrhs, eq_neg_iff_add_eq_zero, div_add_div _ _ hden'' hden, div_eq_zero_iff]
  left
  linear_combination e2

omit [CharZero F] [W.IsElliptic] in
include h₁ h₂ h₃ in
/-- **The duplication formula pushed along an algebra map**: for `f : F(W) →ₐ[F] L`,
`f([2]^*X) = λ² + λ − 2 f(X)` with `λ = (3 f(X)² + a₄ − f(Y))/(2 f(Y) + f(X))`. -/
theorem map_mulByTwoEndo_genX (h2 : (2 : F) ≠ 0) {L : Type*} [Field L] [Algebra F L]
    (f : W.FunctionField →ₐ[F] L) :
    f (mulByTwoEndo h2 (genX W)) =
      ((3 * f (genX W) ^ 2 + algebraMap F L W.a₄ - f (genY W)) /
        (2 * f (genY W) + f (genX W))) ^ 2 +
      (3 * f (genX W) ^ 2 + algebraMap F L W.a₄ - f (genY W)) / (2 * f (genY W) + f (genX W)) -
      2 * f (genX W) := by
  have hden := two_genY_add_genX_ne h₁ h₃ h2
  have hL : (W.map (algebraMap F W.FunctionField)).toAffine.slope (genX W) (genX W) (genY W)
      (genY W) = (3 * genX W ^ 2 + algebraMap F W.FunctionField W.a₄ - genY W) /
        (2 * genY W + genX W) := by
    rw [slope_of_Y_ne rfl (genY_ne_negY_gen h2)]
    simp only [Affine.negY, Affine.map, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, h₁, h₂, h₃, map_one, map_zero]
    congr 1 <;> ring
  rw [← addX_gen_eq_mulByTwo h2, hL]
  simp only [Affine.addX, Affine.map, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, h₁, h₂,
    map_one, map_zero, map_add, map_sub, map_mul, map_pow, map_div₀, map_ofNat, AlgHom.commutes]
  ring

end Iut.EtaleTheta.TwoTors
