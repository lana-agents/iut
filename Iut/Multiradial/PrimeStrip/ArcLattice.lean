/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import Iut.Cor312.ThetaData.Basic

/-!
# The period lattice of `E_v`, `v ∈ V^arc` (MR30 WP-ARC, caveat H5)

IUT I, Example 3.2 / 3.4 (i): at `v ∈ V^arc`, `D_v` is the Aut-holomorphic orbispace of
`X_v = X_K ×_K K_v`, `K_v ≅ ℂ`. Before this file the archimedean model of iut was the
once-punctured torus `E_{Λ₀}` of the fixed lattice `Λ₀ = ℤ + ℤi` at every `v` (caveat H5 of
`Plans/MR30Phase1.md`). This file attaches to every `w ∈ V_mod^arc` a lattice `lamV D w` computed
from `D`, which is the period lattice of `E_v` *under the classical uniformization theorem*.

* `sigmaArc D w : F →+* ℂ`: the complex embedding of `F` through the place `v = sectInf w ∈ V`
  over `w` (the embedding `K → ℂ` of the infinite place `v` of `K`, restricted to `F`).
* `EvC D w = E_F ⊗_{σ_v} ℂ` (a Weierstrass curve over `ℂ`); `g2V = c₄/12`, `g3V = c₆/216`, the
  invariants `g₂, g₃` of the model `y² = 4x³ - g₂x - g₃` of `EvC D w`; `g2V_cube_sub` :
  `g₂³ - 27 g₃² = σ_v(Δ) ≠ 0` (proved).
* **`LatticeUniformization`** (named classical hypothesis, debt line in `scripts/debts.txt`):
  every `(a, b) ∈ ℂ²` with `a³ - 27b² ≠ 0` is `(g₂(Λ), g₃(Λ))` of a lattice `Λ` (Mathlib's
  `PeriodPair.g₂ = 60 G₄`, `g₃ = 140 G₆`). Source: J. H. Silverman, *The Arithmetic of Elliptic
  Curves*, 2nd ed., GTM 106, Ch. VI, Theorem 5.1 (Uniformization Theorem); published, pre-IUT.
* **`lamV D w`**: a lattice with `(g₂, g₃) = (g2V D w, g3V D w)` if one exists (`Classical.choose`),
  otherwise the default `ℤ + ℤi`. **The default is junk and is never used under the hypothesis:**
  `lamV_g₂`, `lamV_g₃` (under `LatticeUniformization`) say that `lamV D w` has the invariants
  of `E_v`. Without the hypothesis nothing is claimed about `lamV`.
* **`uniformization_equation`** (proved, no hypothesis besides `g₂ = c₄/12`, `g₃ = c₆/216`):
  for `z ∉ Λ`, `(℘(z) - b₂/12, (℘'(z) - a₁ x - a₃)/2)` is a point of the Weierstrass curve `W` (the
  analytic map `ℂ/Λ ∖ {0} → E(ℂ)` of Silverman VI Prop 3.6, in the coordinates of `W`). Hence
  `lamV_equation`: under `LatticeUniformization`, `℘` of `lamV D w` parametrises points of
  `E_v = EvC D w`. That this map is bijective (Silverman VI Prop 3.6 (b)) is **not** formalised.

What `lamV` depends on: `D` only through `E_F`, the section `V` (the place `v` over `w`) and the
embedding of the infinite place `v` of `K` (Mathlib's `InfinitePlace.embedding`, a choice between
an embedding and its complex conjugate). Conjugating the embedding conjugates the lattice; the
once-punctured tori are then isomorphic as Aut-holomorphic spaces (by an antiholomorphic map),
so the Aut-holomorphic `D_v` does not depend on that choice (not formalised here).
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open NumberField PeriodPair

/-! ### Lattices with prescribed invariants -/

/-- **The uniformization theorem for lattices** (J. H. Silverman, *The Arithmetic of Elliptic
Curves*, 2nd ed., Ch. VI, Theorem 5.1): for `a, b ∈ ℂ` with `a³ - 27 b² ≠ 0` there is a lattice
`Λ` with `g₂(Λ) = a` and `g₃(Λ) = b`. **Named classical hypothesis** (published, pre-IUT; debt
line `LatticeUniformization` in `scripts/debts.txt`); not proved in iut. -/
def LatticeUniformization : Prop :=
  ∀ a b : ℂ, a ^ 3 - 27 * b ^ 2 ≠ 0 → ∃ L : PeriodPair, L.g₂ = a ∧ L.g₃ = b

/-- The default lattice `ℤ + ℤi` (used by `latticeOf` only when no lattice has the prescribed
invariants; never under `LatticeUniformization`). -/
def lamDefault : PeriodPair where
  ω₁ := 1
  ω₂ := Complex.I
  indep := by rw [← Complex.coe_basisOneI]; exact Complex.basisOneI.linearIndependent

open Classical in
/-- **A lattice with invariants `(a, b)`** if one exists (`Classical.choose`), otherwise the
junk default `lamDefault`. -/
def latticeOf (a b : ℂ) : PeriodPair :=
  if h : ∃ L : PeriodPair, L.g₂ = a ∧ L.g₃ = b then h.choose else lamDefault

theorem latticeOf_spec {a b : ℂ} (h : ∃ L : PeriodPair, L.g₂ = a ∧ L.g₃ = b) :
    (latticeOf a b).g₂ = a ∧ (latticeOf a b).g₃ = b := by
  rw [latticeOf, dif_pos h]
  exact h.choose_spec

/-! ### The uniformization map in the coordinates of a Weierstrass curve -/

/-- **The point `(℘(z), ℘'(z))` in the coordinates of `W`** (proved): if `g₂(Λ) = c₄(W)/12` and
`g₃(Λ) = c₆(W)/216`, then for `z ∉ Λ` the pair `x = ℘(z) - b₂/12`, `y = (℘'(z) - a₁x - a₃)/2`
satisfies the Weierstrass equation of `W` (Silverman VI Prop 3.6 (a), after the coordinate change
of Silverman III §1). -/
theorem uniformization_equation (W : WeierstrassCurve ℂ) (L : PeriodPair)
    (h₂ : L.g₂ = W.c₄ / 12) (h₃ : L.g₃ = W.c₆ / 216) {z : ℂ} (hz : z ∉ L.lattice) :
    W.toAffine.Equation (℘[L] z - W.b₂ / 12)
      ((℘'[L] z - W.a₁ * (℘[L] z - W.b₂ / 12) - W.a₃) / 2) := by
  have hsq := L.derivWeierstrassP_sq z hz
  rw [h₂, h₃] at hsq
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.c₆, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hsq ⊢
  linear_combination (1 / 4 : ℂ) * hsq

/-! ### The archimedean curves `E_v` of the Θ-data -/

variable (D : InitialThetaData.{0})

/-- **The complex embedding `σ_v : F → ℂ`** at `v = sectInf w ∈ V`, `w ∈ V_mod^arc`: the
embedding of the infinite place `v` of `K` (`InfinitePlace.embedding`), restricted to `F`. -/
def sigmaArc (w : InfinitePlace ↥(fieldOfModuli D.F D.E)) : D.F →+* ℂ :=
  (D.V.sectInf w).embedding.comp (algebraMap D.F D.Kt)

/-- **`E_v = E_F ⊗_{σ_v} ℂ`**, the Weierstrass curve of `X_v` over `K_v ≅ ℂ`. -/
def EvC (w : InfinitePlace ↥(fieldOfModuli D.F D.E)) : WeierstrassCurve ℂ := D.E.map (sigmaArc D w)

/-- `g₂(E_v) = c₄(E_v)/12`. -/
def g2V (w : InfinitePlace ↥(fieldOfModuli D.F D.E)) : ℂ := (EvC D w).c₄ / 12

/-- `g₃(E_v) = c₆(E_v)/216`. -/
def g3V (w : InfinitePlace ↥(fieldOfModuli D.F D.E)) : ℂ := (EvC D w).c₆ / 216

/-- `g₂³ - 27 g₃² = Δ(E_v)` (proved). -/
theorem g2V_cube_sub (w : InfinitePlace ↥(fieldOfModuli D.F D.E)) :
    g2V D w ^ 3 - 27 * g3V D w ^ 2 = (EvC D w).Δ := by
  have h := (EvC D w).c_relation
  simp only [g2V, g3V]
  linear_combination (-1 / 1728 : ℂ) * h

/-- `Δ(E_v) ≠ 0`, since `E_F` is elliptic (proved). -/
theorem EvC_Δ_ne_zero (w : InfinitePlace ↥(fieldOfModuli D.F D.E)) : (EvC D w).Δ ≠ 0 := by
  rw [EvC, WeierstrassCurve.map_Δ]
  exact (map_ne_zero _).mpr D.E.isUnit_Δ.ne_zero

/-- `g₂³ - 27 g₃² ≠ 0` for `E_v` (proved). -/
theorem g2V_cube_sub_ne_zero (w : InfinitePlace ↥(fieldOfModuli D.F D.E)) :
    g2V D w ^ 3 - 27 * g3V D w ^ 2 ≠ 0 := by
  rw [g2V_cube_sub]; exact EvC_Δ_ne_zero D w

/-- **The period lattice `Λ_v` of `E_v`**, `v ∈ V^arc` (caveat H5 resolved at the level of the
model): a lattice with `(g₂, g₃) = (c₄(E_v)/12, c₆(E_v)/216)`, chosen by `Classical.choose` if
one exists. Its properties hold under `LatticeUniformization` (`lamV_g₂`, `lamV_g₃`); without
that hypothesis it may be the junk default `ℤ + ℤi`. Depends on `D` only through `E_F`, the
section `V` and the embedding of the infinite place `sectInf w` of `K`. -/
def lamV (w : InfinitePlace ↥(fieldOfModuli D.F D.E)) : PeriodPair := latticeOf (g2V D w) (g3V D w)

variable {D}

/-- `g₂(Λ_v) = c₄(E_v)/12`, under `LatticeUniformization` (proved from it). -/
theorem lamV_g₂ (hU : LatticeUniformization) (w : InfinitePlace ↥(fieldOfModuli D.F D.E)) :
    (lamV D w).g₂ = g2V D w :=
  (latticeOf_spec (hU _ _ (g2V_cube_sub_ne_zero D w))).1

/-- `g₃(Λ_v) = c₆(E_v)/216`, under `LatticeUniformization` (proved from it). -/
theorem lamV_g₃ (hU : LatticeUniformization) (w : InfinitePlace ↥(fieldOfModuli D.F D.E)) :
    (lamV D w).g₃ = g3V D w :=
  (latticeOf_spec (hU _ _ (g2V_cube_sub_ne_zero D w))).2

/-- **`℘` of `Λ_v` parametrises points of `E_v`** (under `LatticeUniformization`; proved from
it and `uniformization_equation`). -/
theorem lamV_equation (hU : LatticeUniformization) (w : InfinitePlace ↥(fieldOfModuli D.F D.E))
    {z : ℂ}
    (hz : z ∉ (lamV D w).lattice) :
    (EvC D w).toAffine.Equation (℘[lamV D w] z - (EvC D w).b₂ / 12)
      ((℘'[lamV D w] z - (EvC D w).a₁ * (℘[lamV D w] z - (EvC D w).b₂ / 12) -
        (EvC D w).a₃) / 2) :=
  uniformization_equation _ _ (lamV_g₂ hU w) (lamV_g₃ hU w) hz

end PrimeStrip

end Multiradial

end Iut
