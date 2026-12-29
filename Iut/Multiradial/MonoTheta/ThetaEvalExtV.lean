/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.TempDenseBasePoint
import Iut.Multiradial.MonoTheta.ThetaEvalExt
import Iut.Util.SkipPremiseIndex

/-!
# The Gaussian factor from the theta class of `Π_v` without `ζ₈ ∈ K_v` (MR30 Phase I, WP-PSI5)

WP-PSI4's `thetaGaussRecovered_holds` (`ThetaEvalAdapted.lean`) takes `i ∈ K_v` (`i² = −1`) and
`u, u₀ ∈ K_v^×` with `u^{2(m+1)} = s_v^{j+1}·i`, `u₀^{2(m+1)} = i` as inputs; they exist only if
`ζ₈ ∈ K_v` (and a power condition holds), so the theorem was vacuous at the other bad places.
Here:

* **`ThetaGaussRecoveredExt`** (a definition, a statement): `ThetaGaussRecoveredExtG` at the
  data of `D` (`K_v`, `X̲_v`, its Tate structure, `s_v`, `O_v`, base point `Vv D v`,
  `P = Π^tp_Ÿ̲ = piYddTemp hv`, class `thetaClassV hv (m+1) h`), labels `j + 1` and `0`, level `m`,
  `g = (svSign^{j+1}·(q_v^{(j+1)²})^ℓ)^{−1}`. Spelled out: there are a complete finite extension
  `K'/K_v`, Tate points `u, u₀ ∈ K'^×` with `u^{2(m+1)} = s_v^{j+1}·i`, `u₀^{2(m+1)} = i`, places
  `A`, `A₀` of `Ω_v` lying over them (`LiesOverExt`) and a finite `T ⊆ k̄` such that for every
  `σ ∈ G_{K_v}` fixing `T` there are moved evaluation elements `γ, γ₀ ∈ Π^tp_Ÿ̲ ⊆ Π_v` over `A`,
  `A₀` with `augTemp γ = augTemp γ₀ = σ`, and `θ(γ) = σ(β)/β · θ(γ₀)` for every `(m+1)`-th root
  `β ∈ k̄` of `g`.
* **`thetaGaussRecoveredExt_holds`**: it holds, for every `i ∈ K_v` with `i² = −1`, from the
  `PivCountable`, `PivGalSurj`, the statement `TempDenseV` (through `pivTempDense_of_tempDenseV`;
  `PivTempDense` is a proved statement since WP-VLINE) and the `ThetaYddCompatV`,
  **with no hypothesis on roots of unity in `K_v`**: the extension `K'` and the roots are
  constructed (`exists_finiteExt_roots`).
* **`exists_thetaGaussRecoveredExt`**: for every `v ∈ V^bad`, `j`, `m` there is `i` (the image
  of `√−1 ∈ F`, IUT I Def. 3.1(a), `D.global.sqrt_neg_one`) with `ThetaGaussRecoveredExt`.

So the Kummer character of `(svSign^{j+1}·(q_v^{(j+1)²})^ℓ)^{−1}` on an open subgroup of
`G_{K_v}` is computed from the theta class of `Π_v` at every `v ∈ V^bad`. What remains of WP-PSI3's
gaps (3)–(7) is listed in the plan (§3.2 row WP-PSI5): only an open subgroup `Fix(T)` (not
explicit) and level `m`; only `(q_v^{(j+1)²})^ℓ` (`X̲_v`); the sign `svSign` undetermined; the
`ThetaYddCompatV`; the debts above.
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.CoordChange

section Genuine

open NumberField Anabelian Anabelian.Genuine Iut.Multiradial.PrimeStrip
open Iut.Multiradial.PsiLGP Iut.Multiradial.PsiLGPTheta

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}
variable (hv : v ∈ D.VBad) {i : (Kv D v)ˣ} (hi : i ^ 2 = -1)

include hi in
/-- **"At `Π_v`, the Kummer character of the Gaussian factor on an open subgroup of `G_{K_v}` is
computed from the theta class, at points over a finite extension of `K_v`"**:
`ThetaGaussRecoveredExtG`
at the data of `D` (see the module docstring). **A definition (a statement).** -/
abbrev ThetaGaussRecoveredExt (h : ThetaYddCompatV hv) (j : Fin (Iut.Wall.nC D)) (m : ℕ) : Prop :=
  ThetaGaussRecoveredExtG (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
    hgp_Xv_le (tateS hv).hC (Vv_comap D v) hi (piYddTemp hv) h ((j.1 + 1 : ℕ) : ℤ) m
    (((svSign hv ^ (j.1 + 1) * gaussUnit v j ^ D.ℓ)⁻¹ : (Kv D v)ˣ) : Kv D v)

set_option maxHeartbeats 4000000 in
-- unifying the generic statement with the data of `D` is slow
include hi in
/-- **The Gaussian factor is recovered from the theta class of `Π_v` at every `v ∈ V^bad`**
(proved from `PivCountable`, `PivGalSurj`, the statement `PivTempDense` (proved from `TempDenseV`,
see `thetaGaussRecoveredExt_holds_of_tempDenseV`) and the `ThetaYddCompatV hv`;
**no hypothesis on roots of unity in `K_v`**): `ThetaGaussRecoveredExt` holds.
`thetaGaussRecoveredExtG_holds` with
`T_E = {√(x − e)}` (`moved_mem_piYddTemp`) and `PsiLGPTheta.sv_zpow_neg_sq`. -/
theorem thetaGaussRecoveredExt_holds (hc : PivCountable D v) (hsurj : PivGalSurj D v)
    (hd : PivTempDense D v) (h : ThetaYddCompatV hv) (j : Fin (Iut.Wall.nC D)) (m : ℕ) :
    ThetaGaussRecoveredExt hv hi h j m :=
  thetaGaussRecoveredExtG_holds (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
    hgp_Xv_le (tateS hv).hC (Vv_comap D v) hi (fun V' hV' => nonempty_fibreIso_V V' hV' hc hsurj)
    hd (piYddTemp hv) {gammaV hv}
    (fun V' hV' ηF τ hτ => moved_mem_piYddTemp hv V' hV' ηF τ (hτ _ (Finset.mem_singleton_self _)))
    h ((j.1 + 1 : ℕ) : ℤ) m _ (by rw [← Units.val_zpow_eq_zpow_val, sv_zpow_neg_sq])

include hi in
/-- **`thetaGaussRecoveredExt_holds` with `TempDenseV` in place of `PivTempDense`** (proved from
`PivCountable`, `PivGalSurj`, the statement `TempDenseV` (proved from the named debt
`TempEtaleDenseV`, `tempDenseV_of_tempEtaleDenseV`) and the `ThetaYddCompatV hv`;
`pivTempDense_of_tempDenseV`). -/
theorem thetaGaussRecoveredExt_holds_of_tempDenseV (hc : PivCountable D v)
    (hsurj : PivGalSurj D v) (hd : TempDenseV D v) (h : ThetaYddCompatV hv)
    (j : Fin (Iut.Wall.nC D)) (m : ℕ) : ThetaGaussRecoveredExt hv hi h j m :=
  thetaGaussRecoveredExt_holds hv hi hc hsurj (pivTempDense_of_tempDenseV hd hc hsurj) h j m

omit hv in
/-- **`√−1 ∈ K_v`** (proved): the image of a square root of `−1` in `F` (IUT I, Def. 3.1(a),
`D.global.sqrt_neg_one`; as `ThetaLink.exists_sqrt_neg_one`). -/
theorem exists_sqrt_neg_one_Kv : ∃ i : (Kv D v)ˣ, i ^ 2 = -1 := by
  obtain ⟨r, hr⟩ := D.global.sqrt_neg_one
  set f : D.F →+* Kv D v := (algebraMap D.Kt (Kv D v)).comp (algebraMap D.F D.Kt)
  have hf : f r * f r = -1 := by rw [← map_mul, ← hr, map_neg, map_one]
  have h0 : f r ≠ 0 := by
    intro h
    rw [h, mul_zero] at hf
    exact one_ne_zero (neg_eq_zero.1 hf.symm)
  exact ⟨Units.mk0 _ h0, Units.ext (by simp [sq, hf])⟩

/-- **WP-PSI5 at every bad place** (proved from `PivCountable`, `PivGalSurj`, the statement
`PivTempDense` and the `ThetaYddCompatV`; see
`exists_thetaGaussRecoveredExt_of_tempDenseV`): for every `v ∈ V^bad`, `j` and `m` there are
`i ∈ K_v` with `i² = −1` and the data of `ThetaGaussRecoveredExt` — points over the evaluation
points in a
finite extension of `K_v`, the places over them and an open subgroup `Fix(T)` of `G_{K_v}` on
which the Kummer character of `(svSign^{j+1}·(q_v^{(j+1)²})^ℓ)^{−1}` is computed from the theta
class of `Π_v`. -/
theorem exists_thetaGaussRecoveredExt (hc : PivCountable D v) (hsurj : PivGalSurj D v)
    (hd : PivTempDense D v) (h : ThetaYddCompatV hv) (j : Fin (Iut.Wall.nC D)) (m : ℕ) :
    ∃ (i : (Kv D v)ˣ) (hi : i ^ 2 = -1), ThetaGaussRecoveredExt hv hi h j m := by
  obtain ⟨i, hi⟩ := exists_sqrt_neg_one_Kv (D := D) (v := v)
  exact ⟨i, hi, thetaGaussRecoveredExt_holds hv hi hc hsurj hd h j m⟩

/-- **`exists_thetaGaussRecoveredExt` with `TempDenseV` in place of `PivTempDense`** (proved from
`PivCountable`, `PivGalSurj`, the statement `TempDenseV` (proved from the named debt
`TempEtaleDenseV`) and the `ThetaYddCompatV`). -/
theorem exists_thetaGaussRecoveredExt_of_tempDenseV (hc : PivCountable D v)
    (hsurj : PivGalSurj D v) (hd : TempDenseV D v) (h : ThetaYddCompatV hv)
    (j : Fin (Iut.Wall.nC D)) (m : ℕ) :
    ∃ (i : (Kv D v)ˣ) (hi : i ^ 2 = -1), ThetaGaussRecoveredExt hv hi h j m :=
  exists_thetaGaussRecoveredExt hv hc hsurj (pivTempDense_of_tempDenseV hd hc hsurj) h j m

end Genuine

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes (see
-- `Iut/Util/SkipPremiseIndex.lean`)
skip_premise_index
