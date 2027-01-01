/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.GaussPointDecomp
import Iut.Anabelian.Genuine.Orbifold

/-!
# The decomposition group of the Gauss point acts on `Q_n` through `μ_n` (WP-DOV)

Setting of `GaussPointDecomp.lean`. For `N > 0` let `h_N` be the automorphism of `Ω` with
`ι ∘ h_N = σ̄_N ∘ ι`. This file **proves** (no named hypothesis), for every level `n > 0`:

* `iotaP_divCoc`: `ι_*(h_N(Q_n) − Q_n)` is the point of `E(C̄)` of the Tate point of
  `χ_N(1/n) ∈ μ_n(K̄)`: writing `ι_*(Q_n) = R + T` with `R` the Tate point of `w^{1/n}` and `T`
  `n`-torsion (`n R = ι_* G` by the group law of the Tate parametrisation), `σ̄_N` fixes `T`
  (its coordinates are algebraic over `k`, hence in `K̄`) and moves `R` by the Tate point of
  `χ_N(1/n)` (`σ_N(w^{1/n}) = χ_N(1/n) w^{1/n}`);
* `addOrderOf_divCoc`: `h_N(Q_N) − Q_N` has additive order exactly `N` (`χ_N(1/N)` is a primitive
  `N`-th root of unity, and the Tate point of a primitive `N`-th root of unity has order `N`).
-/

open WeierstrassCurve TateCurvesTheta Iut.Anabelian Polynomial

noncomputable section

set_option linter.unusedSectionVars false

attribute [local instance low] Classical.propDecidable

namespace Iut.EtaleTheta.GaussPoint

open Iut.GaussAlg Iut.EtaleTheta.GaussTate Iut.SpectralClosure

variable {k : Type*} [NontriviallyNormedField k] [CompleteSpace k] [IsUltrametricDist k]
  [CharZero k] (h2 : ‖(2 : k)‖ = 1) (t : TateParameter k) {E : WeierstrassCurve k}
  {Cv : VariableChange k} (hC : Cv • E = t.tateCurve) [E.IsElliptic]

local notation "Cb" => AlgebraicClosure (GC k)
local notation "FF" => E.toAffine.FunctionField

variable {N : ℕ} (hN : 0 < N)

/-! ### The action of `h_N` on points -/

/-- `C → C̄` as a `k`-algebra map. -/
abbrev algC : GC k →ₐ[k] Cb := IsScalarTower.toAlgHom k (GC k) Cb

/-- `ι_* : E(Ω) → E(C̄)`. -/
abbrev iotaP : (E⁄(Genuine.Ω E)).toAffine.Point →+ (E⁄Cb).toAffine.Point :=
  Affine.Point.map (W' := E) (iotaK h2 t hC)

lemma iotaP_injective : Function.Injective (iotaP h2 t hC) :=
  Affine.Point.map_injective (f := iotaK h2 t hC)

lemma iotaP_generic : iotaP h2 t hC (Genuine.genericPoint E) =
    Affine.Point.map (W' := E) (algC (k := k)) (P0 h2 t hC) := by
  obtain ⟨h, hP⟩ := P0_spec h2 t hC
  rw [hP]
  refine eq_of_ptXY' ?_ ?_ ?_
  · rw [map_eq_zero_iff', map_eq_zero_iff']
    exact ⟨fun h' => absurd h' (Affine.Point.some_ne_zero _),
      fun h' => absurd h' (Affine.Point.some_ne_zero _)⟩
  · rw [ptX_map', ptX_map']
    change iota h2 t hC (Genuine.xG E) = algebraMap (GC k) Cb (x0 h2 t hC)
    rw [Genuine.xG, iota_algebraMap, iota0_xF]
  · rw [ptY_map', ptY_map']
    change iota h2 t hC (Genuine.yG E) = algebraMap (GC k) Cb (y0 h2 t hC)
    rw [Genuine.yG, iota_algebraMap, iota0_yF]

/-- `h_N` as an automorphism of `Ω` over `k(x)`. -/
def hK : Genuine.Ω E ≃ₐ[AffOrbicurve.K₀ k (Genuine.xG E)] Genuine.Ω E :=
  AlgEquiv.ofRingEquiv (f := (hAut h2 t hC hN).toRingEquiv) fun a => by
    have hle : AffOrbicurve.K₀ k (Genuine.xG E) ≤ (Genuine.ιF E).fieldRange := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact ⟨Genuine.xF E, rfl⟩
    obtain ⟨f, hf⟩ := hle a.2
    change hAut h2 t hC hN (a : Genuine.Ω E) = a
    rw [← hf]
    exact (hAut h2 t hC hN).commutes f

lemma hK_apply (z : Genuine.Ω E) : hK h2 t hC hN z = hAut h2 t hC hN z := rfl

lemma iotaP_act (P : (E⁄(Genuine.Ω E)).toAffine.Point) :
    iotaP h2 t hC (Genuine.act E (Genuine.galHom E (hK h2 t hC hN)) P) =
      Affine.Point.map (W' := E) (tauK hN).toAlgHom (iotaP h2 t hC P) := by
  have hcomp : (iotaK h2 t hC).comp (Genuine.σk E (Genuine.galHom E (hK h2 t hC hN))) =
      (tauK hN).toAlgHom.comp (iotaK h2 t hC) := by
    refine AlgHom.ext fun z => ?_
    change iota h2 t hC (Genuine.galHom E (hK h2 t hC hN) z) = tauN hN (iota h2 t hC z)
    rw [← iota_hN, ← hK_apply]
    exact congrArg (iota h2 t hC) (Genuine.galEquiv_symm_apply E _ z)
  rw [Genuine.act, iotaP, Affine.Point.map_map, Affine.Point.map_map, hcomp]

/-! ### The Tate points `R`, `D` -/

/-! ### The Tate points `R_n`, `D_n` -/

lemma wpow_nsmul (n : ℕ) (r : ℚ) : (wpow (n • r) : GC k) = wpow r ^ n := by
  induction n with
  | zero => rw [zero_smul, wpow_zero, pow_zero]
  | succ n ih => rw [succ_nsmul, wpow_add, ih, pow_succ]

variable (k) in
/-- `w^{1/n}` as a unit. -/
def wRoot (n : ℕ) : (GC k)ˣ :=
  Units.mk0 (wpow (1 / n : ℚ)) (by rw [← norm_ne_zero_iff, norm_wpow]; exact one_ne_zero)

lemma wRoot_pow {n : ℕ} (hn : 0 < n) : wRoot k n ^ n = wU k := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change (wpow (1 / n : ℚ) : GC k) ^ n = wpow 1
  rw [← wpow_nsmul, nsmul_eq_mul]
  congr 1
  field_simp

/-- The image in `C` of `χ_N(1/n)`. -/
def zeta (n : ℕ) : (GC k)ˣ :=
  Units.map (algebraMap (KBar k) (GC k)).toMonoidHom (chiN k hN (Multiplicative.ofAdd (1 / n : ℚ)))

lemma sigma_wRoot (n : ℕ) :
    Units.map (sigmaAlg k hN).toAlgHom.toMonoidHom (wRoot k n) = zeta hN n * wRoot k n := by
  apply Units.ext
  change sigmaN k hN (wpow (1 / n : ℚ)) = _
  rw [sigmaN_wpow]
  rfl

lemma zeta_pow {n : ℕ} (hn : 0 < n) : zeta (k := k) hN n ^ n = 1 := by
  rw [zeta, ← map_pow, ← map_pow, ← ofAdd_nsmul, nsmul_eq_mul]
  rw [show (n : ℚ) * (1 / n) = 1 by field_simp, chiN_one, map_one]

/-- `R_n`: the point of `E(C̄)` of the Tate point of `w^{1/n}`. -/
def Rn (n : ℕ) : (E⁄Cb).toAffine.Point :=
  Affine.Point.map (W' := E) (algC (k := k))
    ((PsiA hC (GC k)).symm (tpA t (tame_GC k h2) (wRoot k n)))

/-- `D_n`: the point of `E(C̄)` of the Tate point of `χ_N(1/n)`. -/
def Dn (n : ℕ) : (E⁄Cb).toAffine.Point :=
  Affine.Point.map (W' := E) (algC (k := k))
    ((PsiA hC (GC k)).symm (tpA t (tame_GC k h2) (zeta hN n)))

lemma nsmul_Rn {n : ℕ} (hn : 0 < n) :
    n • Rn h2 t hC n = iotaP h2 t hC (Genuine.genericPoint E) := by
  rw [Rn, ← map_nsmul, ← map_nsmul, ← tpA_pow, wRoot_pow hn, iotaP_generic]
  rfl

lemma tauK_comp_algC :
    (tauK hN).toAlgHom.comp (algC (k := k)) = (algC (k := k)).comp (sigmaAlg k hN).toAlgHom := by
  ext z
  exact tauN_algebraMap hN z

lemma tau_Rn (n : ℕ) :
    Affine.Point.map (W' := E) (tauK hN).toAlgHom (Rn h2 t hC n) =
      Rn h2 t hC n + Dn h2 t hC hN n := by
  rw [Rn, Dn, Affine.Point.map_map, tauK_comp_algC, ← Affine.Point.map_map, PsiA_symm_map,
    tpA_map t (tame_GC k h2) (norm_sigmaN k hN), sigma_wRoot, tpA_mul, map_add, map_add, add_comm]

lemma tau_torsion {n : ℕ} (hn : 0 < n) {T : (E⁄Cb).toAffine.Point} (hT : n • T = 0) :
    Affine.Point.map (W' := E) (tauK hN).toAlgHom T = T := by
  rcases T with _ | ⟨x, y, h⟩
  · rfl
  · obtain ⟨hx, hy⟩ := Iut.EtaleTheta.CoordChange.isIntegral_of_nsmul_eq_zero E hn.ne' h hT
    obtain ⟨cx, hcx⟩ := mem_range_of_isIntegral hx
    obtain ⟨cy, hcy⟩ := mem_range_of_isIntegral hy
    refine eq_of_ptXY' ?_ ?_ ?_
    · rw [map_eq_zero_iff']
    · rw [ptX_map']
      change tauN hN x = x
      rw [← hcx, tauN_algebraMap_KBar]
    · rw [ptY_map']
      change tauN hN y = y
      rw [← hcy, tauN_algebraMap_KBar]

lemma nsmul_Qpt' {n : ℕ} (hn : 0 < n) : n • Genuine.Qpt E n = Genuine.genericPoint E := by
  have hc := Genuine.compatible_divSys_of_charZero E
  have h := hc.2 n 1 hn one_pos
  rw [mul_one, hc.1] at h
  rw [Genuine.Qpt, Genuine.effLevel, if_neg hn.ne']
  exact h

/-- **`ι_*(h_N(Q_n) − Q_n) = D_n`** (proved). Here `h_N(Q_n) − Q_n` is written
`act (galHom h_N) Q_n − Q_n` (`= DivCocycle.divCoc E n h_N` by definition). -/
theorem iotaP_divCoc {n : ℕ} (hn : 0 < n) :
    iotaP h2 t hC (Genuine.act E (Genuine.galHom E (hK h2 t hC hN)) (Genuine.Qpt E n) -
      Genuine.Qpt E n) = Dn h2 t hC hN n := by
  have hT : n • (iotaP h2 t hC (Genuine.Qpt E n) - Rn h2 t hC n) = 0 := by
    rw [nsmul_sub, ← map_nsmul, nsmul_Qpt' hn, nsmul_Rn h2 t hC hn, sub_self]
  have hQ : iotaP h2 t hC (Genuine.Qpt E n) =
      Rn h2 t hC n + (iotaP h2 t hC (Genuine.Qpt E n) - Rn h2 t hC n) := by abel
  rw [map_sub, iotaP_act]
  conv_lhs => rw [hQ]
  rw [map_add, tau_Rn, tau_torsion hN hn hT]
  abel

/-- **`h_N(Q_N) − Q_N` has additive order `N`** (proved). -/
theorem addOrderOf_divCoc :
    addOrderOf (Genuine.act E (Genuine.galHom E (hK h2 t hC hN)) (Genuine.Qpt E N) -
      Genuine.Qpt E N) = N := by
  rw [← addOrderOf_injective _ (iotaP_injective h2 t hC), iotaP_divCoc h2 t hC hN hN, Dn,
    addOrderOf_injective _ (Affine.Point.map_injective (f := algC (k := k))),
    AddEquiv.addOrderOf_eq]
  refine addOrderOf_tpA_root t _ hN ?_
  exact (chiN_prim k hN).map_of_injective
    (Units.map_injective (algebraMap (KBar k) (GC k)).injective)

/-! ### `h_N` lies in `H` of `(E, ℓ, M, false)` when `M` contains the Tate points of `μ_ℓ` -/

lemma iotaP_base (T : E.toAffine.Point) :
    iotaP h2 t hC (Genuine.base E T) =
      Affine.Point.map (W' := E) (algC (k := k)) (pointMap E (algebraMap k (GC k)) T) := by
  rcases T with _ | ⟨x, y, h⟩
  · rfl
  · refine eq_of_ptXY' ?_ ?_ ?_
    · rw [map_eq_zero_iff', map_eq_zero_iff']
      exact ⟨fun h' => absurd h' (Affine.Point.some_ne_zero _),
        fun h' => absurd h' (Affine.Point.some_ne_zero _)⟩
    · rw [ptX_map', ptX_map']
      change iota h2 t hC (algebraMap k (Genuine.Ω E) x) =
        algebraMap (GC k) Cb (algebraMap k (GC k) x)
      rw [iota_algebraMap_k, ← IsScalarTower.algebraMap_apply]
    · rw [ptY_map', ptY_map']
      change iota h2 t hC (algebraMap k (Genuine.Ω E) y) =
        algebraMap (GC k) Cb (algebraMap k (GC k) y)
      rw [iota_algebraMap_k, ← IsScalarTower.algebraMap_apply]

lemma chiN_pow {n : ℕ} (hn : 0 < n) : chiN k hN (Multiplicative.ofAdd (1 / n : ℚ)) ^ n = 1 := by
  rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, show (n : ℚ) * (1 / n) = 1 by field_simp, chiN_one]

/-- **`h_N ∈ H` of `(E, ℓ, M, false)`** (proved), if every `ℓ`-th root of unity of `K̄` comes from
`k` (`hμ`) and `M` contains the point of `E(k)` of the Tate point of every `ζ ∈ μ_ℓ(k)` (`hM`):
`h_N(Q_ℓ) − Q_ℓ` is the point of the Tate point of `χ_N(1/ℓ) ∈ μ_ℓ`. -/
theorem galHom_hK_mem_Hgp {ℓ : ℕ} (hℓ : 0 < ℓ) (M : AddSubgroup E.toAffine.Point)
    (hμ : ∀ z : (KBar k)ˣ, z ^ ℓ = 1 →
      ∃ ζ : kˣ, Units.map (algebraMap k (KBar k)).toMonoidHom ζ = z)
    (hM : ∀ ζ : kˣ, ζ ^ ℓ = 1 → ∃ T ∈ M, pointMap E (algebraMap k (GC k)) T =
      (PsiA hC (GC k)).symm
        (tpA t (tame_GC k h2) (Units.map (algebraMap k (GC k)).toMonoidHom ζ))) :
    Genuine.galHom E (hK h2 t hC hN) ∈ Genuine.Hgp E ℓ M false := by
  rw [Genuine.mem_Hgp_false]
  obtain ⟨ζ, hζ⟩ := hμ _ (chiN_pow hN hℓ)
  have hζℓ : ζ ^ ℓ = 1 := by
    apply Units.map_injective (algebraMap k (KBar k)).injective
    rw [map_pow, hζ, chiN_pow hN hℓ, map_one]
  obtain ⟨T, hTM, hT⟩ := hM ζ hζℓ
  have hzeta : zeta (k := k) hN ℓ = Units.map (algebraMap k (GC k)).toMonoidHom ζ := by
    apply Units.ext
    change algebraMap (KBar k) (GC k) (chiN k hN (Multiplicative.ofAdd (1 / ℓ : ℚ)) : KBar k) =
      algebraMap k (GC k) (ζ : k)
    rw [← hζ, IsScalarTower.algebraMap_apply k (KBar k) (GC k)]
    rfl
  have hEq : Genuine.act E (Genuine.galHom E (hK h2 t hC hN)) (Genuine.Qpt E ℓ) -
      Genuine.Qpt E ℓ = Genuine.base E T := by
    apply iotaP_injective h2 t hC
    rw [iotaP_divCoc h2 t hC hN hℓ, iotaP_base, hT, Dn, hzeta]
  rw [hEq]
  refine ⟨T, ⟨hTM, ?_⟩, rfl⟩
  have hℓ' : Genuine.effLevel ℓ = ℓ := by rw [Genuine.effLevel, if_neg hℓ.ne']
  change T ∈ Submodule.torsionBy ℤ E.toAffine.Point ((Genuine.effLevel ℓ : ℕ) : ℤ)
  rw [Submodule.mem_torsionBy_iff, hℓ']
  have h0 : (ℓ : ℤ) • (PsiA hC (GC k)).symm
      (tpA t (tame_GC k h2) (Units.map (algebraMap k (GC k)).toMonoidHom ζ)) = 0 := by
    rw [← map_zsmul, natCast_zsmul, ← tpA_pow, ← map_pow, hζℓ, map_one, tpA_one, map_zero]
  apply pointMap_injective E (algebraMap k (GC k))
  rw [map_zsmul, hT, map_zero]
  exact h0

end Iut.EtaleTheta.GaussPoint
