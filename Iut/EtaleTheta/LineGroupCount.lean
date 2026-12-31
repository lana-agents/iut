/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.LevelQNDegree
import Iut.EtaleTheta.ThetaYLevelFix
import Iut.EtaleTheta.DivCocycle
import Iut.Cor312.ThetaData.VariableChangePoint
import Iut.Util.SkipPremiseIndex

/-!
# At most `N_j` values of `ρ_{N_j}` on `liftFixSet hC j` (WP-DLG, half (1) of `DivLineGenV`)

Setting of `ThetaYLevelFix.lean`: `E` over `K` with Tate coordinates `C • E = E_q`
(`‖2‖ = 1`, `s² = q`), `Ω = Ω(E)` (`Anabelian/Genuine`), `φ = omegaEquiv hC : Ω ≅ Ω(E_q)`,
`N = N_j = 2(j+1)`, `ρ_N = divCocHom E N : Δ_X → E(Ω)`, `σ ↦ σ(Q_N) − Q_N`, and
`liftFixSet hC j ⊆ Δ_X` the elements with a lift `σ ∈ H_X` such that `φσφ⁻¹` fixes
`levelQN j = K(E_{q^N})`. We prove (**`encard_divCocHom_liftFixSet_le`**):

  `ρ_N(liftFixSet hC j)` has at most `N` elements.

## Proof

* **Transport of points** (generic in `E`, `C`, no Tate input): `Θ = Ψ₀⁻¹ ∘ Ψ₁ : E_q(Ω(E_q)) →
  E(Ω)`, with `Ψ₁ = φ⁻¹` on coordinates and `Ψ₀ : E(Ω) ≃+ E_q(Ω)` the change of variables
  (`Iut.Anabelian.vcEquiv`, additive). `Θ` is additive, sends MR14's `P_X = (τ, y)` to the
  generic point `G` (`Θ_ptX`: `φ(x') = τ`, `φ(y') = y`), and commutes with Galois:
  `σ(Θ Y) = Θ(φσφ⁻¹ Y)` (`act_Θ`). So `P = Θ(P_N)` (`P_N = ptM`, the generic point of the
  source of `[N]` in `Ω(E_q)`) satisfies `N P = G`.
* For a geometric `σ ∈ H_X` (trivial image in `G_K`), `Q_N − P` is `N`-torsion with algebraic
  coordinates, fixed by `σ`; hence `ρ_N(σ) = σP − P = Θ(c(φσφ⁻¹))` with MR14's cocycle
  `c(σ') = σ'(P_N) − P_N` (`divCoc_eq_Θ_cocycle`).
* `c` takes at most `N` values on automorphisms fixing `levelQN j` (`encard_cocycle_le`,
  `LevelQNDegree.lean`: `[L_N : levelQN j] ≤ N`).

**Inputs actually used**: of `δ ∈ liftFixSet` only that some lift `σ` is geometric and `φσφ⁻¹`
fixes `levelQN j`; the proved field-degree bounds of `MulByNDegree.lean` and
`LevelQNDegree.lean`; no named hypothesis. Classically this is the statement that the image is
contained in the line `μ_N = Ker(E_q → E_{q^N}, u ↦ u^N)`; that identification (and that the
image is all of `μ_N`) is **not** formalised; only the cardinality bound is.
-/

open WeierstrassCurve Pi1.Orbifold KummerTheory KummerTheory.Curve AffOrbicurve IntermediateField

noncomputable section

universe u

namespace Iut.EtaleTheta.CoordChange

open Anabelian Anabelian.Genuine CurvesJacobian.Cusp Iut.Anabelian Iut.EtaleTheta.DivCocycle
  CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Iut.Reconstruction.HemiGenuine
  TateCurvesTheta

attribute [local instance low] Classical.propDecidable

/-! ### Points and coordinates -/

section Coords

variable {k : Type*} [Field k]

omit [Field k] in
lemma eq_of_ptXY {k : Type*} [Field k] {W : WeierstrassCurve k} {P Q : W.toAffine.Point}
    (h0 : P = 0 ↔ Q = 0) (hx : ptX P = ptX Q) (hy : ptY P = ptY Q) : P = Q := by
  rcases P with _ | ⟨x, y, h⟩ <;> rcases Q with _ | ⟨x', y', h'⟩
  · rfl
  · exact absurd (h0.mp rfl) (Affine.Point.some_ne_zero _)
  · exact absurd (h0.mpr rfl) (Affine.Point.some_ne_zero _)
  · exact some_ext hx hy

end Coords

/-! ### The transport `Θ : E_q(Ω(E_q)) → E(Ω)` -/

section Transport

variable {K : Type u} [Field K] [CharZero K] {E E' : WeierstrassCurve K} [E.IsElliptic]
  [E'.IsElliptic] {C : VariableChange K} (hC : C • E = E')

local notation "Ω'" => FFClosure (curveE E')
local notation "Pt'" => WeierstrassCurve.Affine.Point (E'.toAffine.baseChange Ω')

omit [CharZero K] [E.IsElliptic] [E'.IsElliptic] in
include hC in
lemma vc_baseChange : C.map (algebraMap K (Ω E)) • (E⁄(Ω E)) = E'⁄(Ω E) := by
  rw [← hC]
  exact map_variableChange _ _ _

/-- `Ψ₀ : E(Ω) ≃+ E_q(Ω)`, the change of variables `C`. -/
def Ψ₀ : (E⁄(Ω E)).toAffine.Point ≃+ (E'⁄(Ω E)).toAffine.Point :=
  (vcEquiv (C.map (algebraMap K (Ω E))) (E⁄(Ω E))).trans (pointCongr (vc_baseChange hC))

/-- `Ψ₁ = φ⁻¹ : E_q(Ω(E_q)) → E_q(Ω)` on coordinates. -/
def Ψ₁ : Pt' →+ (E'⁄(Ω E)).toAffine.Point :=
  Affine.Point.map (W' := E'.toAffine) ((omegaEquiv hC).symm : Ω' →ₐ[K] Ω E)

/-- **The transport** `Θ = Ψ₀⁻¹ ∘ Ψ₁ : E_q(Ω(E_q)) →+ E(Ω)`. -/
def Θ : Pt' →+ (E⁄(Ω E)).toAffine.Point :=
  ((Ψ₀ hC).symm : (E'⁄(Ω E)).toAffine.Point →+ (E⁄(Ω E)).toAffine.Point).comp (Ψ₁ hC)

omit [CharZero K] [E.IsElliptic] [E'.IsElliptic] in
lemma ptX_map {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (P : (E'⁄A).toAffine.Point) :
    ptX (Affine.Point.map (W' := E'.toAffine) f P) = f (ptX P) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_zero f).symm
  · rfl

omit [CharZero K] [E.IsElliptic] [E'.IsElliptic] in
lemma ptY_map {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra K B] (f : A →ₐ[K] B)
    (P : (E'⁄A).toAffine.Point) :
    ptY (Affine.Point.map (W' := E'.toAffine) f P) = f (ptY P) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact (map_zero f).symm
  · rfl

omit [CharZero K] [E.IsElliptic] [E'.IsElliptic] in
lemma map_eq_zero_iff {A B : Type*} [Field A] [Field B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (P : (E'⁄A).toAffine.Point) :
    Affine.Point.map (W' := E'.toAffine) f P = 0 ↔ P = 0 := by
  rcases P with _ | ⟨x, y, h⟩
  · exact ⟨fun _ => rfl, fun _ => map_zero _⟩
  · exact ⟨fun h' => absurd h' (Affine.Point.some_ne_zero _),
      fun h' => absurd h' (Affine.Point.some_ne_zero _)⟩

omit [CharZero K] [E.IsElliptic] [E'.IsElliptic] in
/-- **`Ψ₀` commutes with `K`-algebra maps of `Ω`**. -/
lemma Ψ₀_map (f : Ω E →ₐ[K] Ω E) (X : (E⁄(Ω E)).toAffine.Point) :
    Ψ₀ hC (Affine.Point.map (W' := E) f X) = Affine.Point.map (W' := E') f (Ψ₀ hC X) := by
  rcases X with _ | ⟨x, y, h⟩
  · change Ψ₀ hC (Affine.Point.map (W' := E) f 0) = Affine.Point.map (W' := E') f (Ψ₀ hC 0)
    simp only [map_zero]
  · refine eq_of_ptXY ?_ ?_ ?_
    · simp only [Ψ₀, AddEquiv.trans_apply, AddEquiv.map_eq_zero_iff, map_eq_zero_iff]
    · rw [ptX_map]
      simp only [Ψ₀, AddEquiv.trans_apply, ptX_pointCongr, vcEquiv_apply]
      change vcX _ (f x) = f (vcX _ x)
      simp only [vcX, map_div₀, map_sub, map_pow, VariableChange.map_r, VariableChange.map_u,
        Units.coe_map, MonoidHom.coe_coe, AlgHom.commutes]
    · rw [ptY_map]
      simp only [Ψ₀, AddEquiv.trans_apply, ptY_pointCongr, vcEquiv_apply]
      change vcY _ (f x) (f y) = f (vcY _ x y)
      simp only [vcY, map_div₀, map_sub, map_mul, map_pow, VariableChange.map_r,
        VariableChange.map_s, VariableChange.map_t, VariableChange.map_u, Units.coe_map,
        MonoidHom.coe_coe, AlgHom.commutes]

omit [CharZero K] [E.IsElliptic] [E'.IsElliptic] in
lemma Ψ₀_symm_map (f : Ω E →ₐ[K] Ω E) (Y : (E'⁄(Ω E)).toAffine.Point) :
    Affine.Point.map (W' := E) f ((Ψ₀ hC).symm Y) =
      (Ψ₀ hC).symm (Affine.Point.map (W' := E') f Y) := by
  apply (Ψ₀ hC).injective
  rw [Ψ₀_map, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]

/-- **`Θ` sends MR14's `P_X` to the generic point** `G` of `E(Ω)`. -/
lemma Θ_ptX : Θ hC (CurvesJacobian.Cusp.ptX E') = genericPoint E := by
  apply (Ψ₀ hC).injective
  change Ψ₀ hC ((Ψ₀ hC).symm (Ψ₁ hC (CurvesJacobian.Cusp.ptX E'))) = _
  rw [AddEquiv.apply_symm_apply]
  have hG : Ψ₀ hC (genericPoint E) = pointCongr (vc_baseChange hC)
      (vcPoint (C.map (algebraMap K (Ω E))) (E⁄(Ω E)) (genericPoint E)) := rfl
  refine eq_of_ptXY ?_ ?_ ?_
  · rw [hG]
    exact ⟨fun h' => absurd h' (Affine.Point.some_ne_zero _),
      fun h' => absurd h' (by rw [AddEquiv.map_eq_zero_iff]; exact Affine.Point.some_ne_zero _)⟩
  · rw [hG, ptX_pointCongr]
    change (omegaEquiv hC).symm (embE E' (WeierstrassCurve.Affine.CoordinateRing.genX
      E'.toAffine)) = vcX _ (xG E)
    rw [embE_genX, omegaEquiv_symm_coordT]
    rfl
  · rw [hG, ptY_pointCongr]
    change (omegaEquiv hC).symm (embE E' (WeierstrassCurve.Affine.CoordinateRing.genY
      E'.toAffine)) = vcY _ (xG E) (yG E)
    have h : embE E' (WeierstrassCurve.Affine.CoordinateRing.genY E'.toAffine) =
        hemiOmegaEquiv E' (yG E') := by
      rw [yG, hemiOmegaEquiv_algebraMap]
      rfl
    rw [h, ← omegaEquiv_yMod hC, AlgEquiv.symm_apply_apply]
    rfl

/-- **`Θ` is Galois-equivariant**: `σ(Θ Y) = Θ(φσφ⁻¹ Y)`. -/
lemma act_Θ (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) (Y : Pt') :
    Genuine.act E (galHom E σ) (Θ hC Y) =
      Θ hC (CurvesJacobian.Cusp.act E'
        (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ) Y) := by
  have key : (σk E (galHom E σ)).comp ((omegaEquiv hC).symm : Ω' →ₐ[K] Ω E) =
      ((omegaEquiv hC).symm : Ω' →ₐ[K] Ω E).comp
        (resK E' (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ)) :=
    AlgHom.ext fun z => by
      change (galHom E σ) ((omegaEquiv hC).symm z) =
        (omegaEquiv hC).symm ((omegaEquiv hC) (σ ((omegaEquiv hC).symm z)))
      rw [AlgEquiv.symm_apply_apply]
      exact galEquiv_symm_apply E σ _
  change Affine.Point.map (W' := E) (S := K) (σk E (galHom E σ)) ((Ψ₀ hC).symm (Ψ₁ hC Y)) =
    (Ψ₀ hC).symm (Ψ₁ hC (Affine.Point.map (W' := E'.toAffine)
      (resK E' (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ)) Y))
  rw [Ψ₀_symm_map]
  congr 1
  unfold Ψ₁
  rw [Affine.Point.map_map, Affine.Point.map_map, key]

/-- **The division cocycle through `Θ`** (proved): for a geometric `σ ∈ H_X` (fixing every
element integral over `K`), `ρ_N(σ) = σ(Q_N) − Q_N = Θ(c(φσφ⁻¹))`, `c` MR14's cocycle
`σ' ↦ σ'(P_N) − P_N`. -/
theorem divCoc_eq_Θ_cocycle {N : ℕ} [NeZero N] {σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E}
    (hσa : ∀ z : Ω E, IsIntegral K z → σ z = z) :
    divCoc E N σ =
      Θ hC (cocycle E' N (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ)) := by
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set P := Θ hC (ptM E' N) with hPdef
  have hP : N • P = genericPoint E := by
    rw [hPdef, ← map_nsmul, nsmul_ptM, Θ_ptX]
  have hT : N • (Qpt E N - P) = 0 := by
    rw [nsmul_sub, nsmul_Qpt E hN, hP, sub_self]
  have hfixT : Genuine.act E (galHom E σ) (Qpt E N - P) = Qpt E N - P :=
    act_torsion_of_fix E hN hσa hT
  have e : Qpt E N = P + (Qpt E N - P) := by abel
  rw [divCoc, e, map_add, hfixT, hPdef, act_Θ, cocycle, map_sub]
  abel

end Transport

/-! ### The count -/

section Count

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {E : WeierstrassCurve K} [E.IsElliptic]
  {C : VariableChange K} (hC : C • E = t.tateCurve)

/-- **`liftFixSet hC j` is a subgroup of `Δ_X`** (proved: products and inverses of lifts are
lifts, and `galConjMul` is multiplicative). -/
def liftFixSubgroup (j : ℕ) : Subgroup (deltaPi (galoisData E 1 ⊥ false)) where
  carrier := liftFixSet h2 h12 hs hC j
  one_mem' := ⟨1, rfl, by rw [OneMemClass.coe_one, map_one]; exact one_mem _⟩
  mul_mem' := by
    rintro a b ⟨σ, hσ, hf⟩ ⟨τ, hτ, hg⟩
    refine ⟨σ * τ, ?_, ?_⟩
    · rw [QuotientGroup.mk_mul, hσ, hτ]
      rfl
    · rw [Subgroup.coe_mul, map_mul]
      exact mul_mem hf hg
  inv_mem' := by
    rintro a ⟨σ, hσ, hf⟩
    refine ⟨σ⁻¹, ?_, ?_⟩
    · rw [QuotientGroup.mk_inv, hσ]
      rfl
    · rw [InvMemClass.coe_inv, map_inv]
      exact inv_mem hf

/-- **`ρ_{N_j}(liftFixSet hC j)` has at most `N_j` elements** (proved; see the module
docstring). -/
theorem encard_divCocHom_liftFixSet_le (j : ℕ) :
    (divCocHom E (2 * (j + 1)) '' liftFixSet h2 h12 hs hC j).encard ≤ 2 * (j + 1) := by
  have hN : 0 < 2 * (j + 1) := Nat.mul_pos two_pos j.succ_pos
  set S' : Set (FFClosure (curveE t.tateCurve) ≃ₐ[K₀ K (coordT (xN t.tateCurve))]
    FFClosure (curveE t.tateCurve)) := {σ | σ ∈ (levelQN h2 h12 hs j).fixingSubgroup} with hS'
  have hsub : divCocHom E (2 * (j + 1)) '' liftFixSet h2 h12 hs hC j ⊆
      (fun Y => Multiplicative.ofAdd (Θ hC Y)) '' (cocycle t.tateCurve (2 * (j + 1)) '' S') := by
    rintro _ ⟨δ, ⟨σ, hσδ, hσfix⟩, rfl⟩
    refine ⟨_, ⟨_, hσfix, rfl⟩, ?_⟩
    have hgeo : hToGk (dataXG E) σ = 1 := by
      have h := δ.2
      rw [← hσδ] at h
      exact h
    change Multiplicative.ofAdd (Θ hC _) =
      Multiplicative.ofAdd (divCocPi E (2 * (j + 1)) (δ : Pi (dataXG E)))
    rw [← hσδ, divCocPi_mk E hN, divCoc_eq_Θ_cocycle hC (fix_of_hToGk E hgeo)]
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ (cocycle t.tateCurve (2 * (j + 1)) '' S').encard := Set.encard_image_le _ _
    _ ≤ 2 * (j + 1) := LineDegree.encard_cocycle_le h2 h12 hs j S' fun _ h => h

/-- `encard_divCocHom_liftFixSet_le` for the family `divFam E` (proved). -/
theorem encard_divFam_liftFixSet_le (j : ℕ) :
    (divFam E (2 * (j + 1)) '' liftFixSet h2 h12 hs hC j).encard ≤ 2 * (j + 1) := by
  have e : divFam E (2 * (j + 1)) = divCocHom E (2 * (j + 1)) := dif_neg (by omega)
  rw [e]
  exact encard_divCocHom_liftFixSet_le h2 h12 hs hC j

end Count

end Iut.EtaleTheta.CoordChange

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
