/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TateBaseChange

/-!
# Points of MR14's levels over finite extensions of `K` (MR30 WP-PSI5)

MR14's points of the levels `L_j` (`exists_ratPoint_tate`, `thetaSys_points`) are `K`-rational:
they lie over Tate points `u ∈ K^×`. At the evaluation points (`u^{2(j+1)} = s^a·i`) such `u`
exist only if `K` contains the relevant roots (for the label `0`: `ζ₈ ∈ K`). Here the points
lie over Tate points `u' ∈ K'^×` of a **finite** extension `K'/K` (`NormedAlgebra K K'`, `K'`
complete; e.g. `K' = K(u, u₀)` with the spectral norm). Everything is **proved**:

* `evalCoverExt`: evaluation of `K[E_q][1/ψ_m]` at the `K'`-Tate point `u'` (the base change
  `mapRing` followed by `evalTate` over `K'`); `exists_place_ext`: a place `A` of
  `Ω = K(E_q)^alg` containing `K` whose centre on the level `L_m` (`mulByNField`) is the kernel of
  this evaluation, so (`residue_eq_zero_iff_ext`) **`A` lies over `u'`**: a function on `L_m`
  vanishes at `A` iff it vanishes at `u'`; its residue field is algebraic over `K`
  (`isIntegral_of_finResidues`), and the residues of the functions on `L_m` lie in a subfield of
  `κ(A)` finite over `K` (the residue field of the point; `FinResidues`);
* **`thetaSys_evalPlaces`**: for the chosen system, every label `a`, level `j` and every
  `u' ∈ K'^×` with `u'^{2(j+1)} = s^a·i` (`i ∈ K`, `i² = −1`) there is such a place `A` over `u'`,
  base points `V ≤ A` over `O` exist, and at each of them the class `classAt η j n` (`n ∣ 2(j+1)`)
  satisfies `ClassAtPoint` with value **`s^{−a²}·Θ̈(i)` ∈ K** — the same value as at MR14's
  `K`-rational points (`thetaSys_evalPoints`). The value is in `K` because `u'^{2(j+1)} ∈ K`:
  the level function `F_N` has the value `f_N(s^a·i)` at `A` (`evalTate_mapRing_thetaLevel`,
  `thetaLevel_bc`), and `classAt_place_mul` (MR14) needs only a place, not a rational point.

**Inputs actually used.** The place depends on `u'` only through the evaluation map at `u'`;
the class statement uses the chosen system (`thetaSysL`, `thetaSysEta`) through
`thetaSys_explicit` (the level function `F_N` and its values at `K`-points), MR14's
`classAt_place_mul`, and `exists_levelData` (over `K` and over `K'`) for the regularity of
`F_N` and its values at `K'`-points.
-/

open Polynomial TateCurvesTheta TateParameter WeierstrassCurve WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp

noncomputable section

universe u

namespace Iut.EtaleTheta

/-! ### Residues at a place centred on a point with values in an extension field -/

section Residue

variable {k Ω K' : Type u} [Field k] [Field Ω] [Algebra k Ω] [Field K'] [Algebra k K'] {t : Ω}
  {W : ValuationSubring Ω}

omit [Algebra k K'] in
/-- If the centre of `W` on `M` is the kernel of `ev : k[M] → K'` (a `k`-algebra map), the
residue of `b` vanishes iff `ev b = 0`. -/
theorem residue_eq_zero_iff_ext (hW : IsCentered k t W) (M : IntermediateField (K₀ k t) Ω)
    (ev : coordRing k t M →+* K') (hQ : centerIdeal hW M = RingHom.ker ev) (b : coordRing k t M) :
    residue W ⟨toΩ t M b, toΩ_mem hW M b⟩ = 0 ↔ ev b = 0 := by
  rw [residue_eq_zero_iff, ← RingHom.mem_ker, ← hQ, mem_centerIdeal_iff_mem_nonunits,
    mem_maximalIdeal]

/-- If the centre of `W` on `M` is the kernel of `ev` and `ev b` is the image of `c ∈ k`, the
residue of `b` is the residue of `c`. -/
theorem residue_toΩ_eq_ext (hW : IsCentered k t W) (M : IntermediateField (K₀ k t) Ω)
    (ev : coordRing k t M →+* K') (hev : ∀ c, ev (algebraMap k _ c) = algebraMap k K' c)
    (hQ : centerIdeal hW M = RingHom.ker ev) (b : coordRing k t M) (c : k)
    (hb : ev b = algebraMap k K' c) :
    residue W ⟨toΩ t M b, toΩ_mem hW M b⟩ = residue W ⟨algebraMap k Ω c, hW.1 _⟩ := by
  rw [← sub_eq_zero, ← map_sub]
  have h := (residue_eq_zero_iff_ext hW M ev hQ (b - algebraMap k _ c)).2
    (by rw [RingHom.map_sub, hev, hb, sub_self])
  convert h using 2
  apply Subtype.ext
  change toΩ t M b - algebraMap k Ω c = toΩ t M (b - algebraMap k _ c)
  rw [RingHom.map_sub, toΩ_algebraMap_k]

omit [Algebra k Ω] [Algebra k K'] in
/-- A ring map compatible with the `k`-structures commutes with `aeval`. -/
theorem map_aeval_of_comp {S T : Type*} [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
    (f : S →+* T) (hf : ∀ c, f (algebraMap k S c) = algebraMap k T c) (x : S) (p : k[X]) :
    f (aeval x p) = aeval (f x) p := by
  rw [aeval_def, aeval_def, hom_eval₂]
  congr 1
  ext c
  exact hf c

/-- The centre is nonzero if it is the kernel of a `k`-algebra map to an algebraic
extension (`t` is transcendental). -/
theorem centerIdeal_ne_bot_ext [Algebra.IsAlgebraic k K'] (ht : Transcendental k t)
    (hW : IsCentered k t W) (M : IntermediateField (K₀ k t) Ω) (ev : coordRing k t M →+* K')
    (hev : ∀ c, ev (algebraMap k _ c) = algebraMap k K' c)
    (hQ : centerIdeal hW M = RingHom.ker ev) : centerIdeal hW M ≠ ⊥ := by
  intro h
  set τ' : coordRing k t M := algebraMap (A₀ k t) (coordRing k t M) ⟨t, Algebra.subset_adjoin rfl⟩
  obtain ⟨p, hp0, hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := k) (ev τ')
  have hz : aeval τ' p ∈ centerIdeal hW M := by
    rw [hQ, RingHom.mem_ker, map_aeval_of_comp ev hev, hp]
  rw [h, Ideal.mem_bot] at hz
  have hz' := congrArg (toΩ t M) hz
  rw [RingHom.map_zero, map_aeval_of_comp (toΩ t M) (toΩ_algebraMap_k M)] at hz'
  exact ht ⟨p, hp0, hz'⟩

end Residue

/-! ### Evaluation at a `K'`-Tate point and the place over it -/

section Point

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} {K' : Type u} [NormedField K'] [NormedAlgebra K K'] [CompleteSpace K']
  [IsUltrametricDist K']

local notation "Ω" => FFClosure (curveE t.tateCurve)
local notation "τ" => coordT (xN t.tateCurve)

omit [IsUltrametricDist K] [CharZero K] [CompleteSpace K'] [IsUltrametricDist K'] in
theorem mapRing_algebraMap (c : K) :
    mapRing (K' := K') t (algebraMap K (TateRing t) c) =
      algebraMap K' (TateRing (t.bc K')) (algebraMap K K' c) := by
  rw [AdjoinRoot.algebraMap_eq', AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    RingHom.comp_apply, mapRing, AdjoinRoot.lift_of, RingHom.comp_apply]
  simp

variable [t.tateCurve.IsElliptic] (m : ℕ) [NeZero m] (h12 : (12 : K) ≠ 0) {u' : K'ˣ}
  (hu' : OffOrbit (t.bc K') u')
  (hψ : evalTate (t.bc K') (twelve_ne_zero_bc h12) hu' (psiN (t.bc K').tateCurve m) ≠ 0)

/-- **Evaluation of `K[E_q][1/ψ_m]` at the `K'`-Tate point `u'`** (`ψ_m(u') ≠ 0`): the base
change `mapRing` followed by `evalTate` over `K'`. -/
def evalCoverExt : coverRingN t.tateCurve m →+* K' :=
  IsLocalization.Away.lift (psiN t.tateCurve m)
    (g := (evalTate (t.bc K') (twelve_ne_zero_bc h12) hu').comp (mapRing t))
    (by rw [RingHom.comp_apply, mapRing_psiN]; exact IsUnit.mk0 _ hψ)

omit [IsUltrametricDist K] [CharZero K] [t.tateCurve.IsElliptic] [NeZero m] in
theorem evalCoverExt_algebraMap (a : TateRing t) :
    evalCoverExt m h12 hu' hψ (algebraMap _ _ a) =
      evalTate (t.bc K') (twelve_ne_zero_bc h12) hu' (mapRing t a) :=
  IsLocalization.Away.lift_eq _ _ a

omit [IsUltrametricDist K] [CharZero K] [t.tateCurve.IsElliptic] [NeZero m] in
theorem evalCoverExt_algebraMap_K (c : K) :
    evalCoverExt m h12 hu' hψ (algebraMap K _ c) = algebraMap K K' c := by
  rw [IsScalarTower.algebraMap_apply K (TateRing t) (coverRingN t.tateCurve m),
    evalCoverExt_algebraMap, mapRing_algebraMap, evalTate_algebraMap]

/-- Evaluation of the coordinate ring of `L_m` at `u'`. -/
def evalLevelExt : coordRing K τ (mulByNField t.tateCurve m) →+* K' :=
  (evalCoverExt m h12 hu' hψ).comp (coverEquivCoordRing t.tateCurve m).symm.toRingHom

omit [IsUltrametricDist K] in
theorem evalLevelExt_coverEquiv (b : coverRingN t.tateCurve m) :
    evalLevelExt m h12 hu' hψ (coverEquivCoordRing t.tateCurve m b) =
      evalCoverExt m h12 hu' hψ b := by
  simp [evalLevelExt]

omit [IsUltrametricDist K] in
theorem evalLevelExt_algebraMap (c : K) :
    evalLevelExt m h12 hu' hψ (algebraMap K _ c) = algebraMap K K' c := by
  rw [← coverEquivCoordRing_algebraMap, evalLevelExt_coverEquiv, evalCoverExt_algebraMap_K]

/-- `evalLevelExt` as a `K`-algebra map. -/
def evalLevelExtₐ : coordRing K τ (mulByNField t.tateCurve m) →ₐ[K] K' :=
  { evalLevelExt m h12 hu' hψ with commutes' := evalLevelExt_algebraMap m h12 hu' hψ }

omit [IsUltrametricDist K] in
/-- The kernel of the evaluation at a point over an algebraic extension is maximal. -/
theorem ker_evalLevelExt_isMaximal [Algebra.IsAlgebraic K K'] :
    (RingHom.ker (evalLevelExt m h12 hu' hψ)).IsMaximal := by
  have hF := Subalgebra.isField_of_algebraic (evalLevelExtₐ m h12 hu' hψ).range
  have e := (evalLevelExtₐ m h12 hu' hψ).quotientKerEquivRange
  exact Ideal.Quotient.maximal_of_isField _ (MulEquiv.isField hF e.toMulEquiv)

omit [IsUltrametricDist K] in
/-- **A place of `Ω` over the `K'`-Tate point `u'`**: a valuation subring centred on the
`τ`-line whose centre on `L_m` is the kernel of the evaluation at `u'`. -/
theorem exists_place_ext [Algebra.IsAlgebraic K K'] :
    ∃ (W : ValuationSubring Ω) (hW : IsCentered K τ W),
      centerIdeal hW (mulByNField t.tateCurve m) = RingHom.ker (evalLevelExt m h12 hu' hψ) := by
  haveI := ker_evalLevelExt_isMaximal m h12 hu' hψ
  exact exists_isCentered_centerIdeal_eq _ _

variable (K) in
/-- **The residues of the functions on `M` at the place `A` lie in a subfield of `κ(A)` finite
over `K`** (the residue field of the point is a finite extension of `K`; a definition, a
statement). -/
def FinResidues (A : ValuationSubring Ω) (hk : ∀ c : K, algebraMap K Ω c ∈ A)
    (M : IntermediateField (K₀ K τ) Ω) : Prop :=
  letI := resAlg A hk
  ∃ k₁ : IntermediateField K (ResidueField A), FiniteDimensional K k₁ ∧
    ∀ (x : Ω) (_ : x ∈ M) (hxA : x ∈ A), residue A ⟨x, hxA⟩ ∈ k₁

set_option maxHeartbeats 1000000 in
-- the quotient of the coordinate ring and the residue maps are slow to elaborate
set_option synthInstance.maxHeartbeats 400000 in
-- the quotient of the coordinate ring of `L_m` and its `K`-module structure are slow to find
omit [IsUltrametricDist K] in
/-- **The place over `u'` has a finite residue field on `L_m`** (proved; `K'/K` finite): the
residues of the coordinate ring are the image of `k[L_m]/ker ev ↪ K'` (finite over `K`) under
the residue map, and residues of `L_m ∩ A` are quotients of those (`exists_eq_div`). -/
theorem finResidues_ext [FiniteDimensional K K'] {W : ValuationSubring Ω} (hW : IsCentered K τ W)
    (hQ : centerIdeal hW (mulByNField t.tateCurve m) = RingHom.ker (evalLevelExt m h12 hu' hψ)) :
    FinResidues K W hW.1 (mulByNField t.tateCurve m) := by
  letI := resAlg W hW.1
  let M := mulByNField t.tateCurve m
  let f := evalLevelExtₐ m h12 hu' hψ
  -- the residue map on the coordinate ring, a `K`-algebra map
  let ρ : coordRing K τ M →ₐ[K] ResidueField W :=
    { toRingHom := (residue W).comp (toW hW M)
      commutes' := fun c => by
        change residue W (toW hW M (algebraMap K _ c)) = residue W ⟨algebraMap K Ω c, hW.1 c⟩
        exact congrArg (residue W) (Subtype.ext (toΩ_algebraMap_k M c)) }
  have hρ : ∀ b ∈ RingHom.ker f, ρ b = 0 := fun b hb => by
    change residue W (toW hW M b) = 0
    rw [residue_eq_zero_iff]
    have : b ∈ centerIdeal hW M := by rw [hQ]; exact hb
    exact this
  let ψQ := Ideal.Quotient.liftₐ (RingHom.ker f) ρ hρ
  haveI : FiniteDimensional K (coordRing K τ M ⧸ RingHom.ker f) :=
    Module.Finite.of_injective (Ideal.kerLiftAlg f).toLinearMap (Ideal.kerLiftAlg_injective f)
  let S : Subalgebra K (ResidueField W) := ψQ.range
  haveI : FiniteDimensional K S := by
    have e : Subalgebra.toSubmodule ψQ.range = LinearMap.range ψQ.toLinearMap := by
      ext; rfl
    change FiniteDimensional K (Subalgebra.toSubmodule ψQ.range)
    rw [e]
    infer_instance
  have hinv : ∀ x ∈ S, x⁻¹ ∈ S := fun x hx => by
    have hi : IsIntegral K (⟨x, hx⟩ : S) := Algebra.IsIntegral.isIntegral _
    exact S.inv_mem_of_algebraic (x := ⟨x, hx⟩) (hi.map S.val).isAlgebraic
  let k₁ := S.toIntermediateField hinv
  haveI : FiniteDimensional K k₁ := by
    change FiniteDimensional K S
    infer_instance
  have hρS : ∀ b, ρ b ∈ k₁ := fun b => ⟨Ideal.Quotient.mk _ b, rfl⟩
  refine ⟨k₁, inferInstance, fun x hxM hxA => ?_⟩
  haveI := isSeparable_of_charZero (t := τ) M
  haveI : Algebra.IsAlgebraic K K' := Algebra.IsAlgebraic.of_finite K K'
  obtain ⟨b, s, hs, rfl⟩ := exists_eq_div (transcendental_tau t.tateCurve) hW M
    (centerIdeal_ne_bot_ext (transcendental_tau t.tateCurve) hW M (evalLevelExt m h12 hu' hψ)
      (evalLevelExt_algebraMap m h12 hu' hψ) hQ) hxM hxA
  have hs0 : ρ s ≠ 0 := by
    change residue W (toW hW M s) ≠ 0
    rw [Ne, residue_eq_zero_iff]
    exact hs
  have hs0' : toΩ τ M s ≠ 0 := by
    intro h
    apply hs0
    change residue W (toW hW M s) = 0
    rw [residue_eq_zero_iff]
    have : (toW hW M s : W) = 0 := Subtype.ext h
    rw [this]
    exact zero_mem _
  have e : (⟨toΩ τ M b / toΩ τ M s, hxA⟩ : W) * toW hW M s = toW hW M b :=
    Subtype.ext (div_mul_cancel₀ _ hs0')
  have h1 := congrArg (residue W) e
  rw [map_mul] at h1
  have : residue W ⟨toΩ τ M b / toΩ τ M s, hxA⟩ = ρ b * (ρ s)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hs0]
    exact h1
  rw [this]
  exact mul_mem (hρS b) (inv_mem (hρS s))

omit [CompleteSpace K] [IsUltrametricDist K] [CompleteSpace K'] [IsUltrametricDist K'] in
/-- **The residue field of a place with finite residues on `M` is algebraic over `K`**
(proved; `isIntegral_residueField_of_rational` over the finite subfield `k₁`, then
transitivity). -/
theorem isIntegral_of_finResidues {A : ValuationSubring Ω} (hk : ∀ c : K, algebraMap K Ω c ∈ A)
    (M : IntermediateField (K₀ K τ) Ω) (h : FinResidues K A hk M) :
    letI := resAlg A hk; Algebra.IsIntegral K (ResidueField A) := by
  letI := resAlg A hk
  obtain ⟨k₁, hfin, hres⟩ := h
  haveI : Algebra.IsAlgebraic M Ω := Algebra.IsAlgebraic.tower_top (K := K₀ K τ) _
  haveI : Algebra.IsIntegral k₁ (ResidueField A) :=
    isIntegral_residueField_of_rational (E := M) A fun a ha => ⟨⟨_, hres _ a.2 ha⟩, rfl⟩
  exact Algebra.IsIntegral.trans k₁

variable {m} in
/-- **`A` lies over the `K'`-Tate point `u'`** (a definition, a statement): the functions on the
cover `L_m` are integral at `A`, and such a function vanishes at `A` iff it vanishes at `u'`
(the centre of `A` on `L_m` is the kernel of the evaluation at `u'`). -/
def LiesOverExt (A : ValuationSubring Ω) : Prop :=
  ∃ hmem : ∀ b : coverRingN t.tateCurve m, mulByNEmb t.tateCurve m (algebraMap _ _ b) ∈ A,
    ∀ b : coverRingN t.tateCurve m,
      residue A ⟨_, hmem b⟩ = 0 ↔ evalCoverExt m h12 hu' hψ b = 0

end Point

end Iut.EtaleTheta
