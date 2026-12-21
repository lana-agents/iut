/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.ConstStageKummer

/-!
# Kummer classes of constants along a field automorphism of `k̄` (MR9 wave 10)

`Thm19/ConstStageKummer.lean` reduces the conjugation property on `\bar{ℚ}` to an automorphism
`σ` of `\bar{ℚ}` compatible with a family of maps of the constant stages `U_K` on the Kummer
classes of the algebraic numbers (`KummerConstCompatConst`), and shows that the canonical family
`constStageMap αX ψ χ` has the stage-conjugation property. Here both are produced from a **field
automorphism `s` of `k̄`** compatible with `αX` (`s (g · z) = αX(g) · s z`):

* `gkConj αX s`: the automorphism `ψ = s (·) s⁻¹` of `G_k` (`piToGk_gkConj`: `αX` lies over it);
* `kbarMuAut s n`, `zHatConj s L`: `s` on `μ_n(Ω)` and on `Ẑ(1) = lim μ_n(Ω)` (through
  `μ_n(k̄) ≃ μ_n(Ω)`), `αX`-equivariant (`zHatConj_smul`);
* `mk_eq_one_of_isMulCoboundary_proj`: a class of `H¹(Π_U, Ẑ(1))` all of whose `μ_n`-components
  vanish is trivial (`h1ToLimit_injective` for `Π_U`);
* **`constH1Iso_kummerMapZHat_const`**: `constH1Iso αX ψ χ` maps the Kummer class of `c ∈ K^×` at
  `U_K` to the Kummer class of `s(c)` at `U_{ψ(K)}` (Kummer cocycles `g ↦ g(c^{1/n}) / c^{1/n}`,
  with the root `s(c^{1/n})` of `s(c)`);
* `ratClosureRestrict s`: `s` on `\bar{ℚ} ⊆ k̄`;
* **`exists_constKummer_of_kbarConj`**: the conclusion of the local debt `LocalConstKummer`
  (`ConstStageConjEquivariant` and `KummerConstCompatConst`, for the canonical family and the
  restriction of `s` to `\bar{ℚ}`) from such an `s`.
-/

open CategoryTheory AlgebraicGeometry Pi1 Pi1.Orbifold KummerTheory KummerTheory.Curve
  AffOrbicurve WeilCurves.FunctionField CurvesJacobian CurvesJacobian.Kummer CurvesJacobian.Cusp
  CurvesJacobian.LocAn Belyi Belyi.Anabelian groupCohomology

universe u

noncomputable section

namespace Iut.Reconstruction.Thm19

set_option linter.unusedSectionVars false

/-! ### `s` on `\bar{ℚ}` -/

section Restrict

variable {L : Type*} [Field L] [CharZero L]

/-- **A ring automorphism of a field `L` restricts to `\bar{ℚ} ⊆ L`** (the algebraic closure of
`ℚ` in `L`). -/
def ratClosureRestrict (s : L ≃+* L) : algebraicClosure ℚ L ≃+* algebraicClosure ℚ L where
  toFun y := ⟨s y, mem_algebraicClosure_iff.2
    (isAlgebraic_rat_map s.toRingHom (mem_algebraicClosure_iff.1 y.2))⟩
  invFun y := ⟨s.symm y, mem_algebraicClosure_iff.2
    (isAlgebraic_rat_map s.symm.toRingHom (mem_algebraicClosure_iff.1 y.2))⟩
  left_inv _ := Subtype.ext (s.symm_apply_apply _)
  right_inv _ := Subtype.ext (s.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul s _ _)
  map_add' _ _ := Subtype.ext (map_add s _ _)

@[simp] lemma coe_ratClosureRestrict (s : L ≃+* L) (y : algebraicClosure ℚ L) :
    ((ratClosureRestrict s y : algebraicClosure ℚ L) : L) = s y := rfl

end Restrict

/-- The index `n` of `Ẑ(1)_A` as an index of `Ẑ(1)_B` (`B` of characteristic `0`; reducible, so
that `(idxCast i).n` is `i.n` up to reducible unfolding). -/
abbrev idxCast {A B : Type*} [Field A] [Field B] [CharZero B] (i : KummerIndex A) :
    KummerIndex B :=
  ⟨i.n, Nat.cast_ne_zero.mpr i.n_ne_zero⟩

/-! ### `H¹(Π_U, Ẑ(1))` is detected on the `μ_n`-components -/

section Inj

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (D : Pi1.Orbifold.GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]

lemma transition_pi_smul {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (g : Pi D)
    (ζ : Mu n Ω) : Mu.transition h (g • ζ) = g • Mu.transition h ζ := by
  induction g using QuotientGroup.induction_on with
  | H σ => exact Mu.transition_smul h (σ : Ω ≃ₐ[K₀ k t] Ω) ζ

/-- The `μ_n`-component `H¹(Π_U, Ẑ(1)) → H¹(Π_U, μ_n)`. -/
abbrev projH1 (L : Type*) [Field L] (i : KummerIndex L) :
    ContH1 (Pi D) (ZHatOne L Ω) →* ContH1 (Pi D) (Mu i.n Ω) :=
  ContH1.map (MonoidHom.id (Pi D)) continuous_id (ZHatOne.proj i) (ZHatOne.continuous_proj i)
    (fun g x => proj_pi_smul i g x)

/-- `projH1` of a Kummer class (`map_proj_kummerMapZHat`). -/
lemma projH1_kummerMapZHat (i : KummerIndex (F D)) (u : units D) :
    projH1 D (F D) i (kummerMapZHat D u) = kummerMap D i.n u :=
  map_proj_kummerMapZHat i u

/-- **A class of `H¹(Π_U, Ẑ(1))` whose `μ_n`-components are all trivial is trivial** (the proof
of `h1ToLimit_injective` for `Π_U`: compatible trivialisations exist by compactness). -/
theorem mk_eq_one_of_isMulCoboundary_proj (L : Type*) [Field L]
    (c : ContH1.cocycles (Pi D) (ZHatOne L Ω))
    (hi : ∀ i : KummerIndex L, IsMulCoboundary₁ (fun g => ZHatOne.proj i (c g))) :
    ContH1.mk c = 1 := by
  let T : KummerIndex L → Type _ := fun i =>
    {m : Mu i.n Ω // ∀ g : Pi D, g • m / m = ZHatOne.proj i (c g)}
  haveI : ∀ i, Nonempty (T i) := fun i => let ⟨m, hm⟩ := hi i; ⟨⟨m, hm⟩⟩
  obtain ⟨sf, hsf⟩ := exists_compatible_family T
    (fun i j h m => ⟨Mu.transition h m.1, fun g => by
      rw [← transition_pi_smul D h, ← map_div, m.2 g, ZHatOne.transition_proj]⟩)
    (fun i m => Subtype.ext (Mu.transition_self i.n_ne_zero _))
    (fun i j k _ _ m => Subtype.ext (Mu.transition_transition _ _ _))
  rw [ContH1.mk_eq_one_iff]
  let x : ZHatOne L Ω := ⟨fun i => (sf i).1, fun i j h => congrArg Subtype.val (hsf i j h)⟩
  refine ⟨x, fun g => ?_⟩
  apply Subtype.ext
  funext i
  have e1 : ((g • x / x : ZHatOne L Ω) : ∀ i, Mu i.n Ω) i = g • (sf i).1 / (sf i).1 := by
    rw [Subgroup.coe_div, Pi.div_apply, coe_smul_zHatOne D L g x i]
  rw [e1]
  exact (sf i).2 g

set_option linter.unusedSimpArgs false in
/-- **`H¹(Π_U, Ẑ(1))` is detected on the `μ_n`-components.** -/
theorem eq_of_map_proj (L : Type*) [Field L] (X Y : ContH1 (Pi D) (ZHatOne L Ω))
    (h : ∀ i : KummerIndex L, projH1 D L i X = projH1 D L i Y) : X = Y := by
  obtain ⟨c, rfl⟩ := ContH1.mk_surjective X
  obtain ⟨d, rfl⟩ := ContH1.mk_surjective Y
  rw [← div_eq_one, ← map_div]
  apply mk_eq_one_of_isMulCoboundary_proj D L
  intro i
  have hi := h i
  simp only [projH1, ContH1.map_mk, ContH1.mk_eq_mk_iff] at hi
  obtain ⟨m, hm⟩ := hi
  exact ⟨m, fun g => (hm g).trans (by
    simp only [ContH1.cocyclesMap_apply, ContH1.coe_div_apply, map_div, MonoidHom.id_apply])⟩

end Inj

/-! ### `s` on `G_k`, `μ_n` and `Ẑ(1)` -/

section Conj

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  {D : Pi1.Orbifold.GaloisData k t} [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]

/-- `μ_n(k̄) ≃* μ_n(Ω)`. -/
def muEquivKbar (n : ℕ) [NeZero n] : Mu n (kbar k Ω) ≃* Mu n Ω :=
  MulEquiv.ofBijective (muMap n (kbar k Ω) Ω)
    ⟨muMap_injective (k := k) (Ω := Ω) n, muMap_surjective (k := k) (Ω := Ω) n⟩

variable (s : kbar k Ω ≃+* kbar k Ω)

/-- `s` on `μ_n(k̄)`. -/
def muKbarConj (n : ℕ) : Mu n (kbar k Ω) ≃* Mu n (kbar k Ω) :=
  s.toMulEquiv.restrictRootsOfUnity n

lemma coe_muKbarConj (n : ℕ) (ζ : Mu n (kbar k Ω)) :
    ((Mu.val (muKbarConj s n ζ) : (kbar k Ω)ˣ) : kbar k Ω) =
      s ((Mu.val ζ : (kbar k Ω)ˣ) : kbar k Ω) := rfl

/-- **`s` on `μ_n(Ω)`** (through `μ_n(k̄) ≃ μ_n(Ω)`). -/
def kbarMuAut (n : ℕ) [NeZero n] : Mu n Ω ≃* Mu n Ω :=
  (muEquivKbar n).symm.trans ((muKbarConj s n).trans (muEquivKbar n))

lemma kbarMuAut_muMap (n : ℕ) [NeZero n] (ζ : Mu n (kbar k Ω)) :
    kbarMuAut s n (muMap n (kbar k Ω) Ω ζ) = muMap n (kbar k Ω) Ω (muKbarConj s n ζ) := by
  change muEquivKbar n (muKbarConj s n ((muEquivKbar n).symm (muEquivKbar n ζ))) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- The value of `kbarMuAut s n ζ` is `s` of the value of `ζ` (roots of unity lie in `k̄`). -/
lemma coe_kbarMuAut (n : ℕ) [NeZero n] (ζ : Mu n Ω) (h : ((Mu.val ζ : Ωˣ) : Ω) ∈ kbar k Ω) :
    ((Mu.val (kbarMuAut s n ζ) : Ωˣ) : Ω) = ((s ⟨_, h⟩ : kbar k Ω) : Ω) := by
  obtain ⟨ζ', rfl⟩ := muMap_surjective (k := k) (Ω := Ω) n ζ
  rw [kbarMuAut_muMap]
  rfl

lemma kbarMuAut_transition {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n) (ζ : Mu n Ω) :
    Mu.transition h (kbarMuAut s n ζ) = kbarMuAut s m (Mu.transition h ζ) := by
  obtain ⟨ζ', rfl⟩ := muMap_surjective (k := k) (Ω := Ω) n ζ
  rw [kbarMuAut_muMap, ← muMap_transition, ← muMap_transition, kbarMuAut_muMap]
  congr 1
  apply Mu.ext
  apply Units.ext
  simp only [Mu.val_transition, Units.val_pow_eq_pow_val, coe_muKbarConj, map_pow]

variable (L : Type*) [Field L]

/-- **`s` on `Ẑ(1) = lim μ_n(Ω)`** (levelwise `kbarMuAut`). -/
def zHatConj : ZHatOne L Ω ≃ₜ* ZHatOne L Ω where
  toFun z := ⟨fun i => kbarMuAut s i.n ((z : ∀ i, Mu i.n Ω) i), fun i j h =>
    (kbarMuAut_transition s h _).trans (congrArg (kbarMuAut s i.n) (z.2 i j h))⟩
  invFun z := ⟨fun i => (kbarMuAut s i.n).symm ((z : ∀ i, Mu i.n Ω) i), fun i j h => by
    apply (kbarMuAut s i.n).injective
    rw [← kbarMuAut_transition s h, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact z.2 i j h⟩
  left_inv z := Subtype.ext (funext fun i => by
    show (kbarMuAut s i.n).symm (kbarMuAut s i.n ((z : ∀ i, Mu i.n Ω) i)) =
      (z : ∀ i, Mu i.n Ω) i
    exact (kbarMuAut s i.n).symm_apply_apply _)
  right_inv z := Subtype.ext (funext fun i => by
    show kbarMuAut s i.n ((kbarMuAut s i.n).symm ((z : ∀ i, Mu i.n Ω) i)) =
      (z : ∀ i, Mu i.n Ω) i
    exact (kbarMuAut s i.n).apply_symm_apply _)
  map_mul' a b := Subtype.ext (funext fun i => by
    show kbarMuAut s i.n ((a : ∀ i, Mu i.n Ω) i * (b : ∀ i, Mu i.n Ω) i) =
      kbarMuAut s i.n ((a : ∀ i, Mu i.n Ω) i) * kbarMuAut s i.n ((b : ∀ i, Mu i.n Ω) i)
    exact map_mul (kbarMuAut s i.n) _ _)
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun i =>
    continuous_of_discreteTopology.comp ((continuous_apply i).comp continuous_subtype_val)) _
  continuous_invFun := Continuous.subtype_mk (continuous_pi fun i =>
    continuous_of_discreteTopology.comp ((continuous_apply i).comp continuous_subtype_val)) _

lemma zHatConj_apply (z : ZHatOne L Ω) (i : KummerIndex L) :
    ((zHatConj s L z : ZHatOne L Ω) : ∀ i, Mu i.n Ω) i = kbarMuAut s i.n ((z : ∀ i, Mu i.n Ω) i) :=
  rfl

variable {αX : Pi D ≃ₜ* Pi D} (hs : ∀ q z, s (piToGk D q z) = piToGk D (αX q) (s z))

include hs in
/-- **`kbarMuAut s` is `αX`-equivariant.** -/
lemma kbarMuAut_smul (n : ℕ) [NeZero n] (q : Pi D) (ζ : Mu n Ω) :
    kbarMuAut s n (q • ζ) = αX q • kbarMuAut s n ζ := by
  obtain ⟨ζ', rfl⟩ := muMap_surjective (k := k) (Ω := Ω) n ζ
  rw [← muMap_piToGk_smul D n q ζ', kbarMuAut_muMap, kbarMuAut_muMap,
    ← muMap_piToGk_smul D n (αX q)]
  congr 1
  apply Mu.ext
  apply Units.ext
  rw [coe_muKbarConj, Mu.val_smul_coe, Mu.val_smul_coe, coe_muKbarConj, hs]

include hs in
/-- **`zHatConj s` is `αX`-equivariant.** -/
lemma zHatConj_smul (q : Pi D) (z : ZHatOne L Ω) :
    zHatConj s L (q • z) = αX q • zHatConj s L z := by
  apply Subtype.ext
  funext i
  rw [coe_smul_zHatOne D L (αX q), zHatConj_apply, zHatConj_apply, coe_smul_zHatOne D L q,
    kbarMuAut_smul s hs]

variable (hsurj : Function.Surjective (piToGk D))

include hs hsurj in
lemma gkConj_algebraMap (g : Gk k Ω) (c : k) :
    s (g (s.symm (algebraMap k (kbar k Ω) c))) = algebraMap k (kbar k Ω) c := by
  obtain ⟨q, rfl⟩ := hsurj g
  rw [hs, RingEquiv.apply_symm_apply, AlgEquiv.commutes]

/-- `g ↦ s g s⁻¹` on `G_k`. -/
def gkConjHom : Gk k Ω →* Gk k Ω where
  toFun g := AlgEquiv.ofRingEquiv (f := (s.symm.trans g.toRingEquiv).trans s)
    (fun c => gkConj_algebraMap s hs hsurj g c)
  map_one' := AlgEquiv.ext fun z => s.apply_symm_apply z
  map_mul' g h := AlgEquiv.ext fun z => by
    change s (g (h (s.symm z))) = s (g (s.symm (s (h (s.symm z)))))
    rw [RingEquiv.symm_apply_apply]

lemma gkConjHom_apply (g : Gk k Ω) (z : kbar k Ω) :
    gkConjHom s hs hsurj g z = s (g (s.symm z)) := rfl

/-- **The automorphism `ψ = s (·) s⁻¹` of `G_k`** (bijective: `ψ(piToGk q) = piToGk (αX q)`). -/
def gkConj : Gk k Ω ≃* Gk k Ω :=
  MulEquiv.ofBijective (gkConjHom s hs hsurj)
    ⟨fun g h hgh => AlgEquiv.ext fun z => by
      have e := congrArg (fun f : Gk k Ω => f (s z)) hgh
      change s (g (s.symm (s z))) = s (h (s.symm (s z))) at e
      simp only [RingEquiv.symm_apply_apply] at e
      exact s.injective e,
    fun g' => by
      obtain ⟨q', rfl⟩ := hsurj g'
      refine ⟨piToGk D (αX.symm q'), AlgEquiv.ext fun z => ?_⟩
      change s (piToGk D (αX.symm q') (s.symm z)) = piToGk D q' z
      rw [hs, ContinuousMulEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]⟩

lemma gkConj_apply (g : Gk k Ω) (z : kbar k Ω) : gkConj s hs hsurj g z = s (g (s.symm z)) := rfl

/-- **`αX` lies over `gkConj`.** -/
lemma piToGk_gkConj (q : Pi D) : piToGk D (αX q) = gkConj s hs hsurj (piToGk D q) :=
  AlgEquiv.ext fun z => by
    rw [gkConj_apply, hs, RingEquiv.apply_symm_apply]

end Conj

/-! ### The Kummer classes of constants along `constH1Iso` -/

section Transport

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  {D : Pi1.Orbifold.GaloisData k t} [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]

set_option synthInstance.maxHeartbeats 400000 in
-- the actions of the Galois groups on units and roots of unity are found slowly
lemma smul_piRes_mu (K : IntermediateField k Ω) [FiniteDimensional k K] (n : ℕ) [NeZero n]
    (r : Pi (constExt K D)) (ζ : Mu n Ω) : r • ζ = piRes K D r • ζ := by
  induction r using QuotientGroup.induction_on with
  | H σ =>
    rw [piRes_mk]
    apply Mu.ext
    apply Units.ext
    exact (Mu.val_smul_coe (σ : Ω ≃ₐ[K₀ K t] Ω) ζ).trans
      (Mu.val_smul_coe ((hRes K D σ : D.H) : Ω ≃ₐ[K₀ k t] Ω) ζ).symm

set_option synthInstance.maxHeartbeats 400000 in
-- the actions of the Galois groups on units and roots of unity are found slowly
lemma coe_piToGk_piRes (K : IntermediateField k Ω) [FiniteDimensional k K]
    (σ : (constExt K D).H) (z : kbar k Ω) :
    ((piToGk D (piRes K D (σ : Pi (constExt K D))) z : kbar k Ω) : Ω) =
      (σ : Ω ≃ₐ[K₀ K t] Ω) (z : Ω) := by
  rw [piRes_mk, piToGk_mk]
  exact algebraMap_hToGk_apply D (hRes K D σ) z

set_option linter.unusedSimpArgs false in
set_option synthInstance.maxHeartbeats 400000 in
-- the actions of the Galois groups on units and roots of unity are found slowly
lemma coe_muMap_kummerFun (K : IntermediateField k Ω) [FiniteDimensional k K] (n : ℕ)
    [NeZero n] (β : (kbar K Ω)ˣ) (hβ : ∀ g : Gk K Ω, g • β ^ n = β ^ n)
    (σ : (constExt K D).H) :
    ((Mu.val (muMap n (kbar K Ω) Ω
        (kummerFun β hβ (piToGk (constExt K D) (σ : Pi (constExt K D))))) : Ωˣ) : Ω) =
      (σ : Ω ≃ₐ[K₀ K t] Ω) ((β : kbar K Ω) : Ω) / ((β : kbar K Ω) : Ω) := by
  simp only [val_muMap, Units.coe_map, MonoidHom.coe_coe, val_kummerFun,
    Units.val_div_eq_div_val, map_div₀, AlgEquiv.smul_units_def, piToGk_mk,
    algebraMap_hToGk_apply]
  rfl

variable (αX : Pi D ≃ₜ* Pi D) (s : kbar k Ω ≃+* kbar k Ω)
  (hs : ∀ q z, s (piToGk D q z) = piToGk D (αX q) (s z))
  (hsurj : Function.Surjective (piToGk D))

set_option linter.unusedSimpArgs false in
set_option synthInstance.maxHeartbeats 400000 in
-- the actions of the Galois groups on units and roots of unity are found slowly
/-- The levels of the coefficients of `constH1Iso` with `χ = zHatConj s`. -/
lemma proj_constCyclo (K : IntermediateField k Ω) [FiniteDimensional k K]
    [FiniteDimensional k (constField (gkConj s hs hsurj) K)]
    (x : ZHatOne (F (constExt K D)) Ω) (i : KummerIndex (F (constExt (constField
      (gkConj s hs hsurj) K) D))) :
    ZHatOne.proj i (constCyclo (gkConj s hs hsurj) (zHatConj s (F D)) K x) =
      kbarMuAut s i.n (ZHatOne.proj (idxCast (B := F (constExt K D)) i) x) := by
  simp only [ZHatOne.proj_apply, constCyclo, ContinuousMulEquiv.trans_apply,
    zHatResEquiv_apply, zHatResEquiv_symm_apply, zHatRes_apply, muMap_self, zHatConj_apply]
    <;> rfl

set_option synthInstance.maxHeartbeats 400000 in
-- the actions of the Galois groups on units and roots of unity are found slowly
include hs in
lemma kbarMuAut_constIso_symm_smul (K : IntermediateField k Ω) [FiniteDimensional k K]
    [FiniteDimensional k (constField (gkConj s hs hsurj) K)] (n : ℕ) [NeZero n]
    (g : Pi (constExt (constField (gkConj s hs hsurj) K) D)) (m : Mu n Ω) :
    (kbarMuAut s n).toMonoidHom
        ((constIso αX (gkConj s hs hsurj) (piToGk_gkConj s hs hsurj) hsurj
          K).symm.toMulEquiv.toMonoidHom g • m) = g • (kbarMuAut s n).toMonoidHom m := by
  change kbarMuAut s n ((constIso αX (gkConj s hs hsurj) (piToGk_gkConj s hs hsurj) hsurj
    K).symm g • m) = g • kbarMuAut s n m
  rw [smul_piRes_mu K n, kbarMuAut_smul s hs, smul_piRes_mu (constField (gkConj s hs hsurj) K) n g,
    ← piRes_constIso αX (gkConj s hs hsurj) (piToGk_gkConj s hs hsurj) hsurj K,
    ContinuousMulEquiv.apply_symm_apply]

set_option synthInstance.maxHeartbeats 400000 in
-- the actions of the Galois groups on units and roots of unity are found slowly
lemma piRes_constIso_symm_apply (K : IntermediateField k Ω) [FiniteDimensional k K]
    [FiniteDimensional k (constField (gkConj s hs hsurj) K)]
    (g : Pi (constExt (constField (gkConj s hs hsurj) K) D)) :
    αX (piRes K D
      ((constIso αX (gkConj s hs hsurj) (piToGk_gkConj s hs hsurj) hsurj K).symm g)) =
      piRes (constField (gkConj s hs hsurj) K) D g := by
  rw [← piRes_constIso αX (gkConj s hs hsurj) (piToGk_gkConj s hs hsurj) hsurj K,
    ContinuousMulEquiv.apply_symm_apply]

set_option synthInstance.maxHeartbeats 400000 in
-- the actions of the Galois groups on units and roots of unity are found slowly
/-- A root `z ∈ k̄` of `c ∈ K` as a unit of `K̄`. -/
def rootUnitK (K : IntermediateField k Ω) (z : (kbar k Ω)ˣ) : (kbar K Ω)ˣ :=
  Units.mk0 (⟨((z : kbar k Ω) : Ω), mem_kbarK ((z : kbar k Ω))⟩ : kbar K Ω) fun h0 =>
    z.ne_zero (Subtype.ext (congrArg Subtype.val h0 :))

set_option synthInstance.maxHeartbeats 400000 in
-- the actions of the Galois groups on units and roots of unity are found slowly
lemma rootUnitK_pow (K : IntermediateField k Ω) (n : ℕ) (z : (kbar k Ω)ˣ) (c : Kˣ)
    (hz : (((z : kbar k Ω) : Ω)) ^ n = algebraMap K Ω (c : K)) :
    rootUnitK K z ^ n = Units.map (algebraMap K (kbar K Ω) : K →* kbar K Ω) c := by
  apply Units.ext
  apply Subtype.ext
  simpa [rootUnitK] using hz

set_option synthInstance.maxHeartbeats 400000 in
-- the actions of the Galois groups on units and roots of unity are found slowly
/-- `κ_K(c) = [g ↦ g(z) / z]` for any root `z ∈ k̄` of `c` (class independent of the root). -/
lemma kummer_eq_rootUnitK (K : IntermediateField k Ω) [FiniteDimensional k K] (n : ℕ)
    [NeZero n] (z : (kbar k Ω)ˣ) (c : Kˣ)
    (hz : (((z : kbar k Ω) : Ω)) ^ n = algebraMap K Ω (c : K)) :
    kummer n K (kbar K Ω) c =
      ContH1.mk (kummerCocycle (rootUnitK K z) (smul_pow_of_pow_eq (rootUnitK_pow K n z c hz))) :=
  mk_kummerCocycle_eq _ _ _ _ ((kummerRoot_pow n K (kbar K Ω) c).trans
    (rootUnitK_pow K n z c hz).symm)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1600000 in
-- the coefficients of the base change are unified slowly
set_option synthInstance.maxHeartbeats 400000 in
-- the actions of `Π_{U_K}` on `μ_n` and `Ẑ(1)` are found slowly
/-- The `μ_n`-component of `constH1Iso` (with `χ = zHatConj s`) is `kbarMuAut s n` along `e⁻¹`. -/
lemma map_proj_constH1Iso (K : IntermediateField k Ω) [FiniteDimensional k K]
    [FiniteDimensional k (constField (gkConj s hs hsurj) K)]
    (X : ContH1 (Pi (constExt K D)) (ZHatOne (F (constExt K D)) Ω))
    (i : KummerIndex (F (constExt (constField (gkConj s hs hsurj) K) D))) :
    projH1 (constExt (constField (gkConj s hs hsurj) K) D) _ i
        (constH1Iso αX (gkConj s hs hsurj) (piToGk_gkConj s hs hsurj) hsurj (zHatConj s (F D))
          (zHatConj_smul s (F D) hs) K X) =
      ContH1.map
        (constIso αX (gkConj s hs hsurj) (piToGk_gkConj s hs hsurj) hsurj
          K).symm.toMulEquiv.toMonoidHom
        (constIso αX (gkConj s hs hsurj) (piToGk_gkConj s hs hsurj) hsurj K).symm.continuous
        (kbarMuAut s i.n).toMonoidHom continuous_of_discreteTopology
        (kbarMuAut_constIso_symm_smul αX s hs hsurj K i.n)
        (projH1 (constExt K D) _ (idxCast (B := F (constExt K D)) i) X) := by
  obtain ⟨w, rfl⟩ := ContH1.mk_surjective X
  simp only [projH1, constH1Iso, h1Congr_apply, ContH1.map_mk]
  congr 1
  apply Subtype.ext
  funext q
  exact proj_constCyclo αX s hs hsurj K _ i

set_option maxHeartbeats 1600000 in
-- the stages, their coefficients and the Kummer cocycles unify slowly
set_option synthInstance.maxHeartbeats 400000 in
-- the actions of `Π_{U_K}` on `μ_n` and `Ẑ(1)` are found slowly
/-- **`constH1Iso` on Kummer classes of constants**: with `ψ = s (·) s⁻¹` and `χ = s` on `Ẑ(1)`,
the isomorphism `H¹(Π_{U_K}, Ẑ(1)) ≃ H¹(Π_{U_{ψ(K)}}, Ẑ(1))` maps `κ_K(c)` to `κ_{ψ(K)}(s c)`. -/
theorem constH1Iso_kummerMapZHat_const (K : IntermediateField k Ω) [FiniteDimensional k K]
    [FiniteDimensional k (constField (gkConj s hs hsurj) K)] (c : Kˣ)
    (c' : (constField (gkConj s hs hsurj) K)ˣ)
    (hc : algebraMap (constField (gkConj s hs hsurj) K) Ω (c' : constField (gkConj s hs hsurj) K)
      = (s ⟨algebraMap K Ω (c : K), algebraMap_mem_kbar (c : K)⟩ : Ω)) :
    constH1Iso αX (gkConj s hs hsurj) (piToGk_gkConj s hs hsurj) hsurj (zHatConj s (F D))
        (zHatConj_smul s (F D) hs) K (kummerMapZHat (constExt K D) (constUnit _ c)) =
      kummerMapZHat (constExt (constField (gkConj s hs hsurj) K) D) (constUnit _ c') := by
  apply eq_of_map_proj (constExt (constField (gkConj s hs hsurj) K) D)
  intro i
  -- a root `z ∈ k̄` of `c`, and the root `s z` of `s c`
  have hc0 : (⟨algebraMap K Ω (c : K), algebraMap_mem_kbar (c : K)⟩ : kbar k Ω) ≠ 0 :=
    fun h0 => c.ne_zero ((map_eq_zero_iff _ (algebraMap K Ω).injective).1
      (congrArg Subtype.val h0 :))
  obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_pow_nat_eq
    (⟨algebraMap K Ω (c : K), algebraMap_mem_kbar (c : K)⟩ : kbar k Ω)
    (Nat.pos_of_ne_zero i.n_ne_zero)
  have hz0 : z₀ ≠ 0 := by
    rintro rfl
    exact hc0 (by rw [← hz₀, zero_pow i.n_ne_zero])
  let z : (kbar k Ω)ˣ := Units.mk0 z₀ hz0
  let z' : (kbar k Ω)ˣ := Units.mk0 (s z₀) ((map_ne_zero s).2 hz0)
  have hz : (((z : kbar k Ω) : Ω)) ^ i.n = algebraMap K Ω (c : K) := by
    simpa [z] using congrArg Subtype.val hz₀
  have hz' : (((z' : kbar k Ω) : Ω)) ^ i.n =
      algebraMap (constField (gkConj s hs hsurj) K) Ω (c' : constField (gkConj s hs hsurj) K) := by
    rw [hc]
    simpa [z'] using congrArg (fun x : kbar k Ω => ((s x : kbar k Ω) : Ω)) hz₀
  have h₁ : projH1 (constExt K D) _ (idxCast (B := F (constExt K D)) i)
      (kummerMapZHat (constExt K D) (constUnit _ c)) =
      kummerMap (constExt K D) i.n (constUnit _ c) :=
    projH1_kummerMapZHat _ _ _
  rw [map_proj_constH1Iso αX s hs hsurj K, h₁, projH1_kummerMapZHat,
    kummerMap_const (constExt K D) i.n c,
    kummerMap_const (constExt (constField (gkConj s hs hsurj) K) D) i.n c',
    kummer_eq_rootUnitK K i.n z c hz,
    kummer_eq_rootUnitK (constField (gkConj s hs hsurj) K) i.n z' c' hz']
  simp only [ContH1.map_mk]
  congr 1
  -- the explicit Kummer cocycles agree: `s(g z) / s z = αX(g) (s z) / s z`
  apply Subtype.ext
  funext q
  induction q using QuotientGroup.induction_on with
  | H σ₂ =>
    obtain ⟨σ₁, hσ₁⟩ : ∃ σ₁ : (constExt K D).H, (σ₁ : Pi (constExt K D)) =
        (constIso αX (gkConj s hs hsurj) (piToGk_gkConj s hs hsurj) hsurj K).symm
          (σ₂ : Pi (constExt (constField (gkConj s hs hsurj) K) D)) :=
      QuotientGroup.mk_surjective _
    apply Mu.ext
    apply Units.ext
    change ((Mu.val (kbarMuAut s i.n (muMap i.n (kbar K Ω) Ω (kummerFun (rootUnitK K z) _
        (piToGk (constExt K D)
          ((constIso αX (gkConj s hs hsurj) (piToGk_gkConj s hs hsurj) hsurj K).symm
            (σ₂ : Pi (constExt (constField (gkConj s hs hsurj) K) D))))))) : Ωˣ) : Ω) =
      ((Mu.val (muMap i.n (kbar (constField (gkConj s hs hsurj) K) Ω) Ω
        (kummerFun (rootUnitK (constField (gkConj s hs hsurj) K) z') _
          (piToGk (constExt (constField (gkConj s hs hsurj) K) D)
            (σ₂ : Pi (constExt (constField (gkConj s hs hsurj) K) D))))) : Ωˣ) : Ω)
    rw [← hσ₁, coe_muMap_kummerFun (constField (gkConj s hs hsurj) K) i.n _ _ σ₂]
    -- the value `σ₁(z) / z ∈ k̄`
    have hv : ((Mu.val (muMap i.n (kbar K Ω) Ω (kummerFun (rootUnitK K z)
        (smul_pow_of_pow_eq (rootUnitK_pow K i.n z c hz))
        (piToGk (constExt K D) (σ₁ : Pi (constExt K D))))) : Ωˣ) : Ω) =
        ((piToGk D (piRes K D (σ₁ : Pi (constExt K D))) (z : kbar k Ω) /
          (z : kbar k Ω) : kbar k Ω) : Ω) := by
      rw [coe_muMap_kummerFun K i.n _ _ σ₁, IntermediateField.coe_div, coe_piToGk_piRes K σ₁]
      rfl
    have hmem : ((Mu.val (muMap i.n (kbar K Ω) Ω (kummerFun (rootUnitK K z)
        (smul_pow_of_pow_eq (rootUnitK_pow K i.n z c hz))
        (piToGk (constExt K D) (σ₁ : Pi (constExt K D))))) : Ωˣ) : Ω) ∈ kbar k Ω := by
      rw [hv]
      exact SetLike.coe_mem _
    rw [coe_kbarMuAut s i.n _ hmem]
    have hv' : (⟨_, hmem⟩ : kbar k Ω) =
        piToGk D (piRes K D (σ₁ : Pi (constExt K D))) (z : kbar k Ω) / (z : kbar k Ω) :=
      Subtype.ext hv
    rw [hv', map_div₀, hs, hσ₁, piRes_constIso_symm_apply αX s hs hsurj K,
      IntermediateField.coe_div, coe_piToGk_piRes (constField (gkConj s hs hsurj) K) σ₂]
    rfl

end Transport

/-! ### The local debt's conclusion from `s` -/

section One

variable {k : Type u} [Field k] [CharZero k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [IsCurveOver k X] [IsIntegral X] {τ : X.functionField}
  {hτ : Transcendental k τ} [IsGalois (K₀ k (coordT τ)) (FFClosure X)] [CharZero (FFClosure X)]
  [IsAlgClosed (FFClosure X)]

set_option maxHeartbeats 1600000 in
-- the stages and their Kummer classes unify slowly (as in `nfConst_galois`)
set_option synthInstance.maxHeartbeats 400000 in
-- the actions of `Π_{U_K}` on `Ẑ(1)` are found slowly
/-- **Kummer compatibility of the canonical family from a field automorphism `s` of `k̄`**
compatible with `αX`: `ψ = s (·) s⁻¹`, `χ = s` on `Ẑ(1)`, and `σ = s` on `\bar{ℚ}`. -/
theorem kummerConstCompatConst_of_kbarConj [Fact (IsTorallyKummerFaithful k)]
    (N : NFModel (curveGaloisData k hτ))
    (αX : Pi (curveGaloisData k hτ) ≃ₜ* Pi (curveGaloisData k hτ))
    (s : kbar k (FFClosure X) ≃+* kbar k (FFClosure X))
    (hs : ∀ q z, s (piToGk (curveGaloisData k hτ) q z) =
      piToGk (curveGaloisData k hτ) (αX q) (s z)) :
    KummerConstCompatConst N
      (constStageMap αX (gkConj s hs piToGk_surjective_galois)
        (piToGk_gkConj s hs piToGk_surjective_galois) (zHatConj s _) (zHatConj_smul s _ hs))
      ((qbarKbarEquiv k (FFClosure X)).symm.trans
        ((ratClosureRestrict s).trans (qbarKbarEquiv k (FFClosure X)))) := by
  intro K _ c y u' hy hu'
  haveI := finiteDimensional_constField αX (gkConj s hs piToGk_surjective_galois)
    (piToGk_gkConj s hs piToGk_surjective_galois) piToGk_surjective_galois K
  let a : kbar k (FFClosure X) :=
    ⟨algebraMap K (FFClosure X) (c : K), algebraMap_mem_kbar (c : K)⟩
  have ha0 : a ≠ 0 := fun h0 => c.ne_zero
    ((map_eq_zero_iff _ (algebraMap K (FFClosure X)).injective).1 (congrArg Subtype.val h0 :))
  -- `s c ∈ ψ(K)`
  have hmem : ((s a : kbar k (FFClosure X)) : FFClosure X) ∈
      constField (gkConj s hs piToGk_surjective_galois) K := by
    refine ⟨s a, (IntermediateField.mem_fixedField_iff _ _).2 fun h hh => ?_, rfl⟩
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.1 hh
    change s (g (s.symm (s a))) = s a
    rw [RingEquiv.symm_apply_apply]
    exact congrArg s ((mem_gkFix_iff K g).1 hg (c : K))
  let c' : (constField (gkConj s hs piToGk_surjective_galois) K)ˣ :=
    Units.mk0 ⟨_, hmem⟩ fun h0 =>
      ha0 ((map_eq_zero_iff s s.injective).1 (Subtype.ext (congrArg Subtype.val h0 :)))
  have hu'c : ((u' : fnf N) : FFClosure X) =
      algebraMap (constField (gkConj s hs piToGk_surjective_galois) K) (FFClosure X) c' := by
    rw [hu']
    change ((s ((qbarKbarEquiv k (FFClosure X)).symm y) : kbar k (FFClosure X)) :
      FFClosure X) = ((s a : kbar k (FFClosure X)) : FFClosure X)
    exact congrArg (fun w : kbar k (FFClosure X) => ((s w : kbar k (FFClosure X)) : FFClosure X))
      (Subtype.ext hy)
  rw [kummerNF_eq_ofG_const N (constStage hτ (constField (gkConj s hs piToGk_surjective_galois) K))
    c' u' hu'c]
  exact (congrArg (ofG (constStage hτ (constField (gkConj s hs piToGk_surjective_galois) K)))
    (constH1Iso_kummerMapZHat_const αX s hs piToGk_surjective_galois K c c' rfl)).symm

/-- **The conclusion of the local debt `LocalConstKummer` from a field automorphism of `k̄`**
compatible with `αX`: the canonical family `constStageMap` (stage-conjugation property,
`constStageConjEquivariant_constStageMap`) and `σ = s|_{\bar{ℚ}}`
(`kummerConstCompatConst_of_kbarConj`). -/
theorem exists_constKummer_of_kbarConj [Fact (IsTorallyKummerFaithful k)]
    (N : NFModel (curveGaloisData k hτ))
    (αX : Pi (curveGaloisData k hτ) ≃ₜ* Pi (curveGaloisData k hτ))
    (s : kbar k (FFClosure X) ≃+* kbar k (FFClosure X))
    (hs : ∀ q z, s (piToGk (curveGaloisData k hτ) q z) =
      piToGk (curveGaloisData k hτ) (αX q) (s z)) :
    ∃ (H : ConstStageMaps hτ)
      (σ : algebraicClosure ℚ (FFClosure X) ≃+* algebraicClosure ℚ (FFClosure X)),
      ConstStageConjEquivariant hτ αX.toMulEquiv H ∧ KummerConstCompatConst N H σ :=
  ⟨constStageMap αX (gkConj s hs piToGk_surjective_galois)
      (piToGk_gkConj s hs piToGk_surjective_galois) (zHatConj s _) (zHatConj_smul s _ hs),
    (qbarKbarEquiv k (FFClosure X)).symm.trans
      ((ratClosureRestrict s).trans (qbarKbarEquiv k (FFClosure X))),
    constStageConjEquivariant_constStageMap αX _ _ _ _,
    kummerConstCompatConst_of_kbarConj N αX s hs⟩

end One

end Iut.Reconstruction.Thm19
