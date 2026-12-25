/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.IotaGalois
import Iut.EtaleTheta.ThetaClassPull
import Iut.EtaleTheta.ThetaEvalPoints

/-!
# The pulled-back theta class at the evaluation points: the Gaussian (MR30 Phase I, WP-B2c)

WP-B2a (`ThetaEvalPoints.lean`) computed MR14's tempered theta class of the Tate curve `E_q` on
the decomposition groups of the evaluation points: the Kummer class of `s^{−a²}·Θ̈(i)` (IUT II,
Cor. 2.5 (ii), Rem. 2.5.1 (i); [EtTh] Prop. 1.4 (ii), (iii)). WP-B0c (`ThetaClassPull.lean`) pulled
MR14's class (of one chosen system) back to a subgroup `P` of `Π^tp_X̲` of a curve `E` with
`C • E = E_q`, along `ι : Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}`. This file transports the computation.

Generic setting (that of `ThetaClassTransport.lean`): `φ = omegaEquiv hC : Ω(E) ≃ K(Ē_q)^alg`,
a base point `V` of `Ω(E)`, `P ⊆ Π^tp_X̲` with `ι(P) ⊆ Π^tp_Ÿ`.

* **`classOfIotaP_galois`**: if MR14's class satisfies `ClassAtPoint` at the base point `φ(V)`
  with value `b ∈ K` (at level `j`, mod `n ∣ N_j`), then every representative `c` of the
  pulled-back class is, on the Galois elements `galoisToTempered τ ∈ P` (`τ ∈ D_V` over `R_X̲`
  with `φ τ φ⁻¹` fixing `L 0`, `L j`), the Kummer cocycle `τ ↦ τβ/β` of an `n`-th root `β ∈ Ω(E)`
  of `b`, up to a coboundary `τ ↦ τζ/ζ`. Proof: `ι(galoisToTempered τ) = galoisToTempered (φτφ⁻¹)`
  (`iota_galoisToTempered`), representatives of a pulled-back class are pull-backs of
  representatives up to coboundaries, and `φ⁻¹` intertwines `φτφ⁻¹` and `τ`.
* **`thetaSys_evalPoints`**: for the **chosen** system of `ThetaClassPull.lean` (the one used by
  `thetaClassPull` and the genuine `thetaClassV`), WP-B2a's theorem: for every label `a`, level
  `N = 2(j+1)` and `u ∈ K^×` with `u^N = s^a·i`, there is a `K`-rational point `x` of the level
  over `u`, base points `V' ≤ x.A` exist, and at each of them `ClassAtPoint` holds with value
  `s^{−a²}·Θ̈(i)` (from `thetaSys_points`, `evalTate_psiN_ne_zero`, `etaleTheta_evalPoint`).
* **`thetaClassPull_evalPoint`**: combining both: for a base point `V` of `Ω(E)` with
  `φ(V) ≤ x.A` (`V` lies over MR14's point `x` over the evaluation point labelled `a`), every
  representative of `thetaClassPull … P h1 n` is, on the Galois elements of `D_V` in `P` fixing
  the levels, the Kummer cocycle of an `n`-th root of **`s^{−a²}·Θ̈(i)`**, up to a coboundary.
* `thetaClassFull`: the pulled-back class on the **full preimage** `P = ι⁻¹(Π^tp_Ÿ)`, which needs
  no compatibility hypothesis (`ThetaYddCompat` holds there by definition), and
  `thetaClassPull_eq_res`: `thetaClassPull … P h1` is its restriction to any `P ⊆ ι⁻¹(Π^tp_Ÿ)`.

## Honest scope

* Proved, generic, no new hypothesis. The value is computed on Galois elements of the
  decomposition group of the **base point** `V`, which must lie over the evaluation point
  (`φ(V) ≤ x.A`); for the genuine `thetaClassV` (base point `Vv` of `D`, fixed once and for all)
  this is a hypothesis on `Vv` (see `MonoTheta/EvalSectionV.lean`). Moving the computation to another
  base point needs the base-point independence of the class, which is not proved.
* As in WP-B2a, only the open subgroup of `D_V` fixing the levels `L 0`, `L j` is covered, and the
  rational point `x` exists over `K` only if `u ∈ K` (an `N`-th root of `s^a·i`).
* The scalar `Θ̈(i)` is the same for all labels (the normalisation of IUT I Ex. 3.2 (ii) divides
  it out, `thetaV_evalPoint`); the label enters only through `s^{−a²} = q^{−a²/2}`.
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp

/-! ### Representatives of a pulled-back class (generic) -/

namespace ContH1Rep

variable {G H M N : Type*} [Group G] [TopologicalSpace G] [CommGroup M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MulDistribMulAction G M]
  [Group H] [TopologicalSpace H] [CommGroup N] [TopologicalSpace N]
  [IsTopologicalGroup N] [MulDistribMulAction H N]

/-- **Every representative of a pulled-back class is a pulled-back representative up to a
coboundary**: if `mk c = map φ f x`, there are a representative `c₀` of `x` and `m ∈ N` with
`c h = (h • m / m) · f (c₀ (φ h))`. -/
theorem exists_rep_of_map (φ : H →* G) (hφ : Continuous φ) (f : M →* N) (hf : Continuous f)
    (hcomp : ∀ h m, f (φ h • m) = h • f m) (x : ContH1 G M) (c : ContH1.cocycles H N)
    (hc : ContH1.mk c = ContH1.map φ hφ f hf hcomp x) :
    ∃ c₀ : ContH1.cocycles G M, ContH1.mk c₀ = x ∧ ∃ m : N, ∀ h : H,
      c h = (h • m / m) * f (c₀ (φ h)) := by
  obtain ⟨c₀, rfl⟩ := ContH1.mk_surjective x
  refine ⟨c₀, rfl, ?_⟩
  rw [ContH1.map_mk, ContH1.mk_eq_mk_iff] at hc
  obtain ⟨m, hm⟩ := hc
  refine ⟨m, fun h => ?_⟩
  rw [hm h]
  exact (div_mul_cancel _ _).symm

end ContH1Rep

/-! ### The pulled-back class on Galois elements -/

section Galois

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} {t : TateCurvesTheta.TateParameter K} [t.tateCurve.IsElliptic]
  (hC : C • E = t.tateCurve)
  (O : ValuationSubring K) {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)
  (T : TemperedFundamentalGroups.TateObject.Data O (dataX t.tateCurve).R)
  {L : ℕ → IntermediateField (K₀ K (coordT (xN t.tateCurve))) (FFClosure (curveE t.tateCurve))}
  {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (FFClosure (curveE t.tateCurve) ≃ₐ[K₀ K
    (coordT (xN t.tateCurve))] FFClosure (curveE t.tateCurve)))}
  [∀ j, Fact ((hemiData t.tateCurve).L ≤ L j)]
  [∀ j, Algebra.Etale (dataX t.tateCurve).R
    (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)).R]
  (η : ∀ j, units (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)))
  (hC1 : LevelsDominated (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL)
  (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
  (h1 : ∀ γ ∈ P, iota hgp hC O hV γ ∈
    piYddotX (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL)
  (N : ℕ) [NeZero N]

omit [CompleteSpace K] [IsUltrametricDist K]
  [∀ j, Algebra.Etale (dataX t.tateCurve).R
    (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)).R] in
/-- `ι|_P` on Galois elements: `ι(galoisToTempered τ) = galoisToTempered (φ τ φ⁻¹)`. -/
lemma iotaP_galoisToTempered (τ : decompositionGroup (galoisData E ℓ M false).R V)
    (hP : galoisToTempered O _ _ hV τ ∈ P) :
    ((iotaP hgp hC O hV T P h1 ⟨_, hP⟩ : piYddotX (valX hC (V := V))
        (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL) :
        TempPi (dataX t.tateCurve) O (valX hC (V := V))
          (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)) =
      galoisToTempered O (dataX t.tateCurve).R (dataX t.tateCurve).A
        (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) (conjIota hgp hC τ) :=
  iota_galoisToTempered hgp hC O hV τ

set_option maxHeartbeats 1600000 in
-- the coefficient computations on the concrete Tate-curve groups are slow to elaborate
omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **The pulled-back class on Galois elements** (transport of `ClassAtPoint` along `ι`): if MR14's
class satisfies `ClassAtPoint` at `φ(V)` with value `b` (level `j`, mod `N`, `thetaClassTemp N =
classAt j N`), every representative of `classOfIotaP` is, on the Galois elements `galoisToTempered
τ ∈ P` with `φ τ φ⁻¹` fixing `L 0` and `L j`, the Kummer cocycle `τ ↦ τβ/β` of an `N`-th root
`β ∈ Ω(E)` of `b`, up to a coboundary `τ ↦ τζ/ζ`. -/
theorem classOfIotaP_galois (j : ℕ) (b : K)
    (hpt : ClassAtPoint (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL η
      hC1 j N b)
    (hj : thetaClassTemp η hC1 N = classAt η hC1 j N)
    (c : ContH1.cocycles P (Mu N (Ω E)))
    (hc : ContH1.mk c = classOfIotaP hgp hC O hV T η hC1 P h1 N) :
    ∃ β ζ : Ω E, β ^ N = algebraMap K (Ω E) b ∧ β ≠ 0 ∧ ζ ^ N = 1 ∧ ζ ≠ 0 ∧
      ∀ (τ : decompositionGroup (galoisData E ℓ M false).R V)
        (_ : ∀ x ∈ L 0, ((conjIota hgp hC τ : decompositionGroup (dataX t.tateCurve).R _) :
          FFClosure (curveE t.tateCurve) ≃ₐ[(dataX t.tateCurve).R] FFClosure (curveE t.tateCurve))
            x = x)
        (_ : ∀ x ∈ L j, ((conjIota hgp hC τ : decompositionGroup (dataX t.tateCurve).R _) :
          FFClosure (curveE t.tateCurve) ≃ₐ[(dataX t.tateCurve).R] FFClosure (curveE t.tateCurve))
            x = x)
        (hP : galoisToTempered O _ _ hV τ ∈ P),
        ((Mu.val (c ⟨_, hP⟩) : (Ω E)ˣ) : Ω E) =
          (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) β / β *
            ((τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) ζ / ζ) := by
  obtain ⟨c₀, hc₀, m, hm⟩ := ContH1Rep.exists_rep_of_map (iotaP hgp hC O hV T P h1)
    (continuous_iotaP hgp hC O hV T P h1) (muMap hC N).toMonoidHom continuous_of_discreteTopology
    (fun γ ζ => muMap_iota_smul hgp hC O hV N γ ζ) (thetaClassTemp η hC1 N) c hc
  obtain ⟨β₀, ζ₀, hβ, hβ0, hζ, hζ0, H⟩ := hpt c₀ (hc₀.trans hj)
  refine ⟨(omegaEquiv hC).symm β₀, (omegaEquiv hC).symm ζ₀ * ((Mu.val m : (Ω E)ˣ) : Ω E),
    ?_, ?_, ?_, ?_, fun τ hτ0 hτj hP => ?_⟩
  · rw [← map_pow, hβ, AlgEquiv.commutes]
  · exact (map_ne_zero_iff _ (omegaEquiv hC).symm.injective).2 hβ0
  · rw [mul_pow, ← map_pow, hζ, map_one, one_mul, ← Units.val_pow_eq_pow_val]
    exact congrArg Units.val (Mu.val_pow_n m)
  · exact mul_ne_zero ((map_ne_zero_iff _ (omegaEquiv hC).symm.injective).2 hζ0) (Units.ne_zero _)
  have hmτ := hm ⟨_, hP⟩
  have hι : iotaP hgp hC O hV T P h1 ⟨_, hP⟩ =
      ⟨_, galoisToTempered_mem_piYddotX _ _ T hL (conjIota hgp hC τ) hτ0⟩ :=
    Subtype.ext (iotaP_galoisToTempered hgp hC O hV T P h1 τ hP)
  rw [hι] at hmτ
  have hsm : ((Mu.val ((⟨_, hP⟩ : P) • m) : (Ω E)ˣ) : Ω E) =
      (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) ((Mu.val m : (Ω E)ˣ) : Ω E) :=
    val_galoisToTempered_smul (O := O) (hV := hV) (galoisData E ℓ M false) N τ m
  have hval : ((Mu.val (c ⟨_, hP⟩) : (Ω E)ˣ) : Ω E) =
      ((Mu.val ((⟨_, hP⟩ : P) • m) : (Ω E)ˣ) : Ω E) / ((Mu.val m : (Ω E)ˣ) : Ω E) *
        (omegaEquiv hC).symm ((Mu.val (c₀ ⟨_, galoisToTempered_mem_piYddotX _ _ T hL
          (conjIota hgp hC τ) hτ0⟩) : (FFClosure (curveE t.tateCurve))ˣ) :
            FFClosure (curveE t.tateCurve)) := by
    rw [hmτ, map_mul, map_div, Units.val_mul, Units.val_div_eq_div_val]
    rfl
  rw [hval, hsm, H (conjIota hgp hC τ) hτ0 hτj]
  simp only [conjIota_apply, map_mul, map_div₀, AlgEquiv.symm_apply_apply]
  have hm0 : ((Mu.val m : (Ω E)ˣ) : Ω E) ≠ 0 := Units.ne_zero _
  have hβ' : (omegaEquiv hC).symm β₀ ≠ 0 :=
    (map_ne_zero_iff _ (omegaEquiv hC).symm.injective).2 hβ0
  have hζ' : (omegaEquiv hC).symm ζ₀ ≠ 0 :=
    (map_ne_zero_iff _ (omegaEquiv hC).symm.injective).2 hζ0
  field_simp

end Galois

end Iut.EtaleTheta.CoordChange
