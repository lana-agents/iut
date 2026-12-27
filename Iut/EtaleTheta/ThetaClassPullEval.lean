/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.IotaGalois
import Iut.EtaleTheta.ThetaClassPull
import Iut.EtaleTheta.ThetaEvalPoints
import Iut.Util.SkipPremiseIndex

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
  `LiesOverEval … hu x` packages its first two conjuncts ("`x` lies over `u`": the coordinates of
  the cover `Ÿ'_{2N}` are integral at `x.A`, with residues their values at `u`).
* **`thetaClassPull_evalPoint`**: combining both: there is a rational point `x` of the level with
  `LiesOverEval … hu x` (a conjunct of the statement) such that for a base point `V` of `Ω(E)` with
  `φ(V) ≤ x.A` (`V` lies over `x`, hence over the evaluation point labelled `a`), every
  representative of `thetaClassPull … P h1 n` is, on the Galois elements of `D_V` in `P` fixing
  the levels, the Kummer cocycle of an `n`-th root of **`s^{−a²}·Θ̈(i)`**, up to a coboundary.
* `thetaClassFull`: the pulled-back class on the **full preimage** `P = ι⁻¹(Π^tp_Ÿ)`, which needs
  no compatibility hypothesis (the compatibility of `thetaClassPull` holds there by definition),
  and
  `thetaClassPull_eq_res`: `thetaClassPull … P h1` is its restriction to any `P ⊆ ι⁻¹(Π^tp_Ÿ)`.

## Honest scope

* Proved, generic, no new hypothesis. The value is computed on Galois elements of the
  decomposition group of the **base point** `V`, which must lie over the evaluation point
  (`φ(V) ≤ x.A`); for the genuine `thetaClassV` (base point `Vv` of `D`, fixed once and for all)
  this is a hypothesis on `Vv` (see `MonoTheta/EvalSectionV.lean`). Moving the computation to
  another base point needs the base-point independence of the class, which is not proved.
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

/-- **Pull-back along a restriction**: if `φ_P = φ_Q ∘ (P ⊆ Q)`, the pull-back along `φ_P` is the
restriction of the pull-back along `φ_Q`. -/
theorem map_eq_map_inclusion {P Q : Subgroup H} (hPQ : P ≤ Q) (φP : P →* G) (hφP : Continuous φP)
    (φQ : Q →* G) (hφQ : Continuous φQ) (h : ∀ γ, φP γ = φQ (Subgroup.inclusion hPQ γ))
    (f : M →* N) (hf : Continuous f) (hcompP : ∀ h m, f (φP h • m) = h • f m)
    (hcompQ : ∀ h m, f (φQ h • m) = h • f m) (x : ContH1 G M) :
    ContH1.map φP hφP f hf hcompP x =
      ContH1.map (Subgroup.inclusion hPQ) (continuous_subtype_val.subtype_mk _) (MonoidHom.id _)
        continuous_id (fun _ _ => rfl) (ContH1.map φQ hφQ f hf hcompQ x) := by
  induction x using ContH1.induction_on with
  | h c =>
    rw [ContH1.map_mk, ContH1.map_mk, ContH1.map_mk]
    congr 1
    ext γ
    simp only [ContH1.cocyclesMap_apply, MonoidHom.id_apply, h]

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

/-! ### The chosen system at the evaluation points -/

namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp

section Chosen

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {i : Kˣ} (hi : i ^ 2 = -1)

local notation "Ωq" => FFClosure (curveE t.tateCurve)

include hi in
/-- **`x` lies over `u`** (the first two conjuncts of `thetaSys_evalPoints`): the coordinates of
the cover `Ÿ'_{2N}` (`N = 2(j+1)`) are integral at the place `x.A` of the `K`-rational point `x`
of the level `L j`, and their residues are their values at `u`. For `u^N = s^a·i` this says that
`x` lies over the evaluation point labelled `a`. A definition; no property is asserted here. -/
def LiesOverEval (a : ℤ) (j : ℕ) (u : Kˣ) (hu : u ^ (2 * (j + 1)) = evalPoint s i a)
    (x : haveI := thetaSysL_fact h2 h12 hs O hO
      haveI := thetaSysL_etale h2 h12 hs O hO
      RatPoint (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
        (thetaSysL_open h2 h12 hs O hO j))) : Prop :=
  ∃ hmem : ∀ b : coverRingN t.tateCurve (2 * (2 * (j + 1))),
      mulByNEmb t.tateCurve (2 * (2 * (j + 1))) (algebraMap _ _ b) ∈ x.A,
    ∀ b : coverRingN t.tateCurve (2 * (2 * (j + 1))), residue x.A ⟨_, hmem b⟩ =
      algebraMap K (ResidueField x.A) (evalCover (2 * (2 * (j + 1)))
        (offOrbit_of_pow_eq_evalPoint two_ne_zero hs hi hu)
        (evalTate_psiN_ne_zero h2 h12 (even_two_mul _)
          (offOrbit_of_pow_eq_evalPoint two_ne_zero hs hi hu)
          (offOrbit_pow_two_mul_of_pow_eq_evalPoint two_ne_zero hs hi hu)) b)

set_option maxHeartbeats 2000000 in
-- destructuring `thetaSys_points` (concrete Tate-curve levels) is slow to unify
/-- **WP-B2a's theorem for the chosen theta system** (IUT II Cor. 2.5 (ii), Rem. 2.5.1 (i);
[EtTh] Prop. 1.4 (ii), (iii)): for every label `a`, level `N = 2(j+1)` and `K`-point `u` of `Ÿ'_N`
over the evaluation point `s^a·i` (`u^N = s^a·i`), there is a `K`-rational point `x` of the level
`L j` of the chosen system lying over `u` (residues = values at `u`), base points `V ≤ x.A` over
`O` exist, and at each of them, for `n ∣ N`, the class `classAt η j n` of the chosen system
satisfies `ClassAtPoint` with value **`s^{−a²}·Θ̈(i)`**. From `thetaSys_points` exactly as
`exists_thetaClassTemp_evalPoints` from `exists_thetaClassTemp_points`. -/
theorem thetaSys_evalPoints (a : ℤ) (j : ℕ) (u : Kˣ) (hu : u ^ (2 * (j + 1)) = evalPoint s i a) :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∃ (x : RatPoint (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
        (thetaSysL_open h2 h12 hs O hO j)))
      (hmem : ∀ b : coverRingN t.tateCurve (2 * (2 * (j + 1))),
        mulByNEmb t.tateCurve (2 * (2 * (j + 1))) (algebraMap _ _ b) ∈ x.A),
      (∀ b : coverRingN t.tateCurve (2 * (2 * (j + 1))), residue x.A ⟨_, hmem b⟩ =
        algebraMap K (ResidueField x.A) (evalCover (2 * (2 * (j + 1)))
          (offOrbit_of_pow_eq_evalPoint two_ne_zero hs hi hu)
          (evalTate_psiN_ne_zero h2 h12 (even_two_mul _)
            (offOrbit_of_pow_eq_evalPoint two_ne_zero hs hi hu)
            (offOrbit_pow_two_mul_of_pow_eq_evalPoint two_ne_zero hs hi hu)) b)) ∧
      (∃ V : ValuationSubring Ωq, V ≤ x.A ∧ V.comap (algebraMap K Ωq) = O) ∧
      ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O), V ≤ x.A →
      ∀ (n : ℕ) [NeZero n], n ∣ 2 * (j + 1) →
        ClassAtPoint V hV (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO)
          (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO V hV) j n
          ((s : K) ^ (-a ^ 2) * etaleTheta t i) := by
  have h2' : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨-, x, hmem, hres, hV, hcls⟩ := thetaSys_points h2 h12 hs O hO j u
    (offOrbit_of_pow_eq_evalPoint h2' hs hi hu)
    (evalTate_psiN_ne_zero h2 h12 (even_two_mul _) (offOrbit_of_pow_eq_evalPoint h2' hs hi hu)
      (offOrbit_pow_two_mul_of_pow_eq_evalPoint h2' hs hi hu))
  refine ⟨x, hmem, hres, hV, fun V hV' hVA n _ hn => ?_⟩
  have h := hcls V hV' hVA n hn
  rwa [hu, etaleTheta_evalPoint hs hi] at h

end Chosen

section PullEval

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {i : Kˣ} (hi : i ^ 2 = -1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **Base points of `Ω(E)` over a place of MR14's `Ω`**: for a valuation subring `W ⊆ K(Ē_q)^alg`
over `O`, `φ⁻¹(W)` is a base point of `Ω(E)` over `O` with `φ(φ⁻¹(W)) = W`. -/
lemma exists_valX_eq (W : ValuationSubring (FFClosure (curveE t.tateCurve)))
    (hW : W.comap (algebraMap K (FFClosure (curveE t.tateCurve))) = O) :
    ∃ (V : ValuationSubring (Ω E)) (_ : V.comap (algebraMap K (Ω E)) = O),
      valX hC (V := V) = W := by
  refine ⟨W.comap (omegaEquiv hC).toRingEquiv.toRingHom, ?_, ?_⟩
  · rw [← hW]
    ext c
    simp only [ValuationSubring.mem_comap]
    change (omegaEquiv hC) (algebraMap K (Ω E) c) ∈ W ↔ _
    rw [AlgEquiv.commutes]
  · ext x
    change (omegaEquiv hC) ((omegaEquiv hC).symm x) ∈ W ↔ x ∈ W
    rw [AlgEquiv.apply_symm_apply]

set_option maxHeartbeats 2000000 in
-- unifying the chosen system's data with the generic variables of `classOfIotaP_galois` is slow
include hi in
/-- **The pulled-back theta class at the evaluation points is the Gaussian** (the transport of
WP-B2a's theorem to `thetaClassPull`, the class used for the genuine `thetaClassV`): for every
label `a`, level `N = 2(j+1)` and `u ∈ K^×` with `u^N = s^a·i`, there is MR14's `K`-rational point
`x` of the level `L j` of the chosen system over `u` (`LiesOverEval … hu x`, the first conjunct;
places `W ≤ x.A` over `O` exist, the second) such that for every base point `V` of `Ω(E)`
**with `φ(V) ≤ x.A`** (such `V` exist: `exists_valX_eq`), every `P ⊆ Π^tp_X̲` with
`ι(P) ⊆ Π^tp_Ÿ` and every `n ∣ N`, every representative `c` of `thetaClassPull … P h1 n` is, on
the Galois elements `galoisToTempered τ ∈ P` (`τ ∈ D_V` with `φ τ φ⁻¹` fixing `L 0`, `L j`), the
Kummer cocycle `τ ↦ τβ/β` of an `n`-th root `β` of **`s^{−a²}·Θ̈(i)`**, up to a coboundary. -/
theorem thetaClassPull_evalPoint (a : ℤ) (j : ℕ) (u : Kˣ)
    (hu : u ^ (2 * (j + 1)) = evalPoint s i a) :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∃ (x : RatPoint (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
        (thetaSysL_open h2 h12 hs O hO j))),
      LiesOverEval h2 h12 hs hO hi a j u hu x ∧
      (∃ W : ValuationSubring (FFClosure (curveE t.tateCurve)), W ≤ x.A ∧
        W.comap (algebraMap K (FFClosure (curveE t.tateCurve))) = O) ∧
      ∀ (V : ValuationSubring (Ω E)) (hV : V.comap (algebraMap K (Ω E)) = O),
      valX hC (V := V) ≤ x.A →
      ∀ (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
        (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (n : ℕ) [NeZero n], n ∣ 2 * (j + 1) →
      ∀ (c : ContH1.cocycles P (Mu n (Ω E)))
        (_ : ContH1.mk c = thetaClassPull h2 h12 hs hO hgp hC hV P h1 n),
      ∃ β ζ : Ω E, β ^ n = algebraMap K (Ω E) ((s : K) ^ (-a ^ 2) * etaleTheta t i) ∧ β ≠ 0 ∧
        ζ ^ n = 1 ∧ ζ ≠ 0 ∧
        ∀ (τ : decompositionGroup (galoisData E ℓ M false).R V)
          (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
            decompositionGroup (dataX t.tateCurve).R _) : FFClosure (curveE t.tateCurve) ≃ₐ[
              (dataX t.tateCurve).R] FFClosure (curveE t.tateCurve)) x = x)
          (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO j, ((conjIota hgp hC τ :
            decompositionGroup (dataX t.tateCurve).R _) : FFClosure (curveE t.tateCurve) ≃ₐ[
              (dataX t.tateCurve).R] FFClosure (curveE t.tateCurve)) x = x)
          (hP : galoisToTempered O _ _ hV τ ∈ P),
          ((Mu.val (c ⟨_, hP⟩) : (Ω E)ˣ) : Ω E) =
            (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) β / β *
              ((τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) ζ / ζ) := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  obtain ⟨x, hmem, hres, hW, hcls⟩ := thetaSys_evalPoints h2 h12 hs hO hi a j u hu
  refine ⟨x, ⟨hmem, hres⟩, hW, fun V hV hVx P h1 n _ hn c hc => ?_⟩
  exact classOfIotaP_galois hgp hC O hV (tateDataX O hO hs h12) (thetaSysEta h2 h12 hs O hO)
    (thetaSysC1 h2 h12 hs O hO _ _) P h1 n j _ (hcls _ _ hVx n hn)
    (thetaClassTemp_eq (thetaSysC1 h2 h12 hs O hO _ _) (thetaSys_transitions h2 h12 hs O hO) n j
      hn) c hc

/-! ### The class on the full preimage `ι⁻¹(Π^tp_Ÿ)` -/

variable {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **`ι⁻¹(Π^tp_Ÿ)`**, the largest subgroup of `Π^tp_X̲` on which MR14's class (chosen system) can
be pulled back along `ι`. -/
def piYddPre : Subgroup (TempPi (galoisData E ℓ M false) O V hV) :=
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  (piYddotX (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)
    (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO)).comap (iota hgp hC O hV)

/-- The compatibility `ι(P) ⊆ Π^tp_Ÿ` of `thetaClassPull` holds for `P = ι⁻¹(Π^tp_Ÿ)` **by
definition**. -/
lemma thetaYddCompat_piYddPre :
    ThetaYddCompat h2 h12 hs hO hgp hC hV (piYddPre h2 h12 hs hO hgp hC hV) :=
  fun _ hγ => hγ

/-- **The compatibility hypothesis of `thetaClassPull` is the inclusion `P ⊆ ι⁻¹(Π^tp_Ÿ)`** (by
definition). -/
lemma thetaYddCompat_iff_le (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) :
    ThetaYddCompat h2 h12 hs hO hgp hC hV P ↔ P ≤ piYddPre h2 h12 hs hO hgp hC hV :=
  Iff.rfl

/-- **The pulled-back theta class on `ι⁻¹(Π^tp_Ÿ)`**: `thetaClassPull` on the full preimage. It
needs **no** compatibility hypothesis (`thetaYddCompat_piYddPre`). A construction; no property is
asserted here. -/
def thetaClassFull (N : ℕ) [NeZero N] :
    ContH1 (piYddPre h2 h12 hs hO hgp hC hV) (Mu N (Ω E)) :=
  thetaClassPull h2 h12 hs hO hgp hC hV _ (thetaYddCompat_piYddPre h2 h12 hs hO hgp hC hV) N

set_option maxHeartbeats 1000000 in
-- unifying the chosen system's data at the two subgroups is slow
/-- **`thetaClassPull … P h1` is the restriction of `thetaClassFull`** to `P ⊆ ι⁻¹(Π^tp_Ÿ)` (both
are pull-backs of the same class along `ι`; `ContH1Rep.map_eq_map_inclusion`). So
the compatibility hypothesis is needed only to restrict the hypothesis-free class `thetaClassFull`
to `P`. -/
theorem thetaClassPull_eq_res (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (N : ℕ) [NeZero N] :
    thetaClassPull h2 h12 hs hO hgp hC hV P h1 N =
      ContH1.map (Subgroup.inclusion (show P ≤ piYddPre h2 h12 hs hO hgp hC hV from h1))
        (continuous_subtype_val.subtype_mk _) (MonoidHom.id _) continuous_id (fun _ _ => rfl)
        (thetaClassFull h2 h12 hs hO hgp hC hV N) := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  exact ContH1Rep.map_eq_map_inclusion (show P ≤ piYddPre h2 h12 hs hO hgp hC hV from h1) _ _ _ _
    (fun _ => rfl) _ _ _ _ _

/-- **Galois elements fixing the level `L 0` lie in `ι⁻¹(Π^tp_Ÿ)`** (`iota_galoisToTempered` and
MR14's `galoisToTempered_mem_piYddotX`). -/
lemma galoisToTempered_mem_piYddPre (τ : decompositionGroup (galoisData E ℓ M false).R V)
    (hτ0 : ∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
      decompositionGroup (dataX t.tateCurve).R _) :
        FFClosure (curveE t.tateCurve) ≃ₐ[(dataX t.tateCurve).R]
          FFClosure (curveE t.tateCurve)) x = x) :
    galoisToTempered O _ _ hV τ ∈ piYddPre h2 h12 hs hO hgp hC hV := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  change iota hgp hC O hV (galoisToTempered O _ _ hV τ) ∈
    piYddotX (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)
      (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO)
  rw [iota_galoisToTempered]
  exact galoisToTempered_mem_piYddotX (valX hC (V := V))
    (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) (tateDataX O hO hs h12)
    (thetaSysL_open h2 h12 hs O hO) (conjIota hgp hC τ) hτ0

set_option maxHeartbeats 2000000 in
-- as for `thetaClassPull_evalPoint`
include hi in
/-- **`thetaClassFull` at the evaluation points is the Gaussian** (`thetaClassPull_evalPoint` for
`P = ι⁻¹(Π^tp_Ÿ)`, where membership of the Galois elements is proved,
`galoisToTempered_mem_piYddPre`): for every label `a`, level `N = 2(j+1)` and `u ∈ K^×` with
`u^N = s^a·i`, there is MR14's rational point `x` of the level `L j` over `u`
(`LiesOverEval … hu x`, the first conjunct) such that, at every base point `V` with
`φ(V) ≤ x.A`, every representative of `thetaClassFull … V n` (`n ∣ N`) is, on the Galois elements
of `D_V` whose conjugate fixes `L 0` and `L j`, the Kummer cocycle of an `n`-th root of
`s^{−a²}·Θ̈(i)`, up to a coboundary. No compatibility hypothesis. -/
theorem thetaClassFull_evalPoint (a : ℤ) (j : ℕ) (u : Kˣ)
    (hu : u ^ (2 * (j + 1)) = evalPoint s i a) :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∃ (x : RatPoint (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
        (thetaSysL_open h2 h12 hs O hO j))),
      LiesOverEval h2 h12 hs hO hi a j u hu x ∧
      (∃ W : ValuationSubring (FFClosure (curveE t.tateCurve)), W ≤ x.A ∧
        W.comap (algebraMap K (FFClosure (curveE t.tateCurve))) = O) ∧
      ∀ (V : ValuationSubring (Ω E)) (hV : V.comap (algebraMap K (Ω E)) = O),
      valX hC (V := V) ≤ x.A → ∀ (n : ℕ) [NeZero n], n ∣ 2 * (j + 1) →
      ∀ (c : ContH1.cocycles (piYddPre h2 h12 hs hO hgp hC hV) (Mu n (Ω E)))
        (_ : ContH1.mk c = thetaClassFull h2 h12 hs hO hgp hC hV n),
      ∃ β ζ : Ω E, β ^ n = algebraMap K (Ω E) ((s : K) ^ (-a ^ 2) * etaleTheta t i) ∧ β ≠ 0 ∧
        ζ ^ n = 1 ∧ ζ ≠ 0 ∧
        ∀ (τ : decompositionGroup (galoisData E ℓ M false).R V)
          (hτ0 : ∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
            decompositionGroup (dataX t.tateCurve).R _) : FFClosure (curveE t.tateCurve) ≃ₐ[
              (dataX t.tateCurve).R] FFClosure (curveE t.tateCurve)) x = x)
          (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO j, ((conjIota hgp hC τ :
            decompositionGroup (dataX t.tateCurve).R _) : FFClosure (curveE t.tateCurve) ≃ₐ[
              (dataX t.tateCurve).R] FFClosure (curveE t.tateCurve)) x = x),
          ((Mu.val (c ⟨_, galoisToTempered_mem_piYddPre h2 h12 hs hO hgp hC hV τ hτ0⟩) :
            (Ω E)ˣ) : Ω E) =
            (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) β / β *
              ((τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) ζ / ζ) := by
  obtain ⟨x, hx, hW, H⟩ := thetaClassPull_evalPoint h2 h12 hs hO hi hgp hC a j u hu
  refine ⟨x, hx, hW, fun V hV hVx n _ hn c hc => ?_⟩
  obtain ⟨β, ζ, hβ, hβ0, hζ, hζ0, H'⟩ := H V hV hVx _
    (thetaYddCompat_piYddPre h2 h12 hs hO hgp hC hV) n hn c hc
  exact ⟨β, ζ, hβ, hβ0, hζ, hζ0, fun τ hτ0 hτj => H' τ hτ0 hτj _⟩

end PullEval

end Iut.EtaleTheta.CoordChange

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
