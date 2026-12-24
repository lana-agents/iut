/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaKerTheta
import Iut.EtaleTheta.ThetaValues
import EllipticCurves.Torsion.NsmulOrder

/-!
# The tempered theta class at the evaluation points: the Gaussian (MR30 WP-B2a)

IUT II, Cor. 2.5(ii) ("Restriction of Étale Theta Functions to Subgraphs and Evaluation
Points") restricts the theta class to the decomposition groups `D_{t,μ−}` of the **evaluation
points**: the `μ−`-translates of the cusps labelled `t` (IUT II, Cor. 2.4(ii)(c); IUT I,
Ex. 4.4(i)). IUT II, Remark 2.5.1(i) then says (quoted from `references/iut2.txt`, l. 4219–4238):

> "for `j ∈ |F_l|`, the set `θ_j(Π_v▶̈)` consists of precisely the `μ_{2l}`-orbit of the "theta
> value" `q_v^{j²}` [cf. [IUTchI], Example 3.2, (iv); [EtTh], Proposition 1.4, (ii)]".

In the coordinate `Ü` of `Ÿ` ([EtTh] §1, `Theta.lean`), with `s² = q` and `i² = −1`, the cusp
labelled `a ∈ ℤ` is `Ü = s^a` (`Ü² = q^a`), and its `μ−`-translate is the point `Ü = s^a·i`
(`Ü² = −q^a`, the `2`-torsion point `−1` of `X` in the coordinate `U = Ü²`). This file proves,
for MR14's tempered étale theta class of the Tate curve `E_q` (`exists_thetaClassTemp`,
`ThetaTemperedClass.lean`), that **its restriction to the decomposition group of a rational
point lying over the evaluation point labelled `a` is the Kummer class of `s^{−a²}·Θ̈(i)`**
(`exists_thetaClassTemp_evalPoints`; "lying over" is part of the statement: the residues of the
point are the values at `u`, MR14's conjunct of `exists_thetaClassTemp_points`):
the label enters only through the Gaussian factor `s^{−a²} = q^{−a²/2}`, and only through `|a|`.

## What is proved, and from which inputs

* `evalTate_psiN_ne_zero`: at a Tate point `u` with `u^m ∉ q^ℤ` (`m` even), the division
  polynomial `ψ_m` does not vanish. Proof: `ψ_m(P) = 0 ⟺ m • P = 0` (`elliptic-curves`,
  `nsmul_eq_zero_iff_ψ_evalEval_eq_zero`; at `2`-torsion points the even case directly) and the
  Tate uniformization `K^× → E_q(K)` is a homomorphism with kernel `q^ℤ` (`tate-curves-theta`,
  `tatePointHom`, `tatePoint_eq_zero_iff`). This is what lets MR14's point theorem
  `exists_thetaClassTemp_points` (stated away from the zeros of `ψ_{2N}`) reach the evaluation
  points, which are `4N`-torsion but not `2N`-torsion on the level curve.
* `exists_thetaClassTemp_evalPoints`: the theorem above. Inputs: those of
  `exists_thetaClassTemp_points` (a complete non-archimedean `K` of characteristic `0` with
  `‖2‖ = 1`, a Tate parameter `q`, `s² = q`; C1 `LevelsDominated` is the binder `hC1`, proved
  for this system by `levelsDominated_tate`), plus `i ∈ K` with `i² = −1`, and, for the level
  `Ÿ'_{N}` (`N = 2(j+1)`) and the class mod `n ∣ N`, a `K`-rational point `u` of the level over
  the evaluation point (`u^N = s^a·i`).
  The rational point `x` of the conclusion lies over `u` (its residues are the values at `u`).
  The value is computed by [EtTh] Prop. 1.4(ii) (`etaleTheta_sqrtNeg_zpow`). No hypothesis is
  added; nothing is assumed beyond `exists_thetaClassTemp_points`.
* `thetaV_evalPoint`: with IUT's normalisation `Θ_v = Θ̈(i)/Θ̈` (IUT I, Ex. 3.2(ii)), the value
  at the evaluation point labelled `a` is `s^{a²}` (`thetaV_value`, restated for the labels).

## Honest scope (what this is *not*)

* The class is MR14's class on `Π^tp_Ÿ` of the **Tate curve `E_q` over `K`**, not yet the class
  of the genuine `Π_v` of initial Θ-data: transporting it to `Π_v` is WP-B0b (PR #55, open).
  The instantiation at `envD` / the genuine theta class is a **TODO after #55/#61**.
* The decomposition group is that of a `K`-rational point of the *finite level* `Ÿ'_N` and only
  its open subgroup `{σ ∈ D_V | σ fixes L 0, L j}` (the form of `ClassAtPoint`); IUT's `D_{t,μ−}`
  is the decomposition group of the point of the tempered covering `Ÿ` itself. If `K` has no
  `N`-th root of `s^a·i`, the statement at that level is vacuous over `K` and must be applied
  over a finite extension of `K` (a Tate curve with the same `q`).
* The group-theoretic reconstruction of the evaluation points from `Π_v` alone (IUT II,
  Prop. 2.2(i), Cor. 2.4, via [SemiAnbd] Thm. 6.8(iii), Cor. 3.11) is **not** formalised; here
  the points are given by their coordinates.
* The `l`-th root (`X̿_v`, the `μ_{2l}`-orbit of `q_v^{j²}` itself rather than of its `l`-th power)
  is not treated here; see `Iut/ThetaLink/GaussEval.lean` for the comparison with `gaussGen`.
-/

noncomputable section

namespace Iut.EtaleTheta

open CategoryTheory AlgebraicGeometry Polynomial Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TateParameter WeierstrassCurve.Affine
open TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

universe u

/-! ### Torsion and the division polynomials at Tate points -/

section Torsion

variable {K : Type*} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {t : TateParameter K}

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- `q^k ≠ −1` (`q` is not a root of unity, `2 ≠ 0`). -/
theorem zpow_q_ne_neg_one (h2 : (2 : K) ≠ 0) (k : ℤ) : (t.q : K) ^ k ≠ -1 := by
  intro hk
  have h2k : (t.q : K) ^ (2 * k) = 1 := by rw [mul_comm, zpow_mul, hk]; norm_num
  by_cases hk0 : k = 0
  · rw [hk0, zpow_zero] at hk
    exact h2 (by linear_combination hk)
  · exact t.zpow_ne_one (by omega) h2k

/-- **`ψ_m` does not vanish at a Tate point `u` with `u^m` off the orbit `q^ℤ`** (`m` even):
`ψ_m(P) = 0 ⟺ m • P = 0` (`nsmul_eq_zero_iff_ψ_evalEval_eq_zero`; at a `2`-torsion point every
even `ψ` vanishes and `2 • P = 0`), and `m • P(u) = P(u^m)` with `P(w) = 0 ⟺ w ∈ q^ℤ`
(`tatePointHom`, `tatePoint_eq_zero_iff`). -/
theorem evalTate_psiN_ne_zero [CharZero K] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0) {m : ℕ}
    (hm : Even m) {u : Kˣ} (hu : OffOrbit t u) (hum : OffOrbit t (u ^ m)) :
    evalTate t h12 hu (psiN t.tateCurve m) ≠ 0 := by
  classical
  have hmem : ∀ v : Kˣ, (∀ n : ℤ, (t.q : K) ^ n * (v : K) ≠ 1) →
      t.tateCurve.toAffine.Equation (t.X v) (t.Y v) := fun v hv => t.tatePoint_mem' h12 hv
  have tame : TameResidueChar K := ⟨h2, h12⟩
  haveI : t.tateCurve.toAffine.IsElliptic := t.tateCurve_isElliptic h12
  have h2' : (2 : K) ≠ 0 := two_ne_zero
  have hpow : t.tatePoint hmem tame (u ^ m) = m • t.tatePoint hmem tame u := by
    have := map_pow (t.tatePointHom hmem tame) u m
    rw [tatePointHom_apply, tatePointHom_apply] at this
    rw [← toAdd_ofAdd (t.tatePoint hmem tame (u ^ m)), this, toAdd_pow, toAdd_ofAdd]
  have hnot : u ∉ t.qpowers := fun h => (t.mem_qpowers_iff u).mp h |>.elim fun n hn => hu n hn
  have hnot' : u ^ m ∉ t.qpowers := fun h =>
    (t.mem_qpowers_iff _).mp h |>.elim fun n hn => hum n hn
  rw [t.tatePoint_of_notMem hmem tame hnot] at hpow
  set hns := WeierstrassCurve.Affine.equation_iff_nonsingular.mp
    (hmem u (t.qzpow_mul_ne_one_of_notMem hnot))
  intro h0
  have hψe : evalTate t h12 hu (psiN t.tateCurve m) =
      (t.tateCurve.ψ (m : ℤ)).evalEval (t.X u) (t.Y u) := evalTate_mkT hu _
  rw [hψe] at h0
  have hz : (m • Point.some (t.X u) (t.Y u) hns : t.tateCurve.toAffine.Point) = 0 := by
    by_cases ht : (t.tateCurve.ψ 2).evalEval (t.X u) (t.Y u) = 0
    · obtain ⟨k, rfl⟩ := hm
      have h2P : ((2 : ℕ) • Point.some (t.X u) (t.Y u) hns : t.tateCurve.toAffine.Point) = 0 :=
        nsmul_eq_zero_of_minimal_ψ_evalEval_eq_zero h2' hns (by norm_num)
          (by exact_mod_cast ht) (fun k hk1 hk2 => by
            have : k = 1 := by omega
            subst this
            simp)
      calc ((k + k) • Point.some (t.X u) (t.Y u) hns : t.tateCurve.toAffine.Point)
          = k • ((2 : ℕ) • Point.some (t.X u) (t.Y u) hns) := by rw [smul_smul, mul_two]
        _ = 0 := by rw [h2P, smul_zero]
    · exact (nsmul_eq_zero_iff_ψ_evalEval_eq_zero h2' hns ht m).2 h0
  rw [hz, t.tatePoint_eq_zero_iff hmem tame] at hpow
  exact hnot' hpow

end Torsion

/-! ### The evaluation points -/

section EvalPoints

variable {K : Type*} [NormedField K] {t : TateParameter K}

/-- **The evaluation point labelled `a`** in the coordinate `Ü` of `Ÿ`: the `μ−`-translate
`s^a·i` of the cusp `s^a` (IUT II, Cor. 2.4(ii)(c); IUT I, Ex. 4.4(i)), for `s² = q`,
`i² = −1`. -/
def evalPoint (s i : Kˣ) (a : ℤ) : Kˣ := s ^ a * i

/-- The evaluation point lies over the `2`-torsion point `U = −q^a` of `X` (`U = Ü²`). -/
theorem evalPoint_sq {s i : Kˣ} (hs : s ^ 2 = t.q) (hi : i ^ 2 = -1) (a : ℤ) :
    evalPoint s i a ^ 2 = -t.q ^ a := by
  rw [evalPoint, mul_pow, hi, ← zpow_natCast (s ^ a), ← zpow_mul, mul_comm a, zpow_mul,
    zpow_natCast, hs]
  simp

/-- **The value of `Θ̈` at the evaluation point labelled `a`** ([EtTh] Prop. 1.4(ii);
`etaleTheta_sqrtNeg_zpow`): `Θ̈(s^a·i) = s^{−a²}·Θ̈(i)`, the Gaussian. -/
theorem etaleTheta_evalPoint {s i : Kˣ} (hs : s ^ 2 = t.q) (hi : i ^ 2 = -1) (a : ℤ) :
    etaleTheta t (evalPoint s i a) = (s : K) ^ (-a ^ 2) * etaleTheta t i :=
  etaleTheta_sqrtNeg_zpow t hs hi a

/-- The value at the evaluation point depends only on `|a|` (IUT II, Cor. 2.5(ii): "the sets
`θ_t` … depend only on the label `|t| ∈ |F_l|`"; here before reduction mod `l`). -/
theorem etaleTheta_evalPoint_neg {s i : Kˣ} (hs : s ^ 2 = t.q) (hi : i ^ 2 = -1) (a : ℤ) :
    etaleTheta t (evalPoint s i (-a)) = etaleTheta t (evalPoint s i a) := by
  rw [etaleTheta_evalPoint hs hi, etaleTheta_evalPoint hs hi, neg_sq]

variable [CompleteSpace K] [IsUltrametricDist K]

/-- **The evaluation points are not cusps**: `Θ̈(s^a·i) ≠ 0` ([EtTh] Prop. 1.4(i): the zeros of
`Θ̈` are the cusps `Ü² ∈ q^ℤ`). -/
theorem etaleTheta_evalPoint_ne_zero (h2 : (2 : K) ≠ 0) {s i : Kˣ} (hs : s ^ 2 = t.q)
    (hi : i ^ 2 = -1) (a : ℤ) : etaleTheta t (evalPoint s i a) ≠ 0 := by
  rw [Ne, etaleTheta_eq_zero_iff]
  rintro ⟨k, hk⟩
  have h := congrArg Units.val (evalPoint_sq hs hi a)
  rw [Units.val_pow_eq_pow_val, hk, Units.val_neg, Units.val_zpow_eq_zpow_val] at h
  have : (t.q : K) ^ (k - a) = -1 := by
    rw [zpow_sub₀ (Units.ne_zero _), h, neg_div, div_self (zpow_ne_zero _ (Units.ne_zero _))]
  exact zpow_q_ne_neg_one h2 _ this

/-- **IUT's normalised theta function at the evaluation points** (IUT I, Ex. 3.2(ii), (iv)):
`Θ_v(s^a·i) = Θ̈(i)/Θ̈(s^a·i) = s^{a²}`. -/
theorem thetaV_evalPoint (h2 : (2 : K) ≠ 0) {s i : Kˣ} (hs : s ^ 2 = t.q) (hi : i ^ 2 = -1)
    (a : ℤ) : thetaV t i (evalPoint s i a) = (s : K) ^ (a ^ 2) :=
  thetaV_value t hs hi (by simpa [evalPoint] using etaleTheta_evalPoint_ne_zero h2 hs hi 0) a

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- A point `u` of the level `Ÿ'_N` over the evaluation point (`u^N = s^a·i`) is off the orbit
`q^ℤ`. -/
theorem offOrbit_of_pow_eq_evalPoint (h2 : (2 : K) ≠ 0) {s i : Kˣ} (hs : s ^ 2 = t.q)
    (hi : i ^ 2 = -1) {a : ℤ} {N : ℕ} {u : Kˣ} (hu : u ^ N = evalPoint s i a) :
    OffOrbit t u := by
  intro n hn
  have hu' : (u : K) = (t.q : K) ^ (-n) := by
    rw [zpow_neg]; exact eq_inv_of_mul_eq_one_right hn
  have h := congrArg (fun w : Kˣ => ((w ^ 2 : Kˣ) : K)) hu
  rw [evalPoint_sq hs hi, ← pow_mul, Units.val_pow_eq_pow_val, hu', Units.val_neg,
    Units.val_zpow_eq_zpow_val, ← zpow_natCast, ← zpow_mul] at h
  have : (t.q : K) ^ (-n * ((N * 2 : ℕ) : ℤ) - a) = -1 := by
    rw [zpow_sub₀ (Units.ne_zero _), h, neg_div, div_self (zpow_ne_zero _ (Units.ne_zero _))]
  exact zpow_q_ne_neg_one h2 _ this

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- The image `u^{2N}` of such a point is off the orbit `q^ℤ` (it is `−q^a`). -/
theorem offOrbit_pow_two_mul_of_pow_eq_evalPoint (h2 : (2 : K) ≠ 0) {s i : Kˣ}
    (hs : s ^ 2 = t.q) (hi : i ^ 2 = -1) {a : ℤ} {N : ℕ} {u : Kˣ}
    (hu : u ^ N = evalPoint s i a) : OffOrbit t (u ^ (2 * N)) := by
  intro n hn
  rw [mul_comm 2 N, pow_mul, hu, evalPoint_sq hs hi, Units.val_neg, Units.val_zpow_eq_zpow_val,
    mul_neg, ← zpow_add₀ (Units.ne_zero _)] at hn
  exact zpow_q_ne_neg_one h2 (n + a) (by linear_combination -hn)

end EvalPoints

/-! ### The tempered theta class at the evaluation points -/

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K}

local notation "Ω" => FFClosure (curveE t.tateCurve)
local notation "τ" => coordT (xN t.tateCurve)

section Main

variable [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0) {s : Kˣ}
  (hs : s ^ 2 = t.q) (O : ValuationSubring K) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {i : Kˣ} (hi : i ^ 2 = -1)

/-- **The tempered theta class at the evaluation points is the Gaussian** (a `Prop` def used only
as a conclusion, like `ClassAtPoint`; the statement of `exists_thetaClassTemp_evalPoints`): there
is a system as in `exists_thetaClassTemp`, with C1 (`LevelsDominated`) for it, such that
`Θ̈(i) ≠ 0` and, for every label `a ∈ ℤ`, every level `N = 2(j+1)` and every `u ∈ K^×` with
`u^N = s^a·i` (a `K`-point of `Ÿ'_N` over the evaluation point labelled `a`), there is a
`K`-rational point `x` of the level **lying over `u`**: the functions `b` on the level `L_{2N}` of
`[2N]` lie in the valuation ring `x.A` and their residues are their values `evalCover b` at `u`
(MR14's conjunct of `exists_thetaClassTemp_points`). It has a base point `V ≤ x.A` over `O`, and
for every such base point and every `n ∣ N` the class mod `n` restricted to the decomposition group
of `x` is the Kummer class of `s^{−a²}·Θ̈(i)`. -/
def ThetaClassAtEvalPoints : Prop :=
  ∃ (L : ℕ → IntermediateField (K₀ K τ) Ω)
    (hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ω ≃ₐ[K₀ K τ] Ω)))
    (_ : ∀ j, Fact ((hemiData t.tateCurve).L ≤ L j))
    (_ : ∀ j, Algebra.Etale (DX t).R (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)).R)
    (η : ∀ j, units (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)))
    (hC1 : ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O),
      LevelsDominated V hV (tateDataX O hO hs h12) hL),
    ThetaTransitions (transcendental_tau t.tateCurve) hL η ∧
    (∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O),
      ThetaClassCompatible (ht := transcendental_tau t.tateCurve)
        (LX := (hemiData t.tateCurve).L) (hLX := hemiL_open t) V hV (tateDataX O hO hs h12) η) ∧
    etaleTheta t i ≠ 0 ∧
    ∀ (a : ℤ) (j : ℕ) (u : Kˣ) (hu : u ^ (2 * (j + 1)) = evalPoint s i a),
      ∃ (x : RatPoint (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)))
        (hmem : ∀ b : coverRingN t.tateCurve (2 * (2 * (j + 1))),
          mulByNEmb t.tateCurve (2 * (2 * (j + 1))) (algebraMap _ _ b) ∈ x.A),
        (∀ b : coverRingN t.tateCurve (2 * (2 * (j + 1))), residue x.A ⟨_, hmem b⟩ =
          algebraMap K (ResidueField x.A) (evalCover (2 * (2 * (j + 1)))
            (offOrbit_of_pow_eq_evalPoint two_ne_zero hs hi hu)
            (evalTate_psiN_ne_zero h2 h12 (even_two_mul _)
              (offOrbit_of_pow_eq_evalPoint two_ne_zero hs hi hu)
              (offOrbit_pow_two_mul_of_pow_eq_evalPoint two_ne_zero hs hi hu)) b)) ∧
        (∃ V : ValuationSubring Ω, V ≤ x.A ∧ V.comap (algebraMap K Ω) = O) ∧
        ∀ (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O), V ≤ x.A →
        ∀ (n : ℕ) [NeZero n], n ∣ 2 * (j + 1) →
          ClassAtPoint V hV (tateDataX O hO hs h12) hL η (hC1 V hV) j n
            ((s : K) ^ (-a ^ 2) * etaleTheta t i)

set_option maxHeartbeats 2000000 in
-- destructuring `exists_thetaClassTemp_points` (concrete Tate-curve levels) is slow to unify
/-- **The tempered étale theta class at the evaluation points is the Gaussian** (IUT II,
Cor. 2.5(ii) with Remark 2.5.1(i), for MR14's class of the Tate curve; [EtTh] Prop. 1.4(ii),
(iii)): `ThetaClassAtEvalPoints`. For the system of `exists_thetaClassTemp`, every label `a`,
every level `N = 2(j+1)` and every `K`-point `u` of `Ÿ'_N` over the evaluation point `s^a·i`,
MR14's rational point `x` lies over `u` (residues = values at `u`), and the class mod `n ∣ N`
restricted to the decomposition group of `x` is the Kummer class of `s^{−a²}·Θ̈(i)`.

The label enters only through the Gaussian factor `s^{−a²} = q^{−a²/2}`; the factor `Θ̈(i)`
(`≠ 0`) is the same for all labels and levels (the scalar-multiple indeterminacy of the theta
class, [EtTh] Prop. 1.3, fixed in IUT by the normalisation at the label `0`). C1
(`LevelsDominated`) is the binder `hC1`, proved for this system (`levelsDominated_tate`). -/
theorem exists_thetaClassTemp_evalPoints : ThetaClassAtEvalPoints h2 h12 hs O hO hi := by
  have h2' : (2 : K) ≠ 0 := two_ne_zero
  obtain ⟨L, hL, hX, het, η, hC1, htr, hcomp, hpts⟩ := exists_thetaClassTemp_points h2 h12 hs O hO
  refine ⟨L, hL, hX, het, η, hC1, htr, hcomp,
    by simpa [evalPoint] using etaleTheta_evalPoint_ne_zero h2' hs hi 0, fun a j u hu => ?_⟩
  obtain ⟨-, x, hmem, hres, hV, hcls⟩ := hpts j u (offOrbit_of_pow_eq_evalPoint h2' hs hi hu)
    (evalTate_psiN_ne_zero h2 h12 (even_two_mul _) (offOrbit_of_pow_eq_evalPoint h2' hs hi hu)
      (offOrbit_pow_two_mul_of_pow_eq_evalPoint h2' hs hi hu))
  refine ⟨x, hmem, hres, hV, fun V hV' hVA n _ hn => ?_⟩
  have h := hcls V hV' hVA n hn
  rwa [hu, etaleTheta_evalPoint hs hi] at h

end Main

end Iut.EtaleTheta
