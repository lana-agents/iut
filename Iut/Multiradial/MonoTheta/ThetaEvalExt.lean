/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaExtPointsSys
import Iut.Multiradial.MonoTheta.ThetaEvalAdapted
import Iut.Util.SkipPremiseIndex

/-!
# Moved evaluation elements over places with finite residue field (MR30 Phase I, WP-PSI5, generic)

WP-PSI3/WP-PSI4 (`ThetaEvalMove.lean`, `ThetaEvalAdapted.lean`) compute the theta class of
`Π^tp_X̲` at moved evaluation elements over MR14's **`K`-rational** points `x` of the levels.
Their inputs `u, u₀ ∈ K^×` (`u^{2(j+1)} = s^a·i`, `u₀^{2(j+1)} = i`) need `ζ₈ ∈ K`. This file
redoes the chain for an arbitrary **place** `A` of `Ω = K(E_q)^alg` containing `K` on which the
class of the chosen system has a prescribed Kummer value (`PlaceClass`) and whose residue field
on the cover `L_{4(j+1)}` is finite over `K` (`FinResidues`). Such places exist over every
`K'`-point of the levels, `K'/K` finite (`thetaSys_evalPlaces`, `ThetaExtPointsSys.lean`). All
statements are **proved**; the hypotheses are those of WP-PSI4 (`hiso`, `hd`, `hP`) only.

* `thetaClassFull_evalPl` (`classOfIotaP_galois` at `A`), `MovedEvalAtPl` (the definition
  `MovedEvalAt` with `φ(V') ≤ A` for a place `A`; `MovedEvalAt … x` is `MovedEvalAtPl … x.A`
  by definition), `thetaClassPull_movedEvalPl`: the value of
  the theta class at moved evaluation elements over `A` is `σ(β)/β`, `β^{j+1} = b`;
* **`thetaClassPull_movedEvalPl_div`**: labels with values `g·b₀` and `b₀` give
  `θ(γ) = σ(β)/β·θ(γ₀)`, `β^{j+1} = g`;
* **`exists_decomp_tauPl`**, `exists_movedEvalAtPl`, `exists_movedEvalAtPl_pair`: every `σ` in an
  open subgroup `Fix(T)` of `G_K` is the image of moved evaluation elements over `A` (and `A₀`)
  — `DecompLift.exists_decomp_lift_of_span` with `finite_span_residues_of_fin` (the residues of
  the level lie in a subfield finite over `K`) replacing the rationality of the point;
* **`thetaGaussRecoveredPl_holds`**: the conclusion of WP-PSI4's `ThetaGaussRecoveredG` for two
  such places.

**Inputs actually used.** A place `A` enters only through `A` itself, `K ⊆ A`, `PlaceClass` and
`FinResidues`; nothing else about the point it lies over is used.
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.Multiradial.MonoTheta

attribute [local instance low] Classical.propDecidable

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.CoordChange

section Pl

open Anabelian Anabelian.Genuine CurvesJacobian Reconstruction.HemiGenuine

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)
  {V' : ValuationSubring (Ω E)} (hV' : V'.comap (algebraMap K (Ω E)) = O)

local notation "Ωq" => FFClosure (curveE t.tateCurve)
local notation "τq" => coordT (xN t.tateCurve)

/-- **The class of the chosen system at the place `A` is the Kummer class of `b`** (a
definition, a statement): at every base point `V ≤ A` over `O` and every `n ∣ 2(j+1)`, MR14's
`ClassAtPoint` with value `b`. (`thetaSys_evalPlaces` proves it over `K'`-points of the
evaluation points with `b = s^{−a²}·Θ̈(i)`.) -/
def PlaceClass (j : ℕ) (A : ValuationSubring Ωq) (b : K) : Prop :=
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  ∀ (W : ValuationSubring Ωq) (hW : W.comap (algebraMap K Ωq) = O), W ≤ A →
  ∀ (n : ℕ) [NeZero n], n ∣ 2 * (j + 1) →
    ClassAtPoint W hW (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO)
      (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO W hW) j n b

set_option maxHeartbeats 2000000 in
-- unifying the chosen system's data with the generic variables of `classOfIotaP_galois` is slow
/-- **The hypothesis-free class at a place** (proved; as `thetaClassFull_evalPoint`, for any place
`A` with `PlaceClass`): at every base point `V` of `Ω(E)` with `φ(V) ≤ A` and `n ∣ 2(j+1)`, every
representative of `thetaClassFull … n` is, on `τ ∈ D_V` whose conjugate fixes `L 0`, `L j`, the
Kummer cocycle of an `n`-th root of `b` up to a coboundary. -/
theorem thetaClassFull_evalPl (j : ℕ) (A : ValuationSubring Ωq) (b : K)
    (hA : PlaceClass h2 h12 hs hO j A b)
    (hVA : valX hC (V := V) ≤ A) (n : ℕ) [NeZero n] (hn : n ∣ 2 * (j + 1))
    (c : ContH1.cocycles (piYddPre h2 h12 hs hO hgp hC hV) (Mu n (Ω E)))
    (hc : ContH1.mk c = thetaClassFull h2 h12 hs hO hgp hC hV n) :
    ∃ β ζ : Ω E, β ^ n = algebraMap K (Ω E) b ∧ β ≠ 0 ∧ ζ ^ n = 1 ∧ ζ ≠ 0 ∧
      ∀ (τ : decompositionGroup (galoisData E ℓ M false).R V)
        (hτ0 : ∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
          decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x)
        (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO j, ((conjIota hgp hC τ :
          decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x),
        ((Mu.val (c ⟨_, galoisToTempered_mem_piYddPre h2 h12 hs hO hgp hC hV τ hτ0⟩) :
          (Ω E)ˣ) : Ω E) =
          (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) β / β *
            ((τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) ζ / ζ) := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  obtain ⟨β, ζ, hβ, hβ0, hζ, hζ0, H⟩ := classOfIotaP_galois hgp hC O hV (tateDataX O hO hs h12)
    (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO _ _) _
    (thetaYddCompat_piYddPre h2 h12 hs hO hgp hC hV) n j b (hA _ _ hVA n hn)
    (thetaClassTemp_eq (thetaSysC1 h2 h12 hs O hO _ _) (thetaSys_transitions h2 h12 hs O hO) n j
      hn) c hc
  exact ⟨β, ζ, hβ, hβ0, hζ, hζ0, fun τ hτ0 hτj => H τ hτ0 hτj _⟩

/-- **`γ` is a Galois element at a base point over the place `A`, moved to `V`** (a
definition; `MovedEvalAt` with `φ(V') ≤ A` for an arbitrary place `A` in place of `x.A`, so
`MovedEvalAt … j x γ` is `MovedEvalAtPl … j x.A γ` by definition). -/
def MovedEvalAtPl (j : ℕ) (A : ValuationSubring Ωq)
    (γ : TempPi (galoisData E ℓ M false) O V hV) : Prop :=
  ∃ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O)
    (_ : valX hC (V := V') ≤ A)
    (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V
      hV ≅ tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
    (ê : (galoisData E ℓ M false).H)
    (_ : (ê : Pi (galoisData E ℓ M false)) =
      transportPi (galoisData E ℓ M false) O V hV V' hV' ηF)
    (_ : ∀ y : Ω E, y ^ (j + 1) = 1 → (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) y = y)
    (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO j,
      galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) x = x)
    (_ : galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)
        (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) (rootJ h2 h12 hs hO j) = rootJ h2 h12 hs hO j)
    (τ : decompositionGroup (galoisData E ℓ M false).R V')
    (_ : ∀ y : Ω E, y ^ (j + 1) = 1 → (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y)
    (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
      decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x)
    (_ : ∀ x ∈ thetaSysL h2 h12 hs O hO j, ((conjIota hgp hC τ :
      decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x),
    γ = (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ)

/-- A moved evaluation element acts trivially on `μ_{j+1}` (`moved_smul_mu`). -/
theorem MovedEvalAtPl.smul_mu {j : ℕ} {A : ValuationSubring Ωq}
    {γ : TempPi (galoisData E ℓ M false) O V hV}
    (hγ : MovedEvalAtPl h2 h12 hs hO hgp hC hV j A γ) (z : Mu (j + 1) (Ω E)) : γ • z = z := by
  obtain ⟨V', hV', -, ηF, ê, hê, hêμ, -, -, τ, hτμ, -, -, rfl⟩ := hγ
  exact moved_smul_mu hV hV' (j + 1) ηF ê hê hêμ τ hτμ z

set_option maxHeartbeats 4000000 in
-- as for `thetaClassPull_movedEval`
include h2 in
/-- **The theta class at moved evaluation elements over a place** (proved; as
`thetaClassPull_movedEval` for any place `A` with `PlaceClass … b`, `b ∈ K`): for every `γ` with
`MovedEvalAtPl … A γ` in `P` (`ThetaYddCompat`), the value of the theta class mod `j + 1` at `γ`
is `σ(β)/β`, `σ = augT γ ∈ G_K`, for every `(j+1)`-th root `β ∈ k̄` of `b`. -/
theorem thetaClassPull_movedEvalPl (j : ℕ) (A : ValuationSubring Ωq) (b : K)
    (hA : PlaceClass h2 h12 hs hO j A b)
    (γ : TempPi (galoisData E ℓ M false) O V hV)
    (hγ : MovedEvalAtPl h2 h12 hs hO hgp hC hV j A γ)
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (hP : γ ∈ P)
    (β : kbar K (Ω E)) (hβ : (β : Ω E) ^ (j + 1) = algebraMap K (Ω E) b) (hβ0 : (β : Ω E) ≠ 0) :
    ((Mu.val (ContH1.evalTriv (⟨γ, hP⟩ : P) (MovedEvalAtPl.smul_mu h2 h12 hs hO hgp hC hV hγ)
      (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) =
      ((augT (galoisData E ℓ M false) O V hV γ β : kbar K (Ω E)) : Ω E) / β := by
  obtain ⟨V', hV', hle, ηF, ê, hê, hêμ, hêL, hêr, τ, hτμ, hτ0, hτj, rfl⟩ := hγ
  have hτval : ((Mu.val (ContH1.evalTriv ⟨_, hP⟩ (moved_smul_mu hV hV' (j + 1) ηF ê hê hêμ τ hτμ)
      (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) =
      (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) β / β := by
    rw [evalTriv_thetaClassPull_moved h2 h12 hs hO hgp hC hV hV' (j + 1) ηF ê hê hêμ hêL hêr τ
      hτμ hτ0 hτj P h1 hP]
    obtain ⟨c, hc⟩ := ContH1.mk_surjective (thetaClassFull h2 h12 hs hO hgp hC hV' (j + 1))
    obtain ⟨β₀, ζ, hβ₀, hβ₀0, hζ, hζ0, Hc⟩ := thetaClassFull_evalPl h2 h12 hs hO hgp hC hV' j A b
      hA hle (j + 1) (dvd_mul_left (j + 1) 2) c hc
    rw [← hc, ContH1.evalTriv_mk, Hc τ hτ0 hτj, hτμ ζ hζ, div_self hζ0, mul_one]
    exact (div_root_eq (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E).toRingEquiv.toRingHom (j + 1)
      hτμ hβ₀0 hβ0 (hβ₀.trans hβ.symm))
  refine hτval.trans ?_
  have haug : augT (galoisData E ℓ M false) O V hV
      ((PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ)) =
      hToGk (galoisData E ℓ M false)
        (ê⁻¹ * galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) * ê) := by
    rw [augT, MonoidHom.comp_apply, tempToPi_moved hV hV' ηF ê hê τ, piToGk_mk]
  rw [haug]
  refine Eq.trans ?_ (congrArg (· / (β : Ω E)) (algebraMap_hToGk_apply
    (galoisData E ℓ M false) (ê⁻¹ * galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) * ê)
    β).symm)
  have heb : (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E) (algebraMap K (Ω E) b) = algebraMap K (Ω E) b :=
    ((ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E).restrictScalars K).commutes _
  have hτb : (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) (algebraMap K (Ω E) b) =
      algebraMap K (Ω E) b :=
    ((τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E).restrictScalars K).commutes _
  exact (conj_root_div (ê : Ω E ≃ₐ[K₀ K (xG E)] Ω E).toRingEquiv
    (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E).toRingEquiv (j + 1) hβ hβ0 heb hτb hêμ
    hτμ).symm

set_option maxHeartbeats 4000000 in
-- as for `thetaClassPull_movedEval_div`
include h2 in
/-- **Dividing out the label-`0` value at places** (proved; as `thetaClassPull_movedEval_div`):
for places `A`, `A₀` with `PlaceClass` values `g·b₀` and `b₀ ≠ 0`, moved evaluation elements
`γ` over `A` and `γ₀` over `A₀` in a common `P` with the same image `σ ∈ G_K` satisfy
`θ(γ) = σ(β)/β · θ(γ₀)` for every `(j+1)`-th root `β ∈ k̄` of `g`. -/
theorem thetaClassPull_movedEvalPl_div (j : ℕ) (A A₀ : ValuationSubring Ωq) (g b₀ : K)
    (hb₀ : b₀ ≠ 0) (hA : PlaceClass h2 h12 hs hO j A (g * b₀))
    (hA₀ : PlaceClass h2 h12 hs hO j A₀ b₀)
    (γ γ₀ : TempPi (galoisData E ℓ M false) O V hV)
    (hγ : MovedEvalAtPl h2 h12 hs hO hgp hC hV j A γ)
    (hγ₀ : MovedEvalAtPl h2 h12 hs hO hgp hC hV j A₀ γ₀)
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (hP : γ ∈ P) (hP₀ : γ₀ ∈ P)
    (hσ : augT (galoisData E ℓ M false) O V hV γ = augT (galoisData E ℓ M false) O V hV γ₀)
    (β : kbar K (Ω E)) (hβ : (β : Ω E) ^ (j + 1) = algebraMap K (Ω E) g) (hβ0 : (β : Ω E) ≠ 0) :
    ((Mu.val (ContH1.evalTriv (⟨γ, hP⟩ : P) (MovedEvalAtPl.smul_mu h2 h12 hs hO hgp hC hV hγ)
      (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) =
      ((augT (galoisData E ℓ M false) O V hV γ β : kbar K (Ω E)) : Ω E) / β *
      ((Mu.val (ContH1.evalTriv (⟨γ₀, hP₀⟩ : P) (MovedEvalAtPl.smul_mu h2 h12 hs hO hgp hC hV hγ₀)
        (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) := by
  obtain ⟨β₀, hβ₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (kbar K (Ω E)) b₀)
    (Nat.succ_pos j)
  have hβ₀' : (β₀ : Ω E) ^ (j + 1) = algebraMap K (Ω E) b₀ := by
    rw [← IntermediateField.coe_pow, hβ₀]
    rfl
  have hβ₀0 : (β₀ : Ω E) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (Nat.succ_ne_zero j), eq_comm, map_eq_zero_iff _
      (algebraMap K (Ω E)).injective] at hβ₀'
    exact hb₀ hβ₀'
  have hββ₀ : ((β * β₀ : kbar K (Ω E)) : Ω E) ^ (j + 1) = algebraMap K (Ω E) (g * b₀) := by
    rw [IntermediateField.coe_mul, mul_pow, hβ, map_mul, hβ₀']
  have hββ₀0 : ((β * β₀ : kbar K (Ω E)) : Ω E) ≠ 0 := by
    rw [IntermediateField.coe_mul]
    exact mul_ne_zero hβ0 hβ₀0
  rw [thetaClassPull_movedEvalPl h2 h12 hs hO hgp hC hV j A _ hA γ hγ P h1 hP (β * β₀) hββ₀ hββ₀0,
    thetaClassPull_movedEvalPl h2 h12 hs hO hgp hC hV j A₀ _ hA₀ γ₀ hγ₀ P h1 hP₀ β₀ hβ₀' hβ₀0,
    ← hσ, map_mul, IntermediateField.coe_mul, IntermediateField.coe_mul]
  field_simp

set_option maxHeartbeats 4000000 in
-- the chosen system at concrete Tate-curve objects is slow to unify
set_option synthInstance.maxHeartbeats 400000 in
-- `IsAlgClosure F₂ Ωq` (torsion-freeness) is slow to find
include hV' in
/-- **Galois elements of `D_{V'}` with prescribed image in an open subgroup of `G_K`, over a
place** (proved; as `exists_decomp_tau`, for a place `A ⊇ K` with `FinResidues` on the cover
`L_{4(j+1)}` in place of MR14's `K`-rational point; `DecompLift.exists_decomp_lift_of_span` and
`finite_span_residues_of_fin`). The last conjunct (added by WP-DV): `τ` also preserves the place
`A` (read in `Ω(E)` through `omegaEquiv`), so `τ` lies in the decomposition group of the place,
not only of the base point `V'` (used for the evaluation sections, `MonoTheta/EvalSectionPl.lean`).
-/
theorem exists_decomp_tauPl [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (j : ℕ) (A : ValuationSubring Ωq) (hk : ∀ c : K, algebraMap K Ωq c ∈ A)
    (hfin : FinResidues K A hk (mulByNField t.tateCurve (2 * (2 * (j + 1)))))
    (hle : valX hC (V := V') ≤ A) (TE : Finset (Ω E)) :
    ∃ T : Finset (kbar K (Ω E)), ∀ g : Gk K (Ω E), (∀ y ∈ T, g y = y) →
      ∃ τ : decompositionGroup (galoisData E ℓ M false).R V',
        (∀ y : Ω E, y ^ (j + 1) = 1 → (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y) ∧
        (∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
          decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x) ∧
        (∀ x ∈ thetaSysL h2 h12 hs O hO j, ((conjIota hgp hC τ :
          decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x) ∧
        (∀ y ∈ TE, (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y) ∧
        hToGk (galoisData E ℓ M false)
          (galoisToH (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E)) = g ∧
        (∀ z : Ω E, omegaEquiv hC ((τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) z) ∈ A ↔
          omegaEquiv hC z ∈ A) := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  letI := resAlg A hk
  haveI hint : Algebra.IsIntegral K (ResidueField A) := isIntegral_of_finResidues hk _ hfin
  haveI : Algebra.IsAlgebraic K (ResidueField A) := Algebra.IsIntegral.isAlgebraic
  -- finite bases of `L 0`, `L j` (over `K(τ)`) and `L_X̲` (over `K(x)`)
  haveI h0fin : FiniteDimensional (K₀ K τq) (thetaSysL h2 h12 hs O hO 0) :=
    (InfiniteGalois.isOpen_iff_finite _).mp (thetaSysL_open h2 h12 hs O hO 0)
  haveI hjfin : FiniteDimensional (K₀ K τq) (thetaSysL h2 h12 hs O hO j) :=
    (InfiniteGalois.isOpen_iff_finite _).mp (thetaSysL_open h2 h12 hs O hO j)
  haveI hXfin : FiniteDimensional (K₀ K (xG E)) (galoisData E ℓ M false).L :=
    (InfiniteGalois.isOpen_iff_finite _).mp (by
      rw [GaloisData.fixingSubgroup_L]
      exact (galoisData E ℓ M false).isOpen_HL)
  haveI : Module.Free (K₀ K τq) (thetaSysL h2 h12 hs O hO 0) := Module.Free.of_divisionRing _ _
  haveI : Module.Free (K₀ K τq) (thetaSysL h2 h12 hs O hO j) := Module.Free.of_divisionRing _ _
  haveI : Module.Free (K₀ K (xG E)) (galoisData E ℓ M false).L := Module.Free.of_divisionRing _ _
  set b0 := Module.finBasis (K₀ K τq) (thetaSysL h2 h12 hs O hO 0)
  set bj := Module.finBasis (K₀ K τq) (thetaSysL h2 h12 hs O hO j)
  set bX := Module.finBasis (K₀ K (xG E)) (galoisData E ℓ M false).L
  set SQ : Finset Ωq := (Finset.univ.image fun i => (b0 i : Ωq)) ∪
    (Finset.univ.image fun i => (bj i : Ωq)) ∪
    (Finset.univ.image fun i => omegaEquiv hC (bX i : Ω E)) ∪
    ((Polynomial.nthRootsFinset (j + 1) (1 : Ω E)).image (omegaEquiv hC)) ∪
    (TE.image (omegaEquiv hC)) with hSQ
  set F₁ := F (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
    (thetaSysL_open h2 h12 hs O hO j))
  set F₂ : IntermediateField F₁ Ωq := IntermediateField.adjoin F₁ (SQ : Set Ωq)
  have hint : ∀ z : Ωq, IsIntegral F₁ z := fun z =>
    (Algebra.IsIntegral.isIntegral (R := K₀ K τq) z).tower_top
  haveI : FiniteDimensional F₁ F₂ :=
    IntermediateField.finiteDimensional_adjoin fun z _ => hint z
  haveI : Algebra.IsAlgebraic F₂ Ωq := ⟨fun z => (hint z).tower_top.isAlgebraic⟩
  haveI : IsAlgClosure F₂ Ωq := ⟨inferInstance, inferInstance⟩
  haveI : CharZero Ωq := charZero_of_injective_algebraMap (algebraMap K Ωq).injective
  haveI : CharZero F₂ := RingHom.charZero (algebraMap F₂ Ωq)
  haveI : IsGalois F₂ Ωq := IsAlgClosure.isGalois _ _
  obtain ⟨k₁, hk₁fin, hk₁⟩ := hfin
  have hLm : thetaSysL h2 h12 hs O hO j ≤ mulByNField t.tateCurve (2 * (2 * (j + 1))) := by
    obtain ⟨gX, gY, Fθ, hL, -⟩ := thetaSys_explicit h2 h12 hs O hO j
    rw [hL]
    exact adjoin_image_le_mulByNField _ _ _
  obtain ⟨Tq, hTq⟩ := DecompLift.exists_decomp_lift_of_span A hk (fun _ => rfl) F₂
    (DecompLift.finite_span_residues_of_fin (A := A) (F₁ := F₁) (F₂ := F₂) (k₁ := k₁)
      (hres := fun a ha => hk₁ _
        (hLm (mem_of_mem_F_fieldData (transcendental_tau t.tateCurve) _ _ a)) ha))
  set φk : kbar K (Ω E) ≃ₐ[K] kbar K Ωq := AlgEquiv.algebraicClosure (omegaEquiv hC)
  refine ⟨Tq.image φk.symm, fun g hg => ?_⟩
  set gq : Gk K Ωq := (φk.symm.trans g).trans φk
  have hgq : ∀ y ∈ Tq, gq y = y := fun y hy => by
    have h := hg (φk.symm y) (Finset.mem_image_of_mem _ hy)
    change φk (g (φk.symm y)) = y
    rw [h, AlgEquiv.apply_symm_apply]
  obtain ⟨σq, hσF, hσA, hσk⟩ := hTq gq hgq
  have hfixS : ∀ z ∈ SQ, σq z = z := fun z hz => hσF z (IntermediateField.subset_adjoin _ _ hz)
  have hfixF₁ : ∀ z ∈ F₁, σq z = z := fun z hz => hσF z (F₂.algebraMap_mem ⟨z, hz⟩)
  -- `σq` as an automorphism over `K(τ)`, and its conjugate `σE` over `K(x)`
  set σ' : Ωq ≃ₐ[K₀ K τq] Ωq :=
    AlgEquiv.ofRingEquiv (f := σq.toRingEquiv) fun c => hfixF₁ _ (F₁.algebraMap_mem c)
  have hσ'L : ∀ (L : IntermediateField (K₀ K τq) Ωq) {n : ℕ}
      (bL : Module.Basis (Fin n) (K₀ K τq) L), (∀ i, (bL i : Ωq) ∈ SQ) → ∀ z ∈ L, σq z = z :=
    fun L n bL hbL =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp
      (mem_fixingSubgroup_of_basis bL (τ := σ') fun i => hfixS _ (hbL i))
  have hσL0 := hσ'L _ b0 fun i => by simp [hSQ]
  have hσLj := hσ'L _ bj fun i => by simp [hSQ]
  set σE : Ω E ≃ₐ[K₀ K (xG E)] Ω E :=
    (galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC)).symm σ'
  have hσE : ∀ z, σE z = (omegaEquiv hC).symm (σq (omegaEquiv hC z)) := fun z => rfl
  have hσX : ∀ z ∈ (galoisData E ℓ M false).L, σE z = z :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mp
      (mem_fixingSubgroup_of_basis bX fun i => by
        rw [hσE, hfixS _ (by simp [hSQ]), AlgEquiv.symm_apply_apply])
  set τR : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E :=
    AlgEquiv.ofRingEquiv (f := σE.toRingEquiv) fun r =>
      hσX _ (Pi1.Orbifold.CoordRing.algebraMap_mem r)
  have hτR : ∀ z, τR z = (omegaEquiv hC).symm (σq (omegaEquiv hC z)) := fun z => rfl
  have hτV : τR ∈ decompositionGroup (galoisData E ℓ M false).R V' := fun z => by
    have h := ValuationSubring.apply_mem_iff_of_le A (valX hC (V := V')) O hk (fun _ => rfl) hle
      (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV') σq hσA (omegaEquiv hC z)
    rw [mem_valX hC] at h
    rw [← h, hτR, ← mem_valX hC, AlgEquiv.apply_symm_apply]
  have hconj : ∀ z, ((conjIota hgp hC ⟨τR, hτV⟩ : decompositionGroup (dataX t.tateCurve).R _) :
      Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) z = σq z := fun z => by
    rw [conjIota_apply]
    change omegaEquiv hC ((omegaEquiv hC).symm (σq (omegaEquiv hC
      ((omegaEquiv hC).symm z)))) = _
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  refine ⟨⟨τR, hτV⟩, fun y hy => ?_, fun z hz => (hconj z).trans (hσL0 z hz),
    fun z hz => (hconj z).trans (hσLj z hz), fun y hy => ?_, ?_, fun z => ?_⟩
  · change τR y = y
    rw [hτR, hfixS _ (by simp [hSQ, Polynomial.mem_nthRootsFinset (Nat.succ_pos j), hy]),
      AlgEquiv.symm_apply_apply]
  · change τR y = y
    rw [hτR, hfixS _ (by simp [hSQ, hy]), AlgEquiv.symm_apply_apply]
  · refine AlgEquiv.ext fun y => Subtype.ext ?_
    refine (algebraMap_hToGk_apply (galoisData E ℓ M false) _ y).trans ?_
    rw [galoisToH_apply]
    change (omegaEquiv hC).symm (σq ((φk y : kbar K Ωq) : Ωq)) = ((g y : kbar K (Ω E)) : Ω E)
    rw [hσk (φk y)]
    change (omegaEquiv hC).symm ((φk (g (φk.symm (φk y))) : kbar K Ωq) : Ωq) = _
    rw [AlgEquiv.symm_apply_apply]
    exact (omegaEquiv hC).symm_apply_apply _
  · change omegaEquiv hC (τR z) ∈ A ↔ _
    rw [hτR, AlgEquiv.apply_symm_apply]
    exact hσA _

set_option maxHeartbeats 4000000 in
-- as for `exists_decomp_tauPl`
/-- **Moved evaluation elements over a place with prescribed image in an open subgroup of
`G_K`** (proved from `hiso`, `hd`; as `exists_movedEvalAt` for a place `A` with
`FinResidues`). -/
theorem exists_movedEvalAtPl [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
    (hiso : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      Nonempty (tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
        tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV'))
    (hd : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      TempDenseAt (galoisData E ℓ M false) O hV')
    (j : ℕ) (A : ValuationSubring Ωq) (hk : ∀ c : K, algebraMap K Ωq c ∈ A)
    (hfin : FinResidues K A hk (mulByNField t.tateCurve (2 * (2 * (j + 1)))))
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) (TE : Finset (Ω E))
    (hP : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O)
      (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
        tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
      (τ : decompositionGroup (galoisData E ℓ M false).R V'),
      (∀ y ∈ TE, (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y) →
      (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) ∈ P) :
    ∃ T : Finset (kbar K (Ω E)), ∀ σ : Gk K (Ω E), (∀ y ∈ T, σ y = y) →
      ∃ γ : TempPi (galoisData E ℓ M false) O V hV,
        MovedEvalAtPl h2 h12 hs hO hgp hC hV j A γ ∧ γ ∈ P ∧
          augT (galoisData E ℓ M false) O V hV γ = σ := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  letI := resAlg A hk
  obtain ⟨W, hWA, hW⟩ := ValuationSubring.exists_le_comap_eq (A := A) (O := O)
    (hk := hk) (hkres := fun _ => rfl)
  obtain ⟨V', hV', hVW⟩ := exists_valX_eq hC W hW
  have hle : valX hC (V := V') ≤ A := hVW ▸ hWA
  obtain ⟨η₀⟩ := hiso V' hV'
  obtain ⟨ηF, ê, hê, hêμ, hêL, hêr⟩ := exists_adapted h2 h12 hs hO hC hV hV' (hd V' hV') η₀ j
  obtain ⟨T₀, hT₀⟩ := exists_decomp_tauPl h2 h12 hs hO hgp hC hV' j A hk hfin hle TE
  obtain ⟨ē, hē⟩ : ∃ ē, hToGk (galoisData E ℓ M false) ê = ē := ⟨_, rfl⟩
  refine ⟨T₀.image ⇑ē.symm, fun σ hσ => ?_⟩
  obtain ⟨τ, hτμ, hτ0, hτj, hτTE, hτg, -⟩ := hT₀ (ē * σ * ē⁻¹) fun y hy => by
    have h := hσ (ē.symm y) (Finset.mem_image_of_mem _ hy)
    change ē (σ (ē.symm y)) = y
    rw [h, AlgEquiv.apply_symm_apply]
  refine ⟨_, ⟨V', hV', hle, ηF, ê, hê, hêμ, hêL, hêr, τ, hτμ, hτ0, hτj, rfl⟩,
    hP V' hV' ηF τ hτTE, ?_⟩
  rw [augT, MonoidHom.comp_apply, tempToPi_moved hV hV' ηF ê hê τ, piToGk_mk, map_mul, map_mul,
    map_inv, hτg, hē]
  group

set_option maxHeartbeats 4000000 in
-- as for `exists_movedEvalAtPl`
/-- **Moved evaluation elements over two places with the same image `σ`** (proved;
`exists_movedEvalAtPl` at `A` and `A₀`, `T = T_A ∪ T_{A₀}`). -/
theorem exists_movedEvalAtPl_pair [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    (hiso : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      Nonempty (tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
        tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV'))
    (hd : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      TempDenseAt (galoisData E ℓ M false) O hV')
    (j : ℕ) (A A₀ : ValuationSubring Ωq) (hk : ∀ c : K, algebraMap K Ωq c ∈ A)
    (hk₀ : ∀ c : K, algebraMap K Ωq c ∈ A₀)
    (hfin : FinResidues K A hk (mulByNField t.tateCurve (2 * (2 * (j + 1)))))
    (hfin₀ : FinResidues K A₀ hk₀ (mulByNField t.tateCurve (2 * (2 * (j + 1)))))
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) (TE : Finset (Ω E))
    (hP : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O)
      (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
        tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
      (τ : decompositionGroup (galoisData E ℓ M false).R V'),
      (∀ y ∈ TE, (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y) →
      (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) ∈ P) :
    ∃ T : Finset (kbar K (Ω E)), ∀ σ : Gk K (Ω E), (∀ y ∈ T, σ y = y) →
      ∃ γ γ₀ : TempPi (galoisData E ℓ M false) O V hV,
        MovedEvalAtPl h2 h12 hs hO hgp hC hV j A γ ∧
          MovedEvalAtPl h2 h12 hs hO hgp hC hV j A₀ γ₀ ∧
          γ ∈ P ∧ γ₀ ∈ P ∧ augT (galoisData E ℓ M false) O V hV γ = σ ∧
            augT (galoisData E ℓ M false) O V hV γ₀ = σ := by
  obtain ⟨T, hT⟩ := exists_movedEvalAtPl h2 h12 hs hO hgp hC hV hiso hd j A hk hfin P TE hP
  obtain ⟨T₀, hT₀⟩ := exists_movedEvalAtPl h2 h12 hs hO hgp hC hV hiso hd j A₀ hk₀ hfin₀ P TE hP
  refine ⟨T ∪ T₀, fun σ hσ => ?_⟩
  obtain ⟨γ, hγ, hγP, hγσ⟩ := hT σ fun y hy => hσ y (Finset.mem_union_left _ hy)
  obtain ⟨γ₀, hγ₀, hγ₀P, hγ₀σ⟩ := hT₀ σ fun y hy => hσ y (Finset.mem_union_right _ hy)
  exact ⟨γ, γ₀, hγ, hγ₀, hγP, hγ₀P, hγσ, hγ₀σ⟩

/-- **"The Kummer character of `g` on an open subgroup of `G_K` is read off from the theta class
at moved evaluation elements over the places `A`, `A₀`"** (a definition, a statement; the place
version of WP-PSI4's `ThetaGaussRecoveredG`): a finite `T ⊆ k̄` such that for every `σ ∈ G_K`
fixing `T` there are moved evaluation elements `γ` over `A` and `γ₀` over `A₀` in `P` with
`augT γ = augT γ₀ = σ`, and `θ(γ) = σ(β)/β · θ(γ₀)` for every `(j+1)`-th root `β ∈ k̄` of `g`. -/
def ThetaGaussRecoveredPl (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (j : ℕ) (A A₀ : ValuationSubring Ωq)
    (g : K) : Prop :=
  ∃ T : Finset (kbar K (Ω E)), ∀ σ : Gk K (Ω E), (∀ y ∈ T, σ y = y) →
    ∃ (γ γ₀ : TempPi (galoisData E ℓ M false) O V hV)
      (hγ : MovedEvalAtPl h2 h12 hs hO hgp hC hV j A γ)
      (hγ₀ : MovedEvalAtPl h2 h12 hs hO hgp hC hV j A₀ γ₀) (hP : γ ∈ P) (hP₀ : γ₀ ∈ P),
      augT (galoisData E ℓ M false) O V hV γ = σ ∧
      augT (galoisData E ℓ M false) O V hV γ₀ = σ ∧
      ∀ β : kbar K (Ω E), (β : Ω E) ^ (j + 1) = algebraMap K (Ω E) g → (β : Ω E) ≠ 0 →
          ((Mu.val (ContH1.evalTriv (⟨γ, hP⟩ : P) (MovedEvalAtPl.smul_mu h2 h12 hs hO hgp hC hV hγ)
            (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) =
            ((σ β : kbar K (Ω E)) : Ω E) / β *
            ((Mu.val (ContH1.evalTriv (⟨γ₀, hP₀⟩ : P)
              (MovedEvalAtPl.smul_mu h2 h12 hs hO hgp hC hV hγ₀)
              (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E)

set_option maxHeartbeats 4000000 in
-- as for `thetaClassPull_movedEvalPl_div`
include h2 in
/-- **`ThetaGaussRecoveredPl` holds** (proved from `hiso`, `hd`, `hP`) for places `A`, `A₀`
with `FinResidues` and `PlaceClass` values `g·b₀`, `b₀ ≠ 0`
(`exists_movedEvalAtPl_pair`, `thetaClassPull_movedEvalPl_div`). -/
theorem thetaGaussRecoveredPl_holds [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    (hiso : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      Nonempty (tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
        tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV'))
    (hd : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      TempDenseAt (galoisData E ℓ M false) O hV')
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) (TE : Finset (Ω E))
    (hP : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O)
      (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
        tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
      (τ : decompositionGroup (galoisData E ℓ M false).R V'),
      (∀ y ∈ TE, (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y) →
      (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) ∈ P)
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P)
    (j : ℕ) (A A₀ : ValuationSubring Ωq) (hk : ∀ c : K, algebraMap K Ωq c ∈ A)
    (hk₀ : ∀ c : K, algebraMap K Ωq c ∈ A₀)
    (hfin : FinResidues K A hk (mulByNField t.tateCurve (2 * (2 * (j + 1)))))
    (hfin₀ : FinResidues K A₀ hk₀ (mulByNField t.tateCurve (2 * (2 * (j + 1)))))
    (g b₀ : K) (hb₀ : b₀ ≠ 0) (hA : PlaceClass h2 h12 hs hO j A (g * b₀))
    (hA₀ : PlaceClass h2 h12 hs hO j A₀ b₀) :
    ThetaGaussRecoveredPl h2 h12 hs hO hgp hC hV P h1 j A A₀ g := by
  obtain ⟨T, hT⟩ := exists_movedEvalAtPl_pair h2 h12 hs hO hgp hC hV hiso hd j A A₀ hk hk₀ hfin
    hfin₀ P TE hP
  refine ⟨T, fun σ hσ => ?_⟩
  obtain ⟨γ, γ₀, hγ, hγ₀, hγP, hγ₀P, hγσ, hγ₀σ⟩ := hT σ hσ
  refine ⟨γ, γ₀, hγ, hγ₀, hγP, hγ₀P, hγσ, hγ₀σ, fun β hβ hβ0 => ?_⟩
  rw [thetaClassPull_movedEvalPl_div h2 h12 hs hO hgp hC hV j A A₀ g b₀ hb₀ hA hA₀ γ γ₀ hγ hγ₀ P h1
    hγP hγ₀P (hγσ.trans hγ₀σ.symm) β hβ hβ0, hγσ]

variable {i : Kˣ} (hi : i ^ 2 = -1)

/-- **"The Kummer character of `g` on an open subgroup of `G_K` is computed from the theta
class at moved evaluation elements over points of a finite extension"** (a definition, a
statement; WP-PSI5's replacement of `ThetaGaussRecoveredG`, which needs `u, u₀ ∈ K`). There are a
complete finite extension `K'/K` (`NormedAlgebra K K'`), Tate points `u, u₀ ∈ K'^×` over the
evaluation points labelled `a` and `0` at level `j` (`u^{2(j+1)} = s^a·i`, `u₀^{2(j+1)} = i`),
places `A`, `A₀` of `Ω` lying over `u`, `u₀` (`LiesOverExt`), and `ThetaGaussRecoveredPl` for
`A`, `A₀` and `g`. -/
def ThetaGaussRecoveredExtG (_hi : i ^ 2 = -1)
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (a : ℤ) (j : ℕ) (g : K) : Prop :=
  ∃ (K' : Type u) (_ : NormedField K') (_ : NormedAlgebra K K') (_ : CompleteSpace K')
    (_ : IsUltrametricDist K') (_ : FiniteDimensional K K') (u u₀ : K'ˣ)
    (_ : u ^ (2 * (j + 1)) = unitsBC (evalPoint s i a)) (_ : u₀ ^ (2 * (j + 1)) = unitsBC i)
    (A A₀ : ValuationSubring Ωq) (hoff : OffOrbit (t.bc K') u) (hoff₀ : OffOrbit (t.bc K') u₀)
    (hψ : evalTate (t.bc K') (twelve_ne_zero_bc h12) hoff
      (psiN (t.bc K').tateCurve (2 * (2 * (j + 1)))) ≠ 0)
    (hψ₀ : evalTate (t.bc K') (twelve_ne_zero_bc h12) hoff₀
      (psiN (t.bc K').tateCurve (2 * (2 * (j + 1)))) ≠ 0),
    haveI : NeZero (2 * (2 * (j + 1))) := ⟨by omega⟩
    LiesOverExt h12 hoff hψ A ∧ LiesOverExt h12 hoff₀ hψ₀ A₀ ∧
      ThetaGaussRecoveredPl h2 h12 hs hO hgp hC hV P h1 j A A₀ g

set_option maxHeartbeats 4000000 in
-- the chosen system at the concrete Tate-curve levels, at two places
include hi in
/-- **`ThetaGaussRecoveredExtG` holds for `g = s^{−a²}`** (proved from `hiso`, `hd`, `hP`;
generic). The extension `K'` with the roots `u, u₀` exists (`exists_finiteExt_roots`), the places
over them carry the class values `s^{−a²}·Θ̈(i)` and `Θ̈(i)` (`thetaSys_evalPlaces`, `Θ̈(i) ≠ 0`),
and `thetaGaussRecoveredPl_holds` concludes. No rationality condition on `K`. -/
theorem thetaGaussRecoveredExtG_holds [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O]
    (hiso : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      Nonempty (tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
        tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV'))
    (hd : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      TempDenseAt (galoisData E ℓ M false) O hV')
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) (TE : Finset (Ω E))
    (hP : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O)
      (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
        tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
      (τ : decompositionGroup (galoisData E ℓ M false).R V'),
      (∀ y ∈ TE, (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y) →
      (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) ∈ P)
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (a : ℤ) (j : ℕ) (g : K)
    (hg : (s : K) ^ (-a ^ 2) = g) :
    ThetaGaussRecoveredExtG h2 h12 hs hO hgp hC hV hi P h1 a j g := by
  haveI : NeZero (2 * (2 * (j + 1))) := ⟨by omega⟩
  obtain ⟨K', iNF, iNA, iCS, iUD, iFD, u, u₀, hu, hu₀⟩ :=
    exists_finiteExt_roots t (2 * (j + 1)) (by omega) (evalPoint s i a) i
  have hu₀' : u₀ ^ (2 * (j + 1)) = unitsBC (evalPoint s i 0) := by
    rw [hu₀]; congr 1; simp [evalPoint]
  obtain ⟨A, hk, hoff, hψ, hlie, hfin, -, hA⟩ :=
    thetaSys_evalPlaces h2 h12 hs O hO hi a j u hu
  obtain ⟨A₀, hk₀, hoff₀, hψ₀, hlie₀, hfin₀, -, hA₀⟩ :=
    thetaSys_evalPlaces h2 h12 hs O hO hi 0 j u₀ hu₀'
  have hθ : etaleTheta t i ≠ 0 := by
    simpa [evalPoint] using etaleTheta_evalPoint_ne_zero (t := t) two_ne_zero hs hi 0
  refine ⟨K', iNF, iNA, iCS, iUD, iFD, u, u₀, hu, hu₀, A, A₀, hoff, hoff₀, hψ, hψ₀, hlie, hlie₀,
    thetaGaussRecoveredPl_holds h2 h12 hs hO hgp hC hV hiso hd P TE hP h1 j A A₀ hk hk₀ hfin hfin₀
      g (etaleTheta t i) hθ (by rw [← hg]; exact hA) ?_⟩
  unfold PlaceClass
  intro W hW hWA n _ hn
  have h := hA₀ W hW hWA n hn
  simpa using h

end Pl

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes (see
-- `Iut/Util/SkipPremiseIndex.lean`)
skip_premise_index
