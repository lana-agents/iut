/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TemperedLevelGalois
import Iut.EtaleTheta.TemperedNGonInput
import Iut.EtaleTheta.ThetaClassTransport
import Iut.Util.SkipPremiseIndex

/-!
# [EtTh] Def. 2.5(i) on the genuine tempered groups: `Π^tp_Y ≤ ι(Π^tp_X̲)` (WP-ITR)

[EtTh] (Publ. RIMS 45 (2009)), Definition 2.5(i) (`references/etth.txt` l.2027–2040): *"Suppose, in
the situation of Definitions 2.1, 2.3, that the quotient `Π_X ↠ Q` factors through the natural
quotient `Π_X ↠ ℤ` determined by the quotient `Π^tp_X ↠ ℤ` discussed at the beginning of §1, and
that the choice of a splitting of `D_x → G_K` [cf. Proposition 2.2, (ii)] that determined the
covering `X̲^log → X^log` is compatible with the "`{±1}`-structure" of Theorem 1.10, (iii). Then we
shall say that the orbicurve of type `(1, l-tors)` … under consideration is of type `(1, ℤ/lℤ)`."*

The record model of the Θ-data states this as its theta-root-model condition (`M` is the graph line
`μ_ℓ` of the Tate structure, `Anabelian/Local.lean`), with the graph quotient of `k^×/q^ℤ`, not of
the tempered group. This file states the **first clause** on the genuine tempered groups and
reduces it to MR14's proved domination `zM` and two Galois-theoretic statements:

* **`ThetaRootTemp`**: `Π^tp_Y ≤ ι(Π^tp_X̲)`, where `ι : Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}` is the
  genuine cover map (`iota`, `ThetaClassTransport.lean`) and `Π^tp_Y = Ker χ` is the kernel of
  tfg's graph character `χ : Π^tp_X ↠ ℤ` of the Tate model (`TateObject.piY` of MR14's
  `tateDataX`). Since `ι(Π^tp_X̲)` is the subgroup of `Π^tp_X` with quotient `Q`
  (`mem_range_temperedPi1Map`), this is "`Π_X ↠ Q` factors through `Π^tp_X ↠ ℤ`", on the tempered
  groups. It is a statement about the constructed objects; **not proved here**.
* `CoverEtale`: the coordinate ring extension `R_X → R_X̲` of the genuine cover is étale and
  finite (an input of tfg's tempered Galois correspondence `mem_range_temperedPi1Map`).
  Expected true (`X̲ = (E/M) ∖ (E[ℓ]/M) → E ∖ {O}` is finite étale); **not proved here**.
  Finiteness holds by pi1's `module_finite_ringMap`, étaleness is equivalent to an inertia
  condition (pi1's `etale_iff_inertia`); neither is connected to the `coverAlgebra` used here.
* **`ThetaRootField hC j`**: every `σ ∈ Gal(Ω(E)/K(x))` fixing the generic point (`H_L` of `X`)
  whose transport `φσφ⁻¹` along `omegaEquiv` fixes MR14's level `K(E_{q^{N_j}}) = levelQN j`
  (`N_j = 2(j+1)`) lies in `Gal(Ω(E)/L_X̲)`, i.e. `σ(Q_ℓ) − Q_ℓ ∈ M` (`Hgp`). A statement about
  function fields only (no tempered group). **Not proved here; no published source in this form.**
  Expected true when `M` is the graph line `μ_ℓ` (in the coordinates of `C`), `ℓ ∣ N_j`, and
  `E[ℓ] ⊆ E(K)`: the stabiliser of `K(E_{q^N})` (embedded through `[2N]`) is the set of `σ` with
  `σ(Q_{2N}) − Q_{2N} ∈ {ζ s^a}` (the kernel of `u ↦ u^{2N}`, `E_q → E_{q^N}`); multiplying by
  `2N/ℓ` gives `σ(Q_ℓ) − Q_ℓ ∈ μ_ℓ` for the division point `Q_ℓ = (2N/ℓ)·Q_{2N}`, and another
  choice of `Q_ℓ` changes it by a rational `ℓ`-torsion point. False for other `M` (for example
  a line `M ≠ μ_ℓ`), so it is a condition on `M`, as the record-model condition is. This
  argument is on paper only (it has to match `Genuine.divSys` with the embeddings `chainEmb` of
  MR14's levels), so the statement is **possibly false as formalised**.

**Proved (`thetaRootTemp_of`)**: `CoverEtale ∧ ThetaRootField hC j ⇒ ThetaRootTemp` for every
`j`, from MR14's **proved** `zM` (`Π^tp_Y ≤ Π^tp_{K(E_{q^{N_j}})}`, TFGD run 8), the tempered
Galois correspondence for MR14's levels (`mem_range_muL_iff_forall`), the lift computation along
`tempPiXEquiv` (`actsBy_of_lift`, `ActsBy.tempPiEquiv`, `tempToPi_eq_of_actsBy`) and the new
`mem_range_coverTempMap_of` (the tempered Galois correspondence for the genuine cover).

**Not covered**: the second clause of [EtTh] Def. 2.5(i) (the splitting of `D_x → G_K` compatible
with the `{±1}`-structure of [EtTh] Thm. 1.10(iii)) is not formalised, neither in the record model
nor here.
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

open Anabelian Anabelian.Genuine

/-! ### The tempered Galois correspondence for the genuine cover `X̲ → X` -/

section Cover

variable {K : Type u} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  (O : ValuationSubring K) {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **The genuine cover `X̲ → X` is finite étale** on coordinate rings (`R_X → R_X̲`, the
algebra `coverAlgebra`). A statement about the constructed rings; expected true, **not proved**
(see the module docstring). -/
def CoverEtale : Prop :=
  letI := coverAlgebra E hgp
  Algebra.Etale (dataXG E).R (galoisData E ℓ M false).R ∧
    Module.Finite (dataXG E).R (galoisData E ℓ M false).R

/-- **The tempered Galois correspondence for the genuine cover** (given `CoverEtale`): `γ ∈ Π^tp_X`
lies in the image of `Π^tp_X̲` if some lift `σ ∈ H_X` of its image in `Π_X` fixes `L_X̲`. (Proof as
`mem_range_muL_iff`: the image is the stabiliser of the base point of the cover, on which `γ`
acts through `σ`.) -/
theorem mem_range_coverTempMap_of (hEt : CoverEtale E hgp) (γ : TempPi (dataXG E) O V hV)
    (σ : (dataXG E).H) (hσ : (σ : Pi (dataXG E)) = tempToPi (dataXG E) O V hV γ)
    (hσM : (σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E) ∈ (galoisData E ℓ M false).HL) :
    γ ∈ (coverTempMap E hgp O hV).range := by
  letI := coverAlgebra E hgp
  haveI : IsScalarTower K (dataXG E).R (galoisData E ℓ M false).R :=
    IsScalarTower.of_algebraMap_eq fun c => ((coverAlg E hgp).commutes c).symm
  haveI : IsScalarTower (dataXG E).R (galoisData E ℓ M false).R (Ω E) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI := hEt.1
  haveI := hEt.2
  change γ ∈ (temperedPi1Map (coverOrbMap E hgp) V hV).range
  rw [mem_range_temperedPi1Map]
  apply (etaleToTempFibreEquiv O (dataXG E).R (dataXG E).A V hV
    (coverEt (dataXG E).R (dataXG E).A (galoisData E ℓ M false).R)).injective
  rw [fibreAct_eq_fibreSmul _ O V hV γ σ hσ]
  have hpt : etaleToTempFibreEquiv O (dataXG E).R (dataXG E).A V hV
      (coverEt (dataXG E).R (dataXG E).A (galoisData E ℓ M false).R) (coverFibrePt V hV) =
      coverPt (dataXG E).R (dataXG E).A (galoisData E ℓ M false).R (Ω E) :=
    Equiv.apply_symm_apply _ _
  rw [hpt]
  refine AlgHom.ext fun b => ?_
  rw [GaloisData.fibreSmul_of_mem _ σ.2]
  exact (IntermediateField.mem_fixedField_iff _ _).1
    (CoordRing.algebraMap_mem (F := (galoisData E ℓ M false).L) _) _ hσM

end Cover

/-! ### The statement and its reduction -/

section Main

open Iut.Reconstruction.HemiGenuine

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **[EtTh] Def. 2.5(i), first clause, on the genuine tempered groups**: `Π^tp_Y ≤ ι(Π^tp_X̲)`,
i.e. the quotient of `Π^tp_X` defining the cover `X̲ → X` factors through the graph character
`χ : Π^tp_X ↠ ℤ` of the Tate model (`Π^tp_Y = Ker χ`, MR14's `tateDataX`). A statement about
the constructed groups; **not proved** in general (reduction: `thetaRootTemp_of`). -/
def ThetaRootTemp : Prop :=
  TateObject.piY (A := (dataX t.tateCurve).A) (tateDataX O hO hs h12) (valX hC (V := V))
      (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) ≤ (iota hgp hC O hV).range

variable (ℓ M) in
/-- **The field-theoretic input**: every `σ ∈ H_L` of `X` (fixing the generic point) whose
transport `φσφ⁻¹` fixes MR14's level `K(E_{q^{N_j}}) = levelQN j` fixes `L_X̲`. A statement about
function fields; **no published source in this form, not proved**; expected true only when `M` is
the graph line `μ_ℓ` in the coordinates of `C`, `ℓ ∣ N_j` and `E[ℓ] ⊆ E(K)` (module docstring);
possibly false as formalised. -/
def ThetaRootField (j : ℕ) : Prop :=
  ∀ σ : Ω E ≃ₐ[K₀ K (xG E)] Ω E, σ ∈ (dataXG E).HL →
    galConjMul (omegaEquiv hC).toRingEquiv (rangeIff hC) σ ∈ (levelQN h2 h12 hs j).fixingSubgroup →
      σ ∈ (galoisData E ℓ M false).HL

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- `tempToPi` of `tempPiXEquiv γ` is the class of `φσφ⁻¹` for a lift `σ ∈ H_X` of
`tempToPi γ` (as `tempToPi_iota`, without the cover). -/
theorem tempToPi_tempPiXEquiv (γ : TempPi (dataXG E) O V hV) (σ : (dataXG E).H)
    (hσ : (σ : Pi (dataXG E)) = tempToPi (dataXG E) O V hV γ) :
    tempToPi (dataX t.tateCurve) O (valX hC (V := V))
        (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) (tempPiXEquiv hC O hV γ) =
      ((⟨_, (mem_HL_iff hC _).1 σ.2⟩ : (dataX t.tateCurve).H) : Pi (dataX t.tateCurve)) := by
  have h0 := actsBy_of_lift (dataXG E) O V hV γ σ hσ σ.2
  haveI := subsingleton_A_of_le (dataX t.tateCurve) le_rfl
  exact tempToPi_eq_of_actsBy (dataX t.tateCurve) O _ _ _ ⟨_, (mem_HL_iff hC _).1 σ.2⟩
    ((mem_HL_iff hC _).1 σ.2)
    (h0.tempPiEquiv (dataXG E) (dataX t.tateCurve) (omegaEquiv hC) _ _ (mem_L_iff hC) O
      (mem_valX hC) hV)

/-- **Reduction of [EtTh] Def. 2.5(i) (first clause) on the genuine tempered groups**:
`CoverEtale` and `ThetaRootField hC j` (any `j`) imply `Π^tp_Y ≤ ι(Π^tp_X̲)`. Uses MR14's
proved domination `zM` at level `j`. -/
theorem thetaRootTemp_of (hEt : CoverEtale E hgp) (j : ℕ) (hF : ThetaRootField h2 h12 hs ℓ M hC j) :
    ThetaRootTemp h12 hs hO hgp hC hV := by
  intro γ hγ
  have hZ := zM h2 h12 hs O hO (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) j hγ
  set γ' := (tempPiXEquiv hC O hV).symm γ with hγ'
  have hγγ : tempPiXEquiv hC O hV γ' = γ := (tempPiXEquiv hC O hV).apply_symm_apply γ
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (tempToPi (dataXG E) O V hV γ')
  have hlift := tempToPi_tempPiXEquiv hC hV γ' σ hσ
  rw [hγγ] at hlift
  have hfix := (mem_range_muL_iff_forall (transcendental_tau t.tateCurve) (hemiL_open t)
    (levelQN h2 h12 hs j) (isOpen_levelQN h2 h12 hs j) O _ _ γ).1 hZ
    ⟨_, (mem_HL_iff hC _).1 σ.2⟩ hlift.symm
  obtain ⟨γ'', hγ''⟩ := mem_range_coverTempMap_of E hgp O hV hEt γ' σ hσ (hF σ σ.2 hfix)
  refine ⟨γ'', ?_⟩
  change tempPiXEquiv hC O hV (coverTempMap E hgp O hV γ'') = γ
  rw [hγ'', hγγ]

end Main

end Iut.EtaleTheta.CoordChange

end

skip_premise_index
