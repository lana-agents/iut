/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.TempPlaceSection
import Iut.Multiradial.MonoTheta.ThetaEvalExt
import Iut.Util.SkipPremiseIndex

/-!
# Evaluation sections over places, moved to a fixed base point (MR30 Phase I, WP-DV, generic)

IUT I, Ex. 4.4 (i) and IUT II, Cor. 2.4 (ii) (c), Cor. 2.5 (ii), Cor. 2.8 (i), (iii)
(`references/iut2.txt` l.4800–4935) restrict the theta classes of `Π_v` to the decomposition
groups of the evaluation points, i.e. along **sections** of `Π_v ↠ G_v` over these points
("restriction of these subsets … to the decomposition groups `D_{t^δ,μ−}` of Corollary 2.4, (ii),
(c)", l.4840–4846). WP-B2c (`EvalSectionV.lean`) built sections of `K_v`-rational points; WP-PSI3–5
(`ThetaEvalMove.lean`, `ThetaEvalAdapted.lean`, `ThetaEvalExt.lean`) computed the theta class at
*elements* ("moved evaluation elements", `MovedEvalAtPl`) over places `A` over points of a finite
extension `K'/K`, at a fixed base point `V`, one element for each `σ` in an open subgroup of `G_K`,
chosen independently for each `σ`. This file assembles such elements into **homomorphic
sections**, generic in the setting of `ThetaEvalExt.lean`:

* `fixSub T` (generic): the open subgroup `Fix(T) ⊆ G_k` of a finite `T ⊆ k̄`.
* `moveSectionOn` (generic): a homomorphism `H → Π^tp_{V'}` (`H ≤ G_k`) moved to the base point
  `V` along a change of base point `η`, `σ ↦ η⁻¹ ∘ s(gσg⁻¹) ∘ η` on `g⁻¹Hg`
  (`g = fibreIsoGal η`; as WP-B2c's `moveSection` on a subgroup); `augT_moveSectionOn`: it is a
  section of `augT` (**proved**).
* `placeE A`: the place `A` of `Ωq = K(Ē_q)^alg` read in `Ω(E)` through `omegaEquiv`;
  `isIntegral_placeE` (**proved**: its residue field is algebraic over `K` when `A`'s is),
  `le_placeE` (`V' ≤ placeE A` if `φ(V') ≤ A`), `xG_mem_placeE`.
* **`exists_evalSecPl`** (**proved** from `hiso`, `hd`, `hP`, as `exists_movedEvalAtPl`): for a
  place `A` with `FinResidues` at which the coordinate of `X̲` is integral, there are a finite
  `T ⊆ k̄` and a **homomorphism** `s : Fix(T) →* Π^tp_V` with `augT ∘ s = incl` (a section of
  `Π^tp_V ↠ G_K` over the open subgroup `Fix(T)`) whose values are moved evaluation elements over
  `A` (`MovedEvalAtPl`) lying in `P`. Construction: WP-DV's `tempPlaceSection` of the place
  (`EtaleTheta/TempPlaceSection.lean`; the image of the decomposition group of `A` at a base point
  `V' ≤ A`, whose inertia dies in `Π^tp`), moved to `V` along an adapted change of base point
  (WP-PSI4's `exists_adapted`); that its values are moved evaluation elements uses the extended
  `exists_decomp_tauPl` (the lift `τ` preserves `A`).
* **`thetaClassPull_evalSecPl`** (**proved**): with `PlaceClass … j A b`, the theta class
  mod `j + 1` at `s(σ)` is `σ(β)/β` for every `(j+1)`-th root `β ∈ k̄` of `b`
  (`thetaClassPull_movedEvalPl`).

**Inputs actually used.** `A` enters through `A`, `K ⊆ A`, `FinResidues`, and the integrality of
the coordinate `x` of `X̲` at `A`; the base point `V` and the subgroup `P` through `hiso`, `hd`,
`hP` (as in WP-PSI5). The section depends on the choices of `V' ≤ A`, of the adapted change of base
point and of `T` (existential); different choices give sections that differ by the
indeterminacies discussed in IUT II Cor. 2.8 (ii) ("arbitrary `Δ^±_v`-conjugate"); that
comparison is **not** formalised.
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.Multiradial.MonoTheta

attribute [local instance low] Classical.propDecidable

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.CoordChange

/-! ### Open subgroups `Fix(T)` and sections moved on subgroups (generic) -/

section Generic

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

/-- **`Fix(T) ⊆ G_k`**: the elements fixing the finite set `T ⊆ k̄` pointwise (an open subgroup
for the Krull topology). -/
def fixSub (T : Finset (kbar k Ω)) : Subgroup (Gk k Ω) where
  carrier := {σ | ∀ y ∈ T, σ y = y}
  mul_mem' {a b} ha hb y hy := by
    change a (b y) = y
    rw [hb y hy, ha y hy]
  one_mem' _ _ := rfl
  inv_mem' {a} ha y hy := by
    change a.symm y = y
    rw [AlgEquiv.symm_apply_eq]
    exact (ha y hy).symm

lemma mem_fixSub {T : Finset (kbar k Ω)} {σ : Gk k Ω} : σ ∈ fixSub T ↔ ∀ y ∈ T, σ y = y :=
  Iff.rfl

variable {t : Ω} (DG : Pi1.Orbifold.GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω]
  [IsAlgClosed Ω] (O : ValuationSubring k)
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)
  (V' : ValuationSubring Ω) (hV' : V'.comap (algebraMap k Ω) = O)
  (η : tempFibre O DG.R DG.A V hV ≅ tempFibre O DG.R DG.A V' hV')

/-- **A homomorphism `H → Π^tp_{V'}` moved to the base point `V`** along `η`, on `g⁻¹Hg`
(`g = fibreIsoGal η`): `σ ↦ η⁻¹ ∘ s(g σ g⁻¹) ∘ η` (WP-B2c's `moveSection` on a subgroup). -/
noncomputable def moveSectionOn (H : Subgroup (Gk k Ω)) (s : H →* TempPi DG O V' hV') :
    H.comap (MulAut.conj (fibreIsoGal DG O V hV V' hV' η)).toMonoidHom →* TempPi DG O V hV :=
  (PrimeStrip.FibreIso.conjEquiv η).symm.toMulEquiv.toMonoidHom.comp
    (s.comp ((MulAut.conj (fibreIsoGal DG O V hV V' hV' η)).toMonoidHom.subgroupComap H))

set_option synthInstance.maxHeartbeats 200000 in
-- `DivisionMonoid (Pi DG)` (a quotient of a subgroup of a Galois group) is slow to find
/-- **A moved section of `augT` on a subgroup is a section of `augT`** (as `augT_moveSection`). -/
theorem augT_moveSectionOn (H : Subgroup (Gk k Ω)) (s : H →* TempPi DG O V' hV')
    (hsec : ∀ σ, augT DG O V' hV' (s σ) = σ)
    (σ : H.comap (MulAut.conj (fibreIsoGal DG O V hV V' hV' η)).toMonoidHom) :
    augT DG O V hV (moveSectionOn DG O V hV V' hV' η H s σ) = σ := by
  have h1 := hsec ((MulAut.conj (fibreIsoGal DG O V hV V' hV' η)).toMonoidHom.subgroupComap H σ)
  have h2 : PrimeStrip.FibreIso.conjEquiv η (moveSectionOn DG O V hV V' hV' η H s σ) =
      s ((MulAut.conj (fibreIsoGal DG O V hV V' hV' η)).toMonoidHom.subgroupComap H σ) :=
    ContinuousMulEquiv.apply_symm_apply _ _
  have h3 := PrimeStrip.temperedToEtale_conjEquiv O DG.R DG.A V hV V' hV' η
    (moveSectionOn DG O V hV V' hV' η H s σ)
  rw [h2] at h3
  change piToGk DG (etaleToPi DG (temperedToEtale O DG.R DG.A V' hV' (s
    ((MulAut.conj (fibreIsoGal DG O V hV V' hV' η)).toMonoidHom.subgroupComap H σ)))) =
      fibreIsoGal DG O V hV V' hV' η * σ * (fibreIsoGal DG O V hV V' hV' η)⁻¹ at h1
  rw [h3, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv] at h1
  change piToGk DG (etaleToPi DG (temperedToEtale O DG.R DG.A V hV
    (moveSectionOn DG O V hV V' hV' η H s σ))) = σ
  exact mul_left_cancel (mul_right_cancel h1)

end Generic

/-! ### Sections over places of `Ωq`, at a fixed base point (generic Tate setting) -/

section Pl

open Anabelian Anabelian.Genuine CurvesJacobian Reconstruction.HemiGenuine

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

local notation "Ωq" => FFClosure (curveE t.tateCurve)
local notation "τq" => coordT (xN t.tateCurve)

/-- **The place `A` of `Ωq`, read in `Ω(E)`** through `omegaEquiv`. -/
def placeE (A : ValuationSubring Ωq) : ValuationSubring (Ω E) :=
  A.comap (omegaEquiv hC : Ω E →+* Ωq)

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma mem_placeE {A : ValuationSubring Ωq} {z : Ω E} : z ∈ placeE hC A ↔ omegaEquiv hC z ∈ A :=
  Iff.rfl

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma placeE_hk {A : ValuationSubring Ωq} (hk : ∀ c : K, algebraMap K Ωq c ∈ A) (c : K) :
    algebraMap K (Ω E) c ∈ placeE hC A := by
  rw [mem_placeE, AlgEquiv.commutes]
  exact hk c

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- `V' ≤ placeE A` if `φ(V') ≤ A`. -/
lemma le_placeE {A : ValuationSubring Ωq} {V' : ValuationSubring (Ω E)}
    (hle : valX hC (V := V') ≤ A) : V' ≤ placeE hC A := fun z hz =>
  hle ((mem_valX hC z).2 hz)

/-- The ring isomorphism `placeE A ≃+* A` induced by `omegaEquiv`. -/
def placeEEquiv (A : ValuationSubring Ωq) : placeE hC A ≃+* A where
  toFun z := ⟨omegaEquiv hC z, z.2⟩
  invFun z := ⟨(omegaEquiv hC).symm z, by
    change omegaEquiv hC ((omegaEquiv hC).symm z) ∈ A
    rw [AlgEquiv.apply_symm_apply]
    exact z.2⟩
  left_inv z := Subtype.ext ((omegaEquiv hC).symm_apply_apply (z : Ω E))
  right_inv z := Subtype.ext ((omegaEquiv hC).apply_symm_apply (z : Ωq))
  map_mul' _ _ := Subtype.ext (map_mul (omegaEquiv hC) _ _)
  map_add' _ _ := Subtype.ext (map_add (omegaEquiv hC) _ _)

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **The residue field of `placeE A` is algebraic over `K` when that of `A` is** (the residue
fields are isomorphic over `K` through `omegaEquiv`). -/
theorem isIntegral_placeE {A : ValuationSubring Ωq} (hk : ∀ c : K, algebraMap K Ωq c ∈ A)
    (hint : letI := resAlg A hk; Algebra.IsIntegral K (ResidueField A)) :
    letI := resAlg (placeE hC A) (placeE_hk hC hk)
    Algebra.IsIntegral K (ResidueField (placeE hC A)) := by
  letI := resAlg A hk
  letI := resAlg (placeE hC A) (placeE_hk hC hk)
  set e := ResidueField.mapEquiv (placeEEquiv hC A)
  have he : ∀ c : K, e (algebraMap K (ResidueField (placeE hC A)) c) =
      algebraMap K (ResidueField A) c := fun c => by
    change ResidueField.map (placeEEquiv hC A : placeE hC A →+* A)
      (residue _ ⟨algebraMap K (Ω E) c, _⟩) = residue _ ⟨algebraMap K Ωq c, _⟩
    rw [ResidueField.map_residue]
    congr 1
    exact Subtype.ext (AlgEquiv.commutes _ c)
  let f : ResidueField (placeE hC A) →ₐ[K] ResidueField A :=
    { e.toRingHom with commutes' := he }
  refine ⟨fun x => (isIntegral_algHom_iff f e.injective).1 ?_⟩
  exact Algebra.IsIntegral.isIntegral (f x)

variable [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]

set_option maxHeartbeats 4000000 in
-- as for `exists_movedEvalAtPl`
set_option synthInstance.maxHeartbeats 400000 in
-- `DivisionMonoid (Pi DG)` and the residue-field instances of `placeE A` are slow to find
/-- **Evaluation sections over a place, at the base point `V`** (proved from `hiso`, `hd`, `hP`;
see the module docstring): for a place `A ⊇ K` of `Ωq` with `FinResidues` at which the coordinate
of `X̲` is integral, there are a finite `T ⊆ k̄` and a homomorphism `s : Fix(T) →* Π^tp_V`, a
section of `augT` over `Fix(T)`, whose values are moved evaluation elements over `A` lying in
`P`. -/
theorem exists_evalSecPl (hHL : (galoisData E ℓ M false).HL = (galoisData E ℓ M false).H)
    (hiso : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      Nonempty (tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
        tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV'))
    (hd : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      TempDenseAt (galoisData E ℓ M false) O hV')
    (j : ℕ) (A : ValuationSubring Ωq) (hk : ∀ c : K, algebraMap K Ωq c ∈ A)
    (hfin : FinResidues K A hk (mulByNField t.tateCurve (2 * (2 * (j + 1)))))
    (hx : omegaEquiv hC (xG E) ∈ A)
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) (TE : Finset (Ω E))
    (hP : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O)
      (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
        tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
      (τ : decompositionGroup (galoisData E ℓ M false).R V'),
      (∀ y ∈ TE, (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y) →
      (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) ∈ P) :
    ∃ (T : Finset (kbar K (Ω E))) (sec : fixSub T →* TempPi (galoisData E ℓ M false) O V hV),
      (∀ σ, augT (galoisData E ℓ M false) O V hV (sec σ) = σ) ∧
      ∀ σ, MovedEvalAtPl h2 h12 hs hO hgp hC hV j A (sec σ) ∧ sec σ ∈ P := by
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
  letI : Algebra K (ResidueField (placeE hC A)) := resAlg (placeE hC A) (placeE_hk hC hk)
  haveI : Algebra.IsIntegral K (ResidueField (placeE hC A)) :=
    isIntegral_placeE hC hk (isIntegral_of_finResidues hk _ hfin)
  have hVA : V' ≤ placeE hC A := le_placeE hC hle
  -- the section of the place at `V'`, and the change of base point `g`
  set g := fibreIsoGal (galoisData E ℓ M false) O V hV V' hV' ηF with hg
  -- every `σ ∈ Fix(T)` has a lift `τ ∈ D_{V'}` of `g σ g⁻¹` preserving `A`
  have hlift : ∀ σ : Gk K (Ω E), σ ∈ fixSub (T₀.image ⇑g.symm) →
      ∃ τ : decompositionGroup (galoisData E ℓ M false).R V',
        (∀ y : Ω E, y ^ (j + 1) = 1 → (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y) ∧
        (∀ x ∈ thetaSysL h2 h12 hs O hO 0, ((conjIota hgp hC τ :
          decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x) ∧
        (∀ x ∈ thetaSysL h2 h12 hs O hO j, ((conjIota hgp hC τ :
          decompositionGroup (dataX t.tateCurve).R _) : Ωq ≃ₐ[(dataX t.tateCurve).R] Ωq) x = x) ∧
        (∀ y ∈ TE, (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y) ∧
        ∃ hτA : ∀ z : Ω E, (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) z ∈ placeE hC A ↔
            z ∈ placeE hC A,
          decompToGk (galoisData E ℓ M false) O V' hV' (placeE hC A) (placeE_hk hC hk)
            (fun _ => rfl) hHL hVA (decompOfV (galoisData E ℓ M false) V' (placeE hC A) τ hτA) =
            g * σ * g⁻¹ := fun σ hσ => by
    obtain ⟨τ, hτμ, hτ0, hτj, hτTE, hτg, hτA⟩ := hT₀ (g * σ * g⁻¹) fun y hy => by
      have h := hσ (g.symm y) (Finset.mem_image_of_mem _ hy)
      change g (σ (g.symm y)) = y
      rw [h, AlgEquiv.apply_symm_apply]
    refine ⟨τ, hτμ, hτ0, hτj, hτTE, hτA, ?_⟩
    rw [← hτg]
    change piToGk (galoisData E ℓ M false) (tempToPi (galoisData E ℓ M false) O V' hV'
      (galoisToTempered O _ _ hV' (decompAToV (galoisData E ℓ M false) O V' hV' (placeE hC A)
        (placeE_hk hC hk) (fun _ => rfl) hHL hVA _))) = _
    rw [decompAToV_decompOfV, tempToPi_galoisToTempered, piToGk_mk]
  have hsub : fixSub (T₀.image ⇑g.symm) ≤
      (decompToGk (galoisData E ℓ M false) O V' hV' (placeE hC A) (placeE_hk hC hk)
        (fun _ => rfl) hHL hVA).range.comap
        (MulAut.conj (fibreIsoGal (galoisData E ℓ M false) O V hV V' hV' ηF)).toMonoidHom :=
    fun σ hσ => by
      obtain ⟨τ, -, -, -, -, hτA, hτσ⟩ := hlift σ hσ
      exact ⟨_, hτσ⟩
  refine ⟨T₀.image ⇑g.symm,
    (moveSectionOn (galoisData E ℓ M false) O V hV V' hV' ηF _
      (tempPlaceSection (galoisData E ℓ M false) O V' hV' (placeE hC A) (placeE_hk hC hk)
        (fun _ => rfl) hHL hVA hx)).comp (Subgroup.inclusion hsub),
    fun σ => augT_moveSectionOn (galoisData E ℓ M false) O V hV V' hV' ηF _ _
      (augT_tempPlaceSection (galoisData E ℓ M false) O V' hV' (placeE hC A) (placeE_hk hC hk)
        (fun _ => rfl) hHL hVA hx) _, fun σ => ?_⟩
  obtain ⟨τ, hτμ, hτ0, hτj, hτTE, hτA, hτσ⟩ := hlift σ σ.2
  have hval : (moveSectionOn (galoisData E ℓ M false) O V hV V' hV' ηF _
      (tempPlaceSection (galoisData E ℓ M false) O V' hV' (placeE hC A) (placeE_hk hC hk)
        (fun _ => rfl) hHL hVA hx)).comp (Subgroup.inclusion hsub) σ =
      (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) := by
    change (PrimeStrip.FibreIso.conjEquiv ηF).symm (tempPlaceSection (galoisData E ℓ M false) O
      V' hV' (placeE hC A) (placeE_hk hC hk) (fun _ => rfl) hHL hVA hx _) = _
    congr 1
    rw [← tempPlaceSection_galoisToTempered (galoisData E ℓ M false) O V' hV' (placeE hC A)
      (placeE_hk hC hk) (fun _ => rfl) hHL hVA hx τ hτA]
    congr 1
    exact Subtype.ext hτσ.symm
  rw [hval]
  exact ⟨⟨V', hV', hle, ηF, ê, hê, hêμ, hêL, hêr, τ, hτμ, hτ0, hτj, rfl⟩, hP V' hV' ηF τ hτTE⟩

omit [IsUltrametricDist K] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] in
/-- **The coordinate of `X̲` is integral at a place over a Tate point** (`LiesOverExt`): it is a
polynomial in the Tate coordinate `τ` (`omegaEquiv_xG_mem`), which lifts to the cover ring
(`liftA₀_spec`), whose functions are integral at the place. -/
theorem omegaEquiv_xG_mem_of_liesOverExt {K' : Type u} [NormedField K'] [NormedAlgebra K K']
    [CompleteSpace K'] [IsUltrametricDist K'] {m : ℕ} [NeZero m] {u' : K'ˣ}
    {hoff : OffOrbit (t.bc K') u'}
    {hψ : evalTate (t.bc K') (twelve_ne_zero_bc h12) hoff (psiN (t.bc K').tateCurve m) ≠ 0}
    {A : ValuationSubring Ωq} (hlie : LiesOverExt h12 hoff hψ A) :
    omegaEquiv hC (xG E) ∈ A := by
  obtain ⟨hmem, -⟩ := hlie
  have h := hmem (liftA₀ t.tateCurve m ⟨_, omegaEquiv_xG_mem hC⟩)
  rwa [liftA₀_spec] at h

variable {i : Kˣ}

/-- **"There is an evaluation section over a point over the zero-labelled evaluation point, and
the theta class along it is the Kummer character of `Θ̈(i)`"** (a definition, a statement;
generic). There are a complete finite extension `K'/K`, a Tate point `u₀ ∈ K'^×` with
`u₀^{2(j+1)} = i` (the evaluation point labelled `0` at level `j`, `evalPoint s i 0 = i`), a
place `A₀` of `Ωq` over it (`LiesOverExt`), a finite `T ⊆ k̄` and a homomorphism
`s : Fix(T) →* Π^tp_V` with `augT ∘ s = incl`, whose values are moved evaluation elements over
`A₀` lying in `P`, such that the theta class mod `j + 1` at `s(σ)` is `σ(β)/β` for every
`(j+1)`-th root `β ∈ k̄` of `Θ̈(i)`. The statement records the values of `s` only as
`MovedEvalAtPl` (a base point `V' ≤ A₀`), not as members of the moved decomposition group of `A₀`,
although the construction does land there. -/
def EvalSecZeroExtG (_hi : i ^ 2 = -1)
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (j : ℕ) : Prop :=
  ∃ (K' : Type u) (_ : NormedField K') (_ : NormedAlgebra K K') (_ : CompleteSpace K')
    (_ : IsUltrametricDist K') (_ : FiniteDimensional K K') (u₀ : K'ˣ)
    (_ : u₀ ^ (2 * (j + 1)) = unitsBC i)
    (A₀ : ValuationSubring Ωq) (hoff₀ : OffOrbit (t.bc K') u₀)
    (hψ₀ : evalTate (t.bc K') (twelve_ne_zero_bc h12) hoff₀
      (psiN (t.bc K').tateCurve (2 * (2 * (j + 1)))) ≠ 0),
    haveI : NeZero (2 * (2 * (j + 1))) := ⟨by omega⟩
    LiesOverExt h12 hoff₀ hψ₀ A₀ ∧
    ∃ (T : Finset (kbar K (Ω E))) (sec : fixSub T →* TempPi (galoisData E ℓ M false) O V hV),
      (∀ σ, augT (galoisData E ℓ M false) O V hV (sec σ) = σ) ∧
      ∀ σ, ∃ (hγ : MovedEvalAtPl h2 h12 hs hO hgp hC hV j A₀ (sec σ)) (hP : sec σ ∈ P),
        ∀ β : kbar K (Ω E), (β : Ω E) ^ (j + 1) = algebraMap K (Ω E) (etaleTheta t i) →
          (β : Ω E) ≠ 0 →
          ((Mu.val (ContH1.evalTriv (⟨sec σ, hP⟩ : P)
            (MovedEvalAtPl.smul_mu h2 h12 hs hO hgp hC hV hγ)
            (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) =
            ((((σ : Gk K (Ω E)) β : kbar K (Ω E))) : Ω E) / β

set_option maxHeartbeats 4000000 in
-- the chosen system at the concrete Tate-curve levels
set_option synthInstance.maxHeartbeats 400000 in
-- as for `exists_evalSecPl`
include h2 in
/-- **`EvalSecZeroExtG` holds** (proved from `hiso`, `hd`, `hP`; generic, no condition on roots
of unity in `K`): the extension with `u₀` exists (`exists_finiteExt_roots`), the place over it
carries the class value `Θ̈(i)` (`thetaSys_evalPlaces` at label `0`), the coordinate of `X̲` is
integral there (`omegaEquiv_xG_mem_of_liesOverExt`), `exists_evalSecPl` gives the section and
`thetaClassPull_movedEvalPl` the values. -/
theorem evalSecZeroExtG_holds
    (hHL : (galoisData E ℓ M false).HL = (galoisData E ℓ M false).H)
    (hiso : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      Nonempty (tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
        tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV'))
    (hd : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      TempDenseAt (galoisData E ℓ M false) O hV')
    (hi : i ^ 2 = -1)
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) (TE : Finset (Ω E))
    (hP : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O)
      (ηF : tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V hV ≅
        tempFibre O (galoisData E ℓ M false).R (galoisData E ℓ M false).A V' hV')
      (τ : decompositionGroup (galoisData E ℓ M false).R V'),
      (∀ y ∈ TE, (τ : Ω E ≃ₐ[(galoisData E ℓ M false).R] Ω E) y = y) →
      (PrimeStrip.FibreIso.conjEquiv ηF).symm (galoisToTempered O _ _ hV' τ) ∈ P)
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (j : ℕ) :
    EvalSecZeroExtG h2 h12 hs hO hgp hC hV hi P h1 j := by
  haveI : NeZero (2 * (2 * (j + 1))) := ⟨by omega⟩
  obtain ⟨K', iNF, iNA, iCS, iUD, iFD, -, u₀, -, hu₀⟩ :=
    exists_finiteExt_roots t (2 * (j + 1)) (by omega) i i
  have hu₀' : u₀ ^ (2 * (j + 1)) = unitsBC (evalPoint s i 0) := by
    rw [hu₀]; congr 1; simp [evalPoint]
  obtain ⟨A₀, hk₀, hoff₀, hψ₀, hlie₀, hfin₀, -, hA₀⟩ :=
    thetaSys_evalPlaces h2 h12 hs O hO hi 0 j u₀ hu₀'
  have hPl : PlaceClass h2 h12 hs hO j A₀ (etaleTheta t i) := by
    unfold PlaceClass
    intro W hW hWA n _ hn
    simpa using hA₀ W hW hWA n hn
  obtain ⟨T, sec, hsec, hmov⟩ := exists_evalSecPl h2 h12 hs hO hgp hC hV hHL hiso hd j A₀ hk₀
    hfin₀ (omegaEquiv_xG_mem_of_liesOverExt h12 hC hlie₀) P TE hP
  refine ⟨K', iNF, iNA, iCS, iUD, iFD, u₀, hu₀, A₀, hoff₀, hψ₀, hlie₀, T, sec, hsec,
    fun σ => ?_⟩
  obtain ⟨hγ, hPσ⟩ := hmov σ
  refine ⟨hγ, hPσ, fun β hβ hβ0 => ?_⟩
  rw [thetaClassPull_movedEvalPl h2 h12 hs hO hgp hC hV j A₀ _ hPl (sec σ) hγ P h1 hPσ β hβ hβ0,
    hsec σ]

end Pl

end Iut.Multiradial.MonoTheta
