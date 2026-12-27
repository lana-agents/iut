/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.ThetaLink3
import Iut.Util.SkipPremiseIndex

/-!
# Geometric nontriviality of the genuine theta class: obstruction (MR30 Phase I, WP-TGN)

WP-iii3 (`Kummer/ThetaLink3.lean`) proves `infTheta_notMem_infPsiUnits` (`∞θ_env` is not a unit of
`∞Ψ_env`), `infPsiUnits_eq` (`∞Ψ^×_env = M^×_TM`) and `infPsiTors_eq` (`∞Ψ^μ_env = (M^×_TM)^μ`)
under the explicit hypothesis `ThetaGeomNontriv hv h`: for every `k > 0` there are a level `N` and
a geometric `g ∈ Π_Ÿ̲` (`augV g = 1`) with `θ_N(g)^k ≠ 1`, where `θ_N = thetaCocV hv N
(thetaClassV hv N h)`. WP-TGN was to prove `ThetaGeomNontriv` for the genuine `thetaClassV` by
transporting MR14's cusp computation `exists_thetaClassTemp_cusps` ([EtTh] Prop. 1.4 (i),
`EtaleTheta/ThetaKerTheta.lean`) along the pull-back `ι`, under `ThetaYddCompatV` only.

**Status after WP-F2.** WP-TGN found that this was not possible with the definitions of that
time; this file records why. Both obstructions are now removed, and `ThetaGeomNontriv` is proved in
`Kummer/ThetaGeomNontriv.lean` (`thetaGeomNontriv`, from `ThetaYddCompatV` and the debts
`PivCountable`, `PivGalSurj`). (O1) was removed by adding MR14's cusp clause `CuspTameAt` to
`exists_thetaSys` (fix F1, `CoordChange.thetaSys_cuspTame`). (O2) was removed by a change of base
point along an isomorphism of tempered fibre functors (fix F2, route (a),
`MonoTheta/ThetaClassBasePoint.lean`). The theorems below are about the specification **without**
the point and cusp clauses. They are kept because they show which clauses determine the class.

## (O1) The specification of the chosen theta system does not force a nontrivial class

`thetaClassV hv N h` (`MonoTheta/ThetaClassV.lean`) is `CoordChange.thetaClassPull` for the system
`(thetaSysL, thetaSysEta)`. That system is `Classical.choose` of `CoordChange.exists_thetaSys`
(`EtaleTheta/ThetaClassPull.lean`), whose specification is: levels `L j`, open, containing
`L_X`, étale over `R_X`; units `η j`; C1 at every base point; `ThetaTransitions`;
`ThetaClassCompatible`; vanishing of `classAt η j n` on `Π^tp_Ÿ ∩ Kθ`; `L 0 ≤ K(E_q[2])`. Every
clause that mentions `η` still holds when `η` is replaced by `1`, because the Kummer maps are
homomorphisms. So the specification is also met by a system whose theta classes are all trivial:

* `exists_thetaSys_trivial` (**proved**): there is a system satisfying the clauses of
  `exists_thetaSys` other than the point clause (WP-B2c) and the cusp clause (WP-F2), with the same
  levels and the same C1, such that `thetaClassTemp η (hC1 V hV) n = 1` for every base point `V`
  and every `n`. Generic inputs: `thetaTransitions_one`, `classAt_one`, `thetaClassTemp_one`.
* `thetaClassV_eq_one_of_thetaSysEta_eq_one` (**proved**): if the chosen units are trivial, then
  `thetaClassV hv N h = 1` for every `N`.
* `not_thetaGeomNontriv_of_thetaSysEta_eq_one` (**proved**): in that case `ThetaGeomNontriv hv h`
  is **false**. The reason is that a trivial class has value `1` at geometric elements
  (`repCocycle_eq_evalTriv`).

Without the point and cusp clauses, nothing in the specification excluded the trivial choice. The
definitions did not then determine whether `ThetaGeomNontriv hv h` holds. (This is a remark about
the definitions, not a Lean theorem: Lean cannot state which witness `Classical.choose` picks.)

**Fix (F1), done in WP-F2:** `exists_thetaSys` now contains MR14's cusp clause in étale form
(`CuspTameAt` at every cusp place, every level `j` and `n ∣ N_j`; same proof, from
`exists_etaleThetaSystem`). Trivial units do not satisfy it.

## (O2) The base point of the genuine `Π_v` is not known to lie under a cusp

Even with (F1), MR14's computation of the class on cusp inertia (`ClassAtCusp`,
`Iut/EtaleTheta/ThetaTemperedCusp.lean`) applies only at base points `V ≤ W` with `W` a place of
`Ω` over the cusp (`K ⊆ W`, `τ ∉ W`). Only for such `V` does tfg map the inertia group of `W`
into the tempered group `TempPi … V hV` (`inertiaToTempered` needs `V ≤ W`). The tempered group
of the genuine `Π_v` (`PrimeStrip.TempPiv`) uses the base point
`Vv D v = Genuine.tempV … = (orbifold …).V O`, which is tfg's
`(ValuationSubring.exists_comap_eq O).choose`: an **unspecified** valuation subring of `Ω_v`
over `O_{K_v}`. MR14's theorems are stated for all `V`, and `ThetaYddCompatV` is about
`valX hC (Vv D v)`. Neither says that this base point is dominated by a cusp place, and many
valuations over `O` are not. For example, if `V` has rank `1`, its only coarsenings are `V` and
`Ω`; `V` does not contain `K` and `Ω` contains `τ`. If moreover the completion at `V` of the
compositum of `k̄` and the function field is algebraically closed, then the geometric part of the
decomposition group `D_V` is trivial. The tempered group at `V`
is the automorphism group of tfg's fibre functor at `V` (`TempObj.Fibre`, built from the
specialisation `sp V`). tfg provides no isomorphism between the tempered groups at two base
points (no "paths"), and in particular none compatible with `classAt`. The étale route (density
of `Π^tp` in `Π̂`, then the étale Kummer class `κ_n(η_j)` at the level) is not available either:
tfg has no density statement for `temperedToEtale`.

**Fix (F2), done in WP-F2 by route (a):** iut already has a change of base point for tfg's
tempered fibre functors (`PrimeStrip/BasePoint.lean`, `exists_tempFibre_iso`; at `Π_v`:
`MonoTheta.nonempty_fibreIso_V`, from the debts `PivCountable` and `PivGalSurj`). It conjugates the
image in the étale group by an inner automorphism (`temperedToEtale_conjEquiv`). The value of the
class at an element acting trivially on `μ_n` only depends on that image
(`EtaleTheta.evalTriv_classAt_eq`, via the injectivity of `Π_{L j} → Π_X` for étale levels). So a
cusp inertia element at a base point under a cusp place can be moved to `Vv D v`
(`MonoTheta.exists_geom_thetaClassPull`).

## Status of `ThetaGeomNontriv`

Proved in `Kummer/ThetaGeomNontriv.lean` (`thetaGeomNontriv`), from `ThetaYddCompatV hv` and the
existing debts `PivCountable D v`, `PivGalSurj D v`. The unconditional (in `ThetaGeomNontriv`)
versions of the three theorems of `ThetaLink3.lean` are `infTheta_notMem_infPsiUnits'`,
`infPsiUnits_eq'`, `infPsiTors_eq'` there.
-/

noncomputable section

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

namespace Iut.EtaleTheta

/-! ### Generic: the trivial units satisfy the transition and compatibility clauses -/

section Trivial

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} {ht : Transcendental k t}
  [IsGalois (K₀ k t) Ω] [CharZero k] [IsSepClosed Ω]
  {LX : IntermediateField (K₀ k t) Ω} {hLX : IsOpen (LX.fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω))}
  {O : ValuationSubring k} {V : ValuationSubring Ω} {hV : V.comap (algebraMap k Ω) = O}
  {T : TemperedFundamentalGroups.TateObject.Data O (fieldData ht LX hLX).R}
  {L : ℕ → IntermediateField (K₀ k t) Ω}
  {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω))}
  [hX : ∀ j, Fact (LX ≤ L j)]
  [het : ∀ j, Algebra.Etale (fieldData ht LX hLX).R (fieldData ht (L j) (hL j)).R]

/-- **`ThetaTransitions` holds for the trivial units** as soon as it holds for some units on the
same levels (the inclusions `L j ≤ L j'` are taken from it; the Kummer classes of `1` are
trivial). -/
theorem thetaTransitions_one {η : ∀ j, units (fieldData ht (L j) (hL j))}
    (htr : ThetaTransitions ht hL η) :
    ThetaTransitions ht hL (1 : ∀ j, units (fieldData ht (L j) (hL j))) := by
  intro j j' M hM hev
  obtain ⟨hle, -⟩ := htr j j' M hM hev
  exact ⟨hle, fun n _ _ => by simp only [Pi.one_apply, map_one]⟩

/-- **The class of the trivial units is trivial** (`classAt` is a homomorphism in `η j`). -/
theorem classAt_one (hC1 : LevelsDominated V hV T hL) (j n : ℕ) [NeZero n] :
    classAt (1 : ∀ j, units (fieldData ht (L j) (hL j))) hC1 j n = 1 := by
  simp only [classAt, Pi.one_apply, map_one]

/-- **The theta class of the trivial units is trivial.** -/
theorem thetaClassTemp_one (hC1 : LevelsDominated V hV T hL) (n : ℕ) [NeZero n] :
    thetaClassTemp (1 : ∀ j, units (fieldData ht (L j) (hL j))) hC1 n = 1 :=
  classAt_one hC1 (n - 1) n

end Trivial

namespace CoordChange

attribute [local instance low] Classical.propDecidable

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp

/-! ### (O1) at the Tate curve: the early clauses of `exists_thetaSys` are also satisfied by trivial classes -/

section System

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) (O : ValuationSubring K) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)

local notation "Ωq" => FFClosure (curveE t.tateCurve)
local notation "τq" => coordT (xN t.tateCurve)

set_option maxHeartbeats 2000000 in
-- the accessors of `exists_thetaSys` (concrete Tate-curve levels) are slow to unify
include h2 in
/-- **(O1): the specification of `exists_thetaSys` without its point and cusp clauses is met by a
system with trivial theta classes** (**proved**). The conclusion repeats the first four clauses
of `exists_thetaSys` (as before WP-B2c and WP-F2) word for word, and adds that
`thetaClassTemp η (hC1 V hV) n = 1` for every base point `V` and every `n`. The system uses the
levels and C1 of the one obtained from `exists_thetaSys`, with `η := 1` (`thetaTransitions_one`,
`classAt_one`). So these clauses alone do not determine whether the chosen theta classes are
nontrivial; the cusp clause added in WP-F2 does (`Kummer/ThetaGeomNontriv.lean`). -/
theorem exists_thetaSys_trivial :
    ∃ (L : ℕ → IntermediateField (K₀ K τq) Ωq)
      (hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq)))
      (_ : ∀ j, Fact ((hemiData t.tateCurve).L ≤ L j))
      (_ : ∀ j, Algebra.Etale (DX t).R (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)).R)
      (η : ∀ j, units (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)))
      (hC1 : ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O),
        LevelsDominated V hV (tateDataX O hO hs h12) hL),
      (ThetaTransitions (transcendental_tau t.tateCurve) hL η ∧
      (∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O),
        ThetaClassCompatible (ht := transcendental_tau t.tateCurve)
          (LX := (hemiData t.tateCurve).L) (hLX := hemiL_open t) V hV (tateDataX O hO hs h12) η) ∧
      (∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O) (j n : ℕ) [NeZero n],
        n ∣ 2 * (j + 1) →
        ∀ (γ : piYddotX V hV (tateDataX O hO hs h12) hL)
          (hγ : (γ : TempPi (fieldData (transcendental_tau t.tateCurve) (hemiData t.tateCurve).L
              (hemiL_open t)) O V hV) ∈
            thetaKernelTemp (fieldData (transcendental_tau t.tateCurve) (hemiData t.tateCurve).L
              (hemiL_open t)) O V hV),
          ContH1.evalTriv γ (thetaKernelTemp_smul_mu hγ n) (classAt η (hC1 V hV) j n) = 1) ∧
      L 0 ≤ mulByNField t.tateCurve 2) ∧
      ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O) (n : ℕ) [NeZero n],
        thetaClassTemp η (hC1 V hV) n = 1 := by
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  have htr := thetaSys_transitions h2 h12 hs O hO
  refine ⟨thetaSysL h2 h12 hs O hO, thetaSysL_open h2 h12 hs O hO, thetaSysL_fact h2 h12 hs O hO,
    thetaSysL_etale h2 h12 hs O hO, 1, thetaSysC1 h2 h12 hs O hO, ⟨thetaTransitions_one htr,
    fun V hV => thetaClassCompatible (V := V) (hV := hV) (thetaTransitions_one htr),
    fun V hV j n _ _ γ hγ => by rw [classAt_one, map_one], thetaSys_L0 h2 h12 hs O hO⟩,
    fun V hV n _ => thetaClassTemp_one _ n⟩

end System

/-! ### (O1) for the pulled-back class -/

section ClassOne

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
  (hC1 : LevelsDominated (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL)
  (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
  (h1 : ∀ γ ∈ P, iota hgp hC O hV γ ∈
    piYddotX (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV) T hL)
  (N : ℕ) [NeZero N]

omit [CompleteSpace K] [IsUltrametricDist K] in
/-- **The pull-back of the class of trivial units is trivial** (generic; `thetaClassTemp_one`,
`classOfIota` is a homomorphism of `ContH1`). -/
theorem classOfIotaP_eq_one
    (η : ∀ j, units (fieldData (hemiData t.tateCurve).transcendental (L j) (hL j)))
    (hη : η = 1) : classOfIotaP hgp hC O hV T η hC1 P h1 N = 1 := by
  subst hη
  unfold classOfIotaP classOfIota
  exact (congrArg _ (thetaClassTemp_one hC1 N)).trans (map_one _)

end ClassOne

section Pull

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

set_option maxHeartbeats 1000000 in
-- unfolding `thetaClassPull` at the chosen system is slow to unify
/-- **If the chosen units are trivial, the pulled-back class is trivial** (**proved**,
`classOfIotaP_eq_one`). -/
theorem thetaClassPull_eq_one_of_thetaSysEta_eq_one
    (heta : thetaSysEta h2 h12 hs O hO = 1)
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (N : ℕ) [NeZero N] :
    thetaClassPull h2 h12 hs hO hgp hC hV P h1 N = 1 :=
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  classOfIotaP_eq_one hgp hC O hV (tateDataX O hO hs h12) (thetaSysC1 h2 h12 hs O hO _ _) P h1 N
    _ heta

end Pull

end CoordChange

end Iut.EtaleTheta

namespace Iut.Multiradial.Kummer

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip Iut.Multiradial.MonoTheta
  NumberField

/-- A representative of the trivial class, read along an isomorphism `e`, has value `1` at every
element acting trivially (generic; `repCocycle_eq_evalTriv`). -/
lemma pullEtaT_repCocycle_one {PX μ P : Type u} [Group PX] [TopologicalSpace PX]
    [IsTopologicalGroup PX] [CommGroup μ] [TopologicalSpace μ] [DiscreteTopology μ]
    [IsTopologicalGroup μ] [MulDistribMulAction PX μ] {PYdd : Subgroup PX} [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] (e : P ≃ₜ* PX) (g : pullSub e PYdd)
    (hg : ∀ m : μ, (⟨e g, g.2⟩ : PYdd) • m = m) :
    pullEtaT e (repCocycle (1 : ContH1 PYdd μ)) g = 1 := by
  change repCocycle (1 : ContH1 PYdd μ) ⟨e g, g.2⟩ = 1
  rw [repCocycle_eq_evalTriv _ _ hg, map_one]

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

set_option maxHeartbeats 1000000 in
-- as for `thetaClassV`
/-- **If the chosen units are trivial, the genuine theta classes are trivial**: `thetaClassV hv N
h = 1` for every `N` (**proved**, `thetaClassPull_eq_one_of_thetaSysEta_eq_one`). -/
theorem thetaClassV_eq_one_of_thetaSysEta_eq_one (h : ThetaYddCompatV hv)
    (heta : CoordChange.thetaSysEta (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
      (canonicalValuationSubring (Kv D v)) mem_canonical_iff = 1) (N : ℕ) [NeZero N] :
    thetaClassV hv N h = 1 :=
  CoordChange.thetaClassPull_eq_one_of_thetaSysEta_eq_one _ _ _ _ _ _ _ heta _ h N

/-- Geometric elements of `Π_Ÿ̲` act trivially on `μ_N` (the action is through `augTemp`). -/
lemma smul_mu_of_augV_eq_one (N : ℕ) [NeZero N] (g : piYddV hv)
    (hg : augV hv (g : (Piv D v).carrier) = 1) (m : Mu N (OmV D v)) :
    (⟨(pivEquivTemp D v hv) g, g.2⟩ : piYddTemp hv) • m = m := by
  have e := act_augT_psiMu (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v)
    N ((pivEquivTemp D v hv) (g : (Piv D v).carrier)) m
  refine e.symm.trans ?_
  change psiMu N (augV hv (g : (Piv D v).carrier)) m = m
  rw [hg, map_one, MulAut.one_apply]

/-- The theta cocycle of the trivial class has value `1` at geometric elements. -/
lemma thetaCocV_one_of_augV_eq_one (N : ℕ) [NeZero N] (g : piYddV hv)
    (hg : augV hv (g : (Piv D v).carrier) = 1) :
    thetaCocV hv N (1 : ContH1 (piYddTemp hv) (Mu N (OmV D v))) g = 1 :=
  pullEtaT_repCocycle_one (pivEquivTemp D v hv) g (smul_mu_of_augV_eq_one hv N g hg)

/-- **If all genuine theta classes are trivial, `ThetaGeomNontriv` is false** (**proved**,
`thetaCocV_one_of_augV_eq_one`). -/
theorem not_thetaGeomNontriv_of_thetaClassV_eq_one (h : ThetaYddCompatV hv)
    (h1 : ∀ (N : ℕ) [NeZero N], thetaClassV hv N h = 1) : ¬ ThetaGeomNontriv hv h := by
  intro hθ
  obtain ⟨N, g, hg, hne⟩ := hθ 1 one_pos
  refine hne ?_
  rw [pow_one]
  have key : ∀ x : ContH1 (piYddTemp hv) (Mu (N : ℕ) (OmV D v)), x = 1 →
      thetaCocV hv (N : ℕ) x g = 1 := by
    rintro x rfl
    exact thetaCocV_one_of_augV_eq_one hv (N : ℕ) g hg
  exact key _ (h1 (N : ℕ))

/-- **(O1) at the genuine `Π_v`: if the chosen units are trivial, `ThetaGeomNontriv` is false**
(**proved**). The theta cocycle of the trivial class has value `1` at geometric elements, because
geometric elements act trivially on `μ_N` (`thetaCocV_one_of_augV_eq_one`). Since WP-F2 the
hypothesis `heta` is refutable under the debts `PivCountable`, `PivGalSurj` (by
`thetaGeomNontriv`, `Kummer/ThetaGeomNontriv.lean`). -/
theorem not_thetaGeomNontriv_of_thetaSysEta_eq_one (h : ThetaYddCompatV hv)
    (heta : CoordChange.thetaSysEta (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
      (canonicalValuationSubring (Kv D v)) mem_canonical_iff = 1) :
    ¬ ThetaGeomNontriv hv h :=
  not_thetaGeomNontriv_of_thetaClassV_eq_one hv h fun N _ =>
    thetaClassV_eq_one_of_thetaSysEta_eq_one hv h heta N

end Iut.Multiradial.Kummer

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
