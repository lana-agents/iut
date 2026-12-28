/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaClassTransport
import Iut.EtaleTheta.ThetaKerTheta
import Iut.Util.SkipPremiseIndex

/-!
# MR14's theta system, chosen, and its class on a subgroup of `Π^tp_X̲` (WP-B0c)

Setting (generic): a complete nonarchimedean field `K` of characteristic `0` with `‖2‖ = 1`,
a Tate parameter `t` with `s² = q`, the closed unit ball `O`, an elliptic curve `E/K` with a
change of variables `C • E = E_q`, and a model curve `X̲ = (E, ℓ, M, false)` over `X = E ∖ {O}`
(`hgp`).

* `thetaSys…`: **one** theta system `(L, η)` of MR14 for `E_q ∖ {O}`, chosen (`Classical.choose`)
  from `exists_thetaSys` (= the conclusions of MR14's `exists_thetaClassTemp_thetaKernel` plus
  `L 0 ≤ K(E_q[2])`, same proof): its levels `L j`, units `η j`, the proof `hC1` of C1 at every
  base point, [EtTh] Prop 1.3 in the form "`classAt η j n` vanishes on `Π^tp_Ÿ ∩ Kθ`"
  (`thetaSys_kerTheta`), `thetaSys_L0`, the transitions (`thetaSys_transitions`) and, since
  WP-B2c, [EtTh] Prop 1.4 (iii) at Tate points (`thetaSys_points`, MR14's `ClassAtPoint`) and,
  since WP-F2, [EtTh] Prop 1.4 (i) at the cusps in étale form (`thetaSys_cuspTame`, MR14's
  `CuspTameAt`), and, since WP-RIG, the explicit form `ThetaSysExplicit` (`thetaSys_explicit`:
  `L_j = K₀(ι g_X, ι g_Y)`, `η_j = ι F` for `g_X, g_Y, F ∈ K(E_q)` with prescribed values at Tate
  points; the data MR14's proof builds the system from). The chosen system is known to satisfy
  only these conclusions (not every property of MR14's construction).
  `Classical.choose` makes **no real choice** of system: every system satisfying
  `ThetaSysExplicit` is the chosen one (`eq_thetaSys_of_explicit`, `ThetaSysUnique.lean`, proved
  from `eq_of_hasTateValue`), so the class mod `N` computed from any system satisfying the
  specification is `thetaClassPull` (`classOfIotaP_eq_thetaClassPull`). Without the explicit clause
  (the specification up to WP-F2) it was not decided whether the class is independent of the
  system; the point and cusp clauses exclude the trivial choice
  (`Kummer/ThetaGeomNontriv.lean`). This uniqueness is **not** [EtTh] Thm 1.6 (anabelian
  rigidity, the debt `EtThThm16`): the system is normalised by its values at points, so it has
  no `O^×`-multiple or `ℤ`-conjugate indeterminacy at all.
* `ThetaYddCompat h2 h12 hs hO hgp hC hV P`: the **compatibility** `ι(P) ⊆ Π^tp_Ÿ`
  (`ι = iota`: `Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}` of `ThetaClassTransport.lean`, `Π^tp_Ÿ = piYddotX`
  of the chosen system and MR14's Tate data `tateDataX`). A statement about constructed objects
  (no class in it); not proved here, see its docstring.
* **`thetaClassPull`**: MR14's étale theta class mod `N` of the chosen system on `Π^tp_Ÿ`,
  pulled back to `P` along `ι|_P` and `μ_N(K(Ē_q)^alg) ≅ μ_N(Ω(E))` (`classOfIotaP`), under
  `ThetaYddCompat`. Depends on the data only through `E`, `ℓ`, `M`, `C`, `t`, `s`, `O`, `V`, `P`,
  the chosen system, and the non-canonical `omegaEquiv hC : Ω(E) ≃ₐ[K] K(Ē_q)^alg` (chosen by
  `IsAlgClosure.equiv`, pinned down only on `K(E)`); independence of the class from `omegaEquiv`
  is not proved (unlike the independence of the system, `ThetaSysUnique.lean`).
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section


namespace Iut.EtaleTheta.CoordChange

attribute [local instance low] Classical.propDecidable

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp

/-! ### The chosen theta system -/

section System

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) (O : ValuationSubring K) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)

local notation "Ωq" => FFClosure (curveE t.tateCurve)
local notation "τq" => coordT (xN t.tateCurve)

set_option maxHeartbeats 2000000 in
-- destructuring `exists_etaleThetaSystem` (concrete Tate-curve levels) is slow to unify
include h2 in
/-- **The existential the theta system is chosen from**: the conclusions of MR14's
`exists_thetaClassTemp_thetaKernel` (levels, units, C1, transitions, compatibility, [EtTh]
Prop 1.3 on `Π^tp_Ÿ ∩ Kθ`) together with `L 0 ≤ K(E_q[2])` (the level `Ÿ'_2` lies in the field
of the `[2]`-covering) and the point conjunct of MR14's `exists_thetaClassTemp_points` ([EtTh]
Prop 1.4 (iii) at Tate points, `ClassAtPoint`; added in WP-B2c) and the cusp conjunct of
`exists_etaleThetaSystem` ([EtTh] Prop 1.4 (i) at the cusps, étale form `CuspTameAt`, at every
place over the cusp, every level `j` and `n ∣ N_j`; added in WP-F2) for the **same** system. Same
proofs as `exists_thetaClassTemp_thetaKernel` and `exists_thetaClassTemp_points` (from
`exists_etaleThetaSystem`), keeping its conjuncts `L 0 ≤ mulByNField 2`, the values at points and
the cusp clause. The cusp clause is not met by trivial units (WP-TGN's obstruction (O1) for the
specification without it); it is what `Kummer/ThetaGeomNontriv.lean` uses. -/
theorem exists_thetaSys :
    ∃ (L : ℕ → IntermediateField (K₀ K τq) Ωq)
      (hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq)))
      (_ : ∀ j, Fact ((hemiData t.tateCurve).L ≤ L j))
      (_ : ∀ j, Algebra.Etale (DX t).R (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)).R)
      (η : ∀ j, units (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)))
      (hC1 : ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O),
        LevelsDominated V hV (tateDataX O hO hs h12) hL),
      ThetaTransitions (transcendental_tau t.tateCurve) hL η ∧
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
      L 0 ≤ mulByNField t.tateCurve 2 ∧
      (∀ (j : ℕ) (u : Kˣ) (hu : OffOrbit t u)
        (hψ : evalTate t h12 hu (psiN t.tateCurve (2 * (2 * (j + 1)))) ≠ 0),
        etaleTheta t (u ^ (2 * (j + 1))) ≠ 0 ∧
        ∃ (x : RatPoint (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)))
          (hmem : ∀ b : coverRingN t.tateCurve (2 * (2 * (j + 1))),
            mulByNEmb t.tateCurve (2 * (2 * (j + 1))) (algebraMap _ _ b) ∈ x.A),
          (∀ b : coverRingN t.tateCurve (2 * (2 * (j + 1))), residue x.A ⟨_, hmem b⟩ =
            algebraMap K (ResidueField x.A) (evalCover (2 * (2 * (j + 1))) hu hψ b)) ∧
          (∃ V : ValuationSubring Ωq, V ≤ x.A ∧ V.comap (algebraMap K Ωq) = O) ∧
          ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O), V ≤ x.A →
          ∀ (n : ℕ) [NeZero n], n ∣ 2 * (j + 1) →
            ClassAtPoint V hV (tateDataX O hO hs h12) hL η (hC1 V hV) j n
              (etaleTheta t (u ^ (2 * (j + 1))))) ∧
      (∀ (j : ℕ) (W : ValuationSubring Ωq) (hk : ∀ c : K, algebraMap K Ωq c ∈ W), τq ∉ W →
        ∀ (n : ℕ) [NeZero n], n ∣ 2 * (j + 1) →
          CuspTameAt (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)) (η j) W hk n) ∧
      ThetaSysExplicit h12 hs L hL η := by
  obtain ⟨L, hL, h₁, η, het, -, hval, -, htr, hcusp, hF, hL02, hsup, hexp, -⟩ :=
    exists_etaleThetaSystem h2 h12 hs
  haveI hX : ∀ j, Fact ((hemiData t.tateCurve).L ≤ L j) := fun j => ⟨h₁ j⟩
  haveI het' : ∀ j, Algebra.Etale (DX t).R
      (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)).R := fun j =>
    etale_fieldData (transcendental_tau t.tateCurve) (hemiL_open t) (L j) (hL j) (het j)
  have hC1 : ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O),
      LevelsDominated V hV (tateDataX O hO hs h12) hL := fun V hV =>
    levelsDominated_tate h2 h12 hs O hO V hV hsup
  refine ⟨L, hL, hX, het', η, hC1, htr,
    fun V hV => thetaClassCompatible_tate h12 hs O hO V hV htr, fun V hV j n _ hn γ hγ => ?_, hL02,
    fun j u hu hψ => ?_, hcusp, hexp⟩
  swap
  · -- the point conjunct: the proof of MR14's `exists_thetaClassTemp_points`
    obtain ⟨hU, x, hmem, hηA, hresb, hres⟩ := hval j u hu hψ
    refine ⟨hU, x, hmem, hresb, exists_le_comap_eq x.A x.hk O,
      fun V hV hVA n _ hn c hc => ?_⟩
    obtain ⟨d, hd⟩ := hn
    have hN : 0 < 2 * (j + 1) := by omega
    have hg := etaleTheta_tatePow_ne_zero t (2 * (j + 1)) hN hU
    have hf : thetaLevel t (2 * (j + 1)) hN (u ^ (2 * (j + 1))) =
        etaleTheta t (u ^ (2 * (j + 1))) *
          ((etaleTheta (tatePow t (2 * (j + 1)) hN) (u ^ (2 * (j + 1))) ^ d)⁻¹) ^ n := by
      unfold thetaLevel
      rw [inv_pow, ← pow_mul, mul_comm d n, ← hd, div_eq_mul_inv]
    exact classAt_place_mul η (hC1 V hV) j n c hc x.A hVA x.hk x.isIntegral _ _ hU
      (inv_ne_zero (pow_ne_zero _ hg)) hηA (by rw [hres, hf]; rfl)
  obtain ⟨hLB, hF2⟩ := hF j n hn
  refine classAt_eq_one_of_thetaKernel η (hC1 V hV) j n _ hLB (fun σ hσ ρ hρ x hx => ?_)
    (fun σ hσ => ?_) γ hγ
  · exact commutator_fix_mulByNField t.tateCurve _ (deltaAut_fix_hemiL hσ) (deltaAut_fix_hemiL hρ)
      (fun z hz => deltaAut_fix_algebraic hσ hz) (fun z hz => deltaAut_fix_algebraic hρ hz) x hx
  · obtain ⟨c, h, hh, e⟩ := hF2 σ (deltaAut_fix_hemiL hσ)
    exact ⟨algebraMap K Ωq c, isAlgebraic_algebraMap c, h, hh, e⟩

/-- The levels `L j` of the chosen theta system (from `exists_thetaSys`). -/
def thetaSysL : ℕ → IntermediateField (K₀ K τq) Ωq :=
  (exists_thetaSys h2 h12 hs O hO).choose

/-- The levels are open. -/
theorem thetaSysL_open :
    ∀ j, IsOpen ((thetaSysL h2 h12 hs O hO j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq)) :=
  (exists_thetaSys h2 h12 hs O hO).choose_spec.choose

/-- `L_X ≤ L j`. -/
theorem thetaSysL_fact : ∀ j, Fact ((hemiData t.tateCurve).L ≤ thetaSysL h2 h12 hs O hO j) :=
  (exists_thetaSys h2 h12 hs O hO).choose_spec.choose_spec.choose

/-- The levels are étale over `R_X`. -/
theorem thetaSysL_etale :
    haveI := thetaSysL_fact h2 h12 hs O hO
    ∀ j, Algebra.Etale (DX t).R (fieldData (transcendental_tau t.tateCurve)
      (thetaSysL h2 h12 hs O hO j) (thetaSysL_open h2 h12 hs O hO j)).R :=
  (exists_thetaSys h2 h12 hs O hO).choose_spec.choose_spec.choose_spec.choose

/-- The units `η j` of the chosen theta system. -/
def thetaSysEta :
    ∀ j, units (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
      (thetaSysL_open h2 h12 hs O hO j)) :=
  (exists_thetaSys h2 h12 hs O hO).choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose

/-- C1 for the chosen system at every base point (proved in MR14: `levelsDominated_tate`). -/
theorem thetaSysC1 :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O),
      LevelsDominated V hV (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO) :=
  (exists_thetaSys h2 h12 hs O hO).choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose

/-- **[EtTh] Prop 1.3 for the chosen system** (the Prop 1.3 conjunct of `exists_thetaSys`, proved
as in MR14's `exists_thetaClassTemp_thetaKernel`): `classAt η j n` vanishes on
`Π^tp_Ÿ ∩ Kθ` for `n ∣ N_j`. -/
theorem thetaSys_kerTheta :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O) (j n : ℕ) [NeZero n],
      n ∣ 2 * (j + 1) →
      ∀ (γ : piYddotX V hV (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO))
        (hγ : (γ : TempPi (fieldData (transcendental_tau t.tateCurve) (hemiData t.tateCurve).L
            (hemiL_open t)) O V hV) ∈
          thetaKernelTemp (fieldData (transcendental_tau t.tateCurve) (hemiData t.tateCurve).L
            (hemiL_open t)) O V hV),
        ContH1.evalTriv γ (thetaKernelTemp_smul_mu hγ n)
          (classAt (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO V hV) j n) = 1 :=
  (exists_thetaSys h2 h12 hs O hO).choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2.1

/-- **`L 0 ≤ K(E_q[2])`** for the chosen system (from `exists_thetaSys`). -/
theorem thetaSys_L0 : thetaSysL h2 h12 hs O hO 0 ≤ mulByNField t.tateCurve 2 :=
  (exists_thetaSys h2 h12 hs O hO).choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2.2.1

/-- **The theta transitions** of the chosen system (from `exists_thetaSys`). -/
theorem thetaSys_transitions :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ThetaTransitions (transcendental_tau t.tateCurve) (thetaSysL_open h2 h12 hs O hO)
      (thetaSysEta h2 h12 hs O hO) :=
  (exists_thetaSys h2 h12 hs O hO).choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.1

/-- **[EtTh] Prop 1.4 (iii) at Tate points for the chosen system** (the point conjunct of
`exists_thetaSys`, proved as MR14's `exists_thetaClassTemp_points`): every Tate point `u` off the
cusps with `ψ_{4N}(u) ≠ 0` (`N = 2(j+1)`) has a `K`-rational point `x` of the level `L j` over it,
and for every base point `V ≤ x.A` over `O` and `n ∣ N` the class `classAt η j n` is, on the
decomposition group of the point, the Kummer class of `Θ̈(u^N)` (`ClassAtPoint`). -/
theorem thetaSys_points :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    ∀ (j : ℕ) (u : Kˣ) (hu : OffOrbit t u)
      (hψ : evalTate t h12 hu (psiN t.tateCurve (2 * (2 * (j + 1)))) ≠ 0),
      etaleTheta t (u ^ (2 * (j + 1))) ≠ 0 ∧
      ∃ (x : RatPoint (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
          (thetaSysL_open h2 h12 hs O hO j)))
        (hmem : ∀ b : coverRingN t.tateCurve (2 * (2 * (j + 1))),
          mulByNEmb t.tateCurve (2 * (2 * (j + 1))) (algebraMap _ _ b) ∈ x.A),
        (∀ b : coverRingN t.tateCurve (2 * (2 * (j + 1))), residue x.A ⟨_, hmem b⟩ =
          algebraMap K (ResidueField x.A) (evalCover (2 * (2 * (j + 1))) hu hψ b)) ∧
        (∃ V : ValuationSubring Ωq, V ≤ x.A ∧ V.comap (algebraMap K Ωq) = O) ∧
        ∀ (V : ValuationSubring Ωq) (hV : V.comap (algebraMap K Ωq) = O), V ≤ x.A →
        ∀ (n : ℕ) [NeZero n], n ∣ 2 * (j + 1) →
          ClassAtPoint V hV (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO)
            (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO V hV) j n
            (etaleTheta t (u ^ (2 * (j + 1)))) :=
  (exists_thetaSys h2 h12 hs O hO).choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2.2.2.1

/-- **[EtTh] Prop 1.4 (i) at the cusps for the chosen system, étale form** (the cusp conjunct of
`exists_thetaSys`, added in WP-F2; MR14's `CuspTameAt`, part of `exists_etaleThetaSystem`): at
every place `W ⊇ K` of `Ω` with `τ ∉ W` (a place over the cusp of `E_q ∖ {O}`), every level `j`
and every `n ∣ N_j`, the étale Kummer class `κ_n(η_j)` on the inertia elements of `W` in `H_j` is
the Kummer character of a uniformiser of `W ∩ F_j`. No base point is involved. -/
theorem thetaSys_cuspTame :
    ∀ (j : ℕ) (W : ValuationSubring Ωq) (hk : ∀ c : K, algebraMap K Ωq c ∈ W), τq ∉ W →
      ∀ (n : ℕ) [NeZero n], n ∣ 2 * (j + 1) →
        CuspTameAt (fieldData (transcendental_tau t.tateCurve) (thetaSysL h2 h12 hs O hO j)
          (thetaSysL_open h2 h12 hs O hO j)) (thetaSysEta h2 h12 hs O hO j) W hk n :=
  (exists_thetaSys h2 h12 hs O hO).choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1

/-- **The explicit form of the chosen system** (the last conjunct of `exists_thetaSys`, added in
WP-RIG; `ThetaSysExplicit`, from `exists_etaleThetaSystem`): `L_j = K₀(ι g_X, ι g_Y)` and
`η_j = ι F` for elements `g_X, g_Y, F ∈ K(E_q)` with the values `x_Q(u^N)`, `y_Q(u^N)`,
`f_N(u^N)` at Tate points. With `thetaSysExplicit_unique` (`ThetaSysUnique.lean`) this makes the
chosen system the only one satisfying the specification. -/
theorem thetaSys_explicit :
    ThetaSysExplicit h12 hs (thetaSysL h2 h12 hs O hO) (thetaSysL_open h2 h12 hs O hO)
      (thetaSysEta h2 h12 hs O hO) :=
  (exists_thetaSys h2 h12 hs O hO).choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2

end System

/-! ### The class on `P ⊆ Π^tp_X̲` -/

section Pull

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

/-- **`ι(P) ⊆ Π^tp_Ÿ`** for the chosen theta system: the image of `P ⊆ Π^tp_X̲` under
`ι : Π^tp_X̲ → Π^tp_X ≅ Π^tp_{X'}` lies in MR14's `Π^tp_Ÿ = Π^tp_Y ∩ Π^tp_{L 0}` (graph character
of `tateDataX`, level `L 0`). For `P = Ker(χ, ε)` with `χ` the graph character of the Tate data
of `X̲` in the coordinates of `C` and `ε` the character of `√(x − e)` (`e = X(q^{1/2})`) this
is expected true, by an argument not formalised:
(a) naturality of tfg's graph character `TateObject.character` along the cover and along
`tempPiXEquiv` (tfg has no such lemma), so that `χ = χ_T ∘ ι`; (b) `Π^tp_Y ∩ Ker ε ⊆ Π^tp_{L 0}`:
`L 0` lies in the field of the `[2]`-covering `Ẍ` (`thetaSys_L0`), `√(x − e) ∈ K(E[2])`
(duplication formula; `x − e` is a square in `K(E[2])`), so `ε` factors through `Gal(Ẍ/X)`, and
on `Π^tp_Y` the kernel of `ε` is `Π^tp_Y ∩ Π^tp_Ẍ` (the image of `Π^tp_Y` in `E[2]` is
`μ_2 = ⟨−1⟩`, and the Weil pairing of the `2`-torsion point `q^{1/2}` of `ε` with `−1` is
nontrivial).
**Not proved** (flagged; not a published theorem: an inclusion between two constructions of the
same kind of subgroup; possibly false as formalised if (a) or (b) fails for the Lean objects). -/
def ThetaYddCompat (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) : Prop :=
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  ∀ γ ∈ P, iota hgp hC O hV γ ∈
    piYddotX (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)
      (tateDataX O hO hs h12) (thetaSysL_open h2 h12 hs O hO)

/-- **MR14's étale theta class mod `N` (chosen system), pulled back to `P ⊆ Π^tp_X̲`** along `ι`
and `μ_N(K(Ē_q)^alg) ≅ μ_N(Ω(E))`, under `ThetaYddCompat` (the action compatibility is
`muMap_iota_smul`, proved). A construction (`classOfIotaP` at the chosen system); no property of
the class is asserted here. -/
def thetaClassPull (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (N : ℕ) [NeZero N] :
    ContH1 P (Mu N (Ω E)) :=
  haveI := thetaSysL_fact h2 h12 hs O hO
  haveI := thetaSysL_etale h2 h12 hs O hO
  classOfIotaP hgp hC O hV (tateDataX O hO hs h12) (thetaSysEta h2 h12 hs O hO)
    (thetaSysC1 h2 h12 hs O hO _ _) P h1 N

end Pull

end Iut.EtaleTheta.CoordChange

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
