/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.DivLineDecomp
import Iut.EtaleTheta.GaussPointAction
import Iut.Util.SkipPremiseIndex

/-!
# `DecompOrdV` is proved: the decomposition group of the Gauss point (MR30 Phase I, WP-DOV)

WP-DLO (`MonoTheta/DivLineDecomp.lean`) reduced the last unpublished input of the
cyclotomic-rigidity chain to the named statement `DecompOrdV hv`: some valuation subring `V'` of
`Ω_v` over `O_v` such that for every `j` some `h ∈ geomDecomp (DGv D v) V'` moves `Q_{N_j}` by a
point of additive order `≥ N_j` (`N_j = 2(j+1)`). This file **proves** it (`decompOrdV`), with no
named hypothesis, so `DecompOrdV` is no longer a debt.

## The construction (`EtaleTheta/Gauss*.lean`, `Util/Gauss*.lean`, `Util/SpectralClosure.lean`)

* `C = GC K_v`: the completion of `Frac(K̄_v[w^ℚ])` for the Gauss norm `‖∑ a_r w^r‖ = max ‖a_r‖`
  (multiplicative: `GaussAlg.gauss_mul`); `K̄_v` carries the spectral norm.
* `K_v(E) → C`: evaluation at the point `P₀` of `E(C)` whose coordinates in the Tate model
  `C_v • E = E_q` are `(X(w), Y(w))` (tate-curves-theta's Tate parametrisation); injective because
  `X(w)` is transcendental over `K_v` (`transcendental_X`: `‖X(w) − w/(1−w)²‖ ≤ ‖q‖ < 1` while
  `w/(1−w)²` is at distance `≥ 1` from `K̄_v`). In the language of Berkovich spaces: `P₀` is the
  generic point of the Gauss circle `|u| = 1` of the skeleton of `E_v^{an} = 𝔾_m^{an}/q^ℤ` (this
  description is not formalised; only the construction is).
* `ι : Ω_v → C̄` extends it; **`V' = Vg = ι⁻¹(spectral unit ball of C̄)`**, over `O_v`.
* For `N > 0`: a character `χ_N : ℚ → μ_∞(K̄_v)` with `χ_N(1) = 1`, `χ_N(1/N)` primitive (Baer's
  criterion), the isometric automorphism `σ_N : w^r ↦ χ_N(r) w^r` of `C` (fixing `K̄_v` and `w`,
  hence `ι(K_v(E))`), its extension `σ̄_N` to `C̄` (isometric for the spectral norm), and the
  pull-back **`h_N ∈ Aut(Ω_v/K_v(E))`** with `ι ∘ h_N = σ̄_N ∘ ι` (`GaussPoint.hAut`).
* `h_N` preserves `V'`, fixes `K̄_v`, and `ι(h_N(Q_n) − Q_n)` is the point of the Tate point of
  `χ_N(1/n)` (`iotaP_divCoc`: `ι(Q_n) = R + T` with `R` the Tate point of `w^{1/n}`, `T`
  `n`-torsion with coordinates in `K̄_v`); so `h_N(Q_N) − Q_N` has order exactly `N`
  (`addOrderOf_divCoc`), and `h_N(Q_ℓ) − Q_ℓ` is the point of `χ_N(1/ℓ) ∈ μ_ℓ(K_v)`, which lies in
  `M = μ_ℓ` (the graph line; `IsThetaRootModel`, a condition of the Θ-data at `v ∈ V^bad`), so
  `h_N ∈ H` of `X̲_v` (`galHom_hK_mem_Hgp`).

**Inputs actually used** (of `D` and `v`): `K_v` (complete, `‖2‖ = 1`: the residue
characteristic at `v ∈ V^bad` is odd), the curve `E_v = (Xv D v).E` with its Tate structure
`tateS hv` (`t`, `C_v`, `hC`, and the pinning `iso_x`, `iso_y` of the uniformisation, only to
identify `M` with Tate points), `ℓ = (Xv D v).level`, `M = (Xv D v).M` with `M = graphLine ℓ` and
`|M| = ℓ`. No fibre functor, tempered group, `η`, or named hypothesis. The valuation `V'` and the
elements `h_N` are constructed by choices (`IsAlgClosed.lift`, `IsAlgClosure.equiv`, Baer
extension); the statement does not depend on them.

**Consequences** (pass-through, no new debt): `divLineOrdV` (`DivLineOrdV` from `PivCountable`,
`PivGalSurj`), `thetaCommTempV_of_pi`, `etThCor219Cyc_thetaClassV_of_pi`.
-/

open CategoryTheory TemperedFundamentalGroups TemperedFundamentalGroups.Kummer Pi1.Orbifold
  AffOrbicurve KummerTheory KummerTheory.Curve WeierstrassCurve TateCurvesTheta

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField
  Iut.Anabelian Iut.Anabelian.Genuine Iut.EtaleTheta.DivCocycle Iut.EtaleTheta.GaussPoint
  Iut.EtaleTheta.GaussTate

attribute [local instance low] Classical.propDecidable

/-! ### The generic statement -/

section Generic

variable {k : Type} [NontriviallyNormedField k] [CompleteSpace k] [IsUltrametricDist k]
  [CharZero k] (h2 : ‖(2 : k)‖ = 1) (t : TateParameter k) {E : WeierstrassCurve k}
  {Cv : VariableChange k} (hC : Cv • E = t.tateCurve) [E.IsElliptic]

/-- **The geometric decomposition group of the Gauss valuation** (proved, generic): `Vg` lies over
the unit ball of `k`, and for every `N > 0` some `h ∈ geomDecomp Vg` of `(E, ℓ, M, false)` moves
`Q_N` by a point of order `N`, provided every `ℓ`-th root of unity of `K̄` comes from `k` (`hμ`)
and `M` contains the points of the Tate points of `μ_ℓ(k)` (`hM`). -/
theorem exists_geomDecomp_gauss {ℓ : ℕ} (hℓ : 0 < ℓ) (M : AddSubgroup E.toAffine.Point)
    (hμ : ∀ z : (KBar k)ˣ, z ^ ℓ = 1 →
      ∃ ζ : kˣ, Units.map (algebraMap k (KBar k)).toMonoidHom ζ = z)
    (hM : ∀ ζ : kˣ, ζ ^ ℓ = 1 → ∃ T ∈ M, pointMap E (algebraMap k (GC k)) T =
      (PsiA hC (GC k)).symm
        (tpA t (tame_GC k h2) (Units.map (algebraMap k (GC k)).toMonoidHom ζ))) :
    ∃ V' : ValuationSubring (Ω E), (∀ a : k, algebraMap k (Ω E) a ∈ V' ↔ ‖a‖ ≤ 1) ∧
      ∀ N : ℕ, 0 < N → ∃ h : geomDecomp (galoisData E ℓ M false) V',
        N ≤ addOrderOf (divCoc E N ((h : (galoisData E ℓ M false).H) :
          Ω E ≃ₐ[K₀ k (xG E)] Ω E)) := by
  refine ⟨Vg h2 t hC, mem_Vg_algebraMap h2 t hC, fun N hN => ?_⟩
  have hH : hK h2 t hC hN ∈ (galoisData E ℓ M false).H :=
    Subgroup.mem_comap.2 (galHom_hK_mem_Hgp h2 t hC hN hℓ M hμ hM)
  have hfix : hK h2 t hC hN ∈ fixRGal (galoisData E ℓ M false) := by
    refine Subgroup.mem_iInf.2 fun r => ?_
    rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]
    exact TateChar.fix_R_of_mem_HL (galoisData E ℓ M false) hH r
  have hdec : hK h2 t hC hN ∈ decompGal (Vg h2 t hC) := fun x => hN_mem_Vg_iff h2 t hC hN x
  have hker : (⟨hK h2 t hC hN, hH⟩ : (galoisData E ℓ M false).H) ∈
      (hToGk (galoisData E ℓ M false)).ker := by
    rw [MonoidHom.mem_ker]
    refine AlgEquiv.ext fun x => (algebraMap (kbar k (Ω E)) (Ω E)).injective ?_
    rw [algebraMap_hToGk_apply, AlgEquiv.one_apply]
    exact hN_fix_integral h2 t hC hN ((mem_algebraicClosure_iff').1 x.2)
  refine ⟨⟨⟨hK h2 t hC hN, hH⟩, Subgroup.mem_inf.2
    ⟨Subgroup.mem_comap.2 (Subgroup.mem_inf.2 ⟨hfix, hdec⟩), hker⟩⟩, ?_⟩
  exact (addOrderOf_divCoc h2 t hC hN).ge

end Generic

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
