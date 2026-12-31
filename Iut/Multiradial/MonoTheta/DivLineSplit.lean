/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaYLevelFix
import Iut.Multiradial.MonoTheta.DivLineLevel
import Iut.Multiradial.MonoTheta.ThetaYddV
import Iut.Util.SkipPremiseIndex

/-!
# `DivLineAtV` split into a proved half (A) and a named half (B) (MR30 Phase I, WP-DLA)

WP-DLV (`MonoTheta/DivLineLevel.lean`) reduced the line statement of the cyclotomic-rigidity
chain to `DivLineAtV`: for some base point `V'` and `η : F_{Vv} ≅ F_{V'}`, at every level `n > 0`
some `h` in the geometric decomposition group of `V'` with `ρ_n(Ȳ) ⊆ ⟨ρ_n(p̃)⟩`
(`ρ_n = divHomV D v n`, `σ ↦ σ(Q_n) − Q_n` on `Δ_X`; `Ȳ` the image of `Δ^tp_Y̲`; `p̃` = `h` moved
along `η`). Its expected proof has two halves: (A) `ρ_n(Ȳ)` lies in the line `μ_n ⊆ E[n]`, because
`Π^tp_Y̲` is the `q^ℤ`-covering, and (B) the decomposition group of a `V'` over a Gauss point has
image `μ_n`. **WP-DLA does not prove `DivLineAtV`.** It proves (A) in the following Galois form
and isolates (B) as a named statement.

## The level groups `lineGroupV hv j` (a definition)

For `j : ℕ` and `N_j = 2(j+1)`, `lineGroupV hv j ⊆ Δ_X` is the set of `δ` having a lift
`σ ∈ H_X` whose conjugate along `omegaEquiv` (the identification of `Ω_v` with MR14's
`Ω(E_{q_v})` through the Tate coordinates `C • E_v = E_{q_v}`) fixes
`levelQN j = K_v(E_{q_v^{N_j}})`: the function field of the cyclic cover `E_{q^{N_j}} → E_q`,
`v ↦ v` (MR14, `ThetaLevelQuot.lean`). As `δ` is geometric, such `σ` fixes `K̄_v` as well, so it
lies in `Gal(Ω_v / K̄_v(E_{q^{N_j}}))`. It depends on the Θ-data only through `E_v`, its Tate
structure (`tateS hv`: `q_v` and `C`) and `s_v = q_v^{1/2}`; nothing tempered enters.

## (A), proved: `Ȳ ⊆ lineGroupV hv j` for every `j` (`ybar_subset_lineGroupV`)

Every element of `Δ^tp_X̲ ∩ Π^tp_Y̲` maps into `lineGroupV hv j`. Proof: `Π^tp_Y̲ = Ker χ_v` is the
kernel of the graph character of `tateDataCover` (`piYTemp_iff`, WP-YDD), and the generic
`CoordChange.lift_fix_levelQN` (MR14's proved `zM j`: the `ℤ`-covering `Y` dominates the
`2N_j`-gon cover `E_{q^{N_j}}`) shows that every lift of the image in `Π_X̲` fixes `levelQN j`;
the lift in `H_X̲ ⊆ H_X` is a lift of the image in `Δ_X`. Inputs used: `zM` and the
identification `tateDataV_eq` (both proved); no named hypothesis.

What (A) does **not** contain (not formalised, no debt since nothing consumes it): that
`ρ_{N}(lineGroupV hv j)` (`N = N_j`) is the line `μ_N ⊆ E_v[N]`. Classically: `[N] = π ∘ ψ_N`
with `ψ_N : E_q → E_{q^N}`, `u ↦ u^N`, and `π : E_{q^N} → E_q`, `v ↦ v`; `σ` fixing
`K̄_v(E_{q^N})` fixes `ψ_N(Q_N)` up to the `K_v`-rational `Ker π`, so `ρ_N(σ) ∈ Ker ψ_N = μ_N`,
and `Gal(K̄_v(E_q)(Q_N)/K̄_v(E_{q^N})) ≅ Ker ψ_N` by [Silverman, AEC] Thm. III.4.10(c) and
Cor. III.4.11 for the separable isogeny `ψ_N` (AEC is not in `references/`; numbering (verify)).

## (B), named: `DivLineGenV` (NO published source)

For some `V'` over `O_v` and `η`, for every `j` some `h ∈ geomDecomp V'` such that
`ρ_{N_j}(lineGroupV hv j) ⊆ ⟨ρ_{N_j}(p̃)⟩`. Expected true for `V'` over a type-II (Gauss) point of
the skeleton of `E_v^{an}` (the decomposition group of `V'` has image `μ_N` in `E[N]`: `N`
preimages of the Gauss point under `[N]`, each with residue extension of degree `N`;
`ρ_N(c⁻¹hc) = c⁻¹·ρ_N(h)` and `μ_N` is `G_{K_v}`-stable), but nothing of this is formalised
(valuations of `Ω_v` over type-II points, Kummer theory at `V'`). It contains no tempered group
except through `η` and `p̃`. **Unverified, possibly false as formalised.**

## `DivLineAtV` from (B) (`divLineAtV_of_gen`, proved)

Given (B), at level `n > 0` take `j = n − 1`, `N_j = 2n`: by (A), `ρ_{2n}(Ȳ) ⊆ ⟨ρ_{2n}(p̃)⟩`, and
the compatibility `ρ_n = 2·ρ_{2n}` (`divFam_compat`) descends this to level `n`
(`mem_zpowers_of_dvd`). So **`DivLineAtV` (hence `DivLineV`) follows from `DivLineGenV`**, which
replaces it as the only unpublished input of the chain (`vertexLineOpenV_of_gen`,
`thetaCommTempV_of_gen`, `etThCor219Cyc_thetaClassV_of_gen`). This is a reduction: (B) is not
weaker for a formal reason, but it no longer mentions `Δ^tp_Y̲` (the tfg model caveat of
`DivLineAtV` is discharged by `zM`).
-/

open CategoryTheory TemperedFundamentalGroups TemperedFundamentalGroups.Kummer Pi1.Orbifold
  AffOrbicurve KummerTheory KummerTheory.Curve

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField
  Iut.Reconstruction.HemiGenuine

attribute [local instance] Classical.propDecidable

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-- **The level group `lineGroupV hv j`** (a definition; see the module docstring): the elements
`δ ∈ Δ_X` with a lift `σ ∈ H_X` whose conjugate along `omegaEquiv` fixes
`levelQN j = K_v(E_{q_v^{N_j}})`, `N_j = 2(j+1)`. -/
def lineGroupV (j : ℕ) : Set (deltaPi (DGXv D v)) :=
  {δ | ∃ σ : (DGXv D v).H, (σ : Pi (DGXv D v)) = (δ : Pi (DGXv D v)) ∧
    galConjMul (CoordChange.omegaEquiv (tateS hv).hC).toRingEquiv
      (CoordChange.rangeIff (tateS hv).hC)
      (σ : Anabelian.Genuine.Ω (Xv D v).E ≃ₐ[K₀ (Kv D v) (Anabelian.Genuine.xG (Xv D v).E)]
        Anabelian.Genuine.Ω (Xv D v).E) ∈
      (levelQN (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) j).fixingSubgroup}

set_option maxHeartbeats 2000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
/-- **(A): `Ȳ ⊆ lineGroupV hv j` for every `j`** (proved; MR14's `zM j` through
`CoordChange.lift_fix_levelQN`, and `piYTemp_iff`): the image in `Δ_X` of every
`b ∈ Δ^tp_X̲ ∩ Π^tp_Y̲` has a lift fixing `K_v(E_{q_v^{N_j}})`. -/
theorem ybar_subset_lineGroupV (j : ℕ)
    (b : (augT (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v)).ker)
    (hb : (b : TempPiv D v) ∈ piYTemp hv) :
    coverDeltaMap DGv_H_le DGv_HL_le (tempToDelta (canonicalValuationSubring (Kv D v))
      (Vv D v) (Vv_comap D v) b) ∈ lineGroupV hv j := by
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective
    (tempToPi (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v) b)
  refine ⟨Subgroup.inclusion DGv_H_le σ, ?_, ?_⟩
  · change (Subgroup.inclusion DGv_H_le σ : Pi (DGXv D v)) =
      coverPiMap DGv_H_le DGv_HL_le (tempToPi (DGv D v) (canonicalValuationSubring (Kv D v))
        (Vv D v) (Vv_comap D v) b)
    rw [← hσ]
    rfl
  · exact CoordChange.lift_fix_levelQN (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
      mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) j b.1
      ((piYTemp_iff hv b.1).1 hb) σ hσ

/-- **Named statement `DivLineGenV`** ((B) of the module docstring; NO published source; expected
true for `V'` over a Gauss point, unverified, POSSIBLY FALSE as formalised): for some base point
`V'` of `Ω_v` over `O_v` and some `η : F_{Vv} ≅ F_{V'}`, for every `j` some `h` in the geometric
decomposition group of `V'` such that the `[N_j]`-division homomorphism (`N_j = 2(j+1)`) maps
`lineGroupV hv j` into the cyclic group generated by its value at `h` moved along `η`. -/
def DivLineGenV : Prop :=
  ∃ (V' : ValuationSubring (OmV D v))
    (hV' : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v))
    (η : tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A (Vv D v)
      (Vv_comap D v) ≅ tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A V'
        hV'),
    ∀ j : ℕ, ∃ h : geomDecomp (DGv D v) V', ∀ δ ∈ lineGroupV hv j,
      divHomV D v (2 * (j + 1)) δ ∈ Subgroup.zpowers (divHomV D v (2 * (j + 1))
        (coverDeltaMap DGv_H_le DGv_HL_le (vertexDelta (canonicalValuationSubring (Kv D v))
          (Vv_comap D v) hV' η h)))

variable {hv}

/-- **`DivLineAtV` from `DivLineGenV`** (proved; (A) `ybar_subset_lineGroupV` at level `2n` and
descent to `n` by `divFam_compat`, `mem_zpowers_of_dvd`). A reduction, not a proof of
`DivLineAtV`. -/
theorem divLineAtV_of_gen (hB : DivLineGenV hv) : DivLineAtV hv := by
  obtain ⟨V', hV', η, hB⟩ := hB
  refine ⟨V', hV', η, fun n hn => ?_⟩
  obtain ⟨h, hh⟩ := hB (n - 1)
  have hN : 2 * (n - 1 + 1) = 2 * n := by rw [Nat.sub_add_cancel hn]
  refine ⟨h, fun b hb => ?_⟩
  have h2 := hh _ (ybar_subset_lineGroupV hv (n - 1) b hb)
  rw [hN] at h2
  exact mem_zpowers_of_dvd (divHomV D v)
    (fun _ _ hn hm => Iut.EtaleTheta.DivCocycle.divFam_compat _ hn hm) hn (by omega)
    (Dvd.intro_left 2 rfl) h2

/-- **`DivLineV` from `DivLineGenV`** (proved; `divLineAtV_of_gen`, `divLineV_iff_at`). -/
theorem divLineV_of_gen (hB : DivLineGenV hv) : DivLineV hv :=
  divLineV_iff_at.2 (divLineAtV_of_gen hB)

/-- **`VertexLineOpenV` from `DeltaXTwoGenEtV` and `DivLineGenV`** (proved; a reduction, not a
proof of `VertexLineOpenV` outright). -/
theorem vertexLineOpenV_of_gen (h2 : DeltaXTwoGenEtV D v) (hB : DivLineGenV hv) :
    VertexLineOpenV hv :=
  vertexLineOpenV_of_divAt h2 (divLineAtV_of_gen hB)

/-- **`ThetaCommTempV` from `DivLineGenV`** (proved; a reduction, not a proof of [EtTh]
Prop. 2.12(i)). Inputs: `NikolovSegalLCSClosed` (published), `DeltaXTwoGenEtV`, `PivCountable`,
`PivGalSurj` (Phase I debts of `Π_v`) and `DivLineGenV` (no published source, possibly false as
formalised). -/
theorem thetaCommTempV_of_gen (hNS : NikolovSegalLCSClosed.{0}) (h2 : DeltaXTwoGenEtV D v)
    (hc : PivCountable D v) (hs : PivGalSurj D v) (hB : DivLineGenV hv) :
    ThetaCommTempV D v :=
  thetaCommTempV_of_divAt hNS h2 hc hs (divLineAtV_of_gen hB)

/-- **`EtThCor219Cyc` at the theta class, with `ThetaCommTempV` from `DivLineGenV`** (a
reduction, not a proof of [EtTh] Cor. 2.19(i)). Remaining inputs: `ThetaYddCompatV` (proved by
`thetaYddCompatV`), `TempSlimPiX` (published), `PivCountable`, `PivGalSurj`,
`NikolovSegalLCSClosed`, `DeltaXTwoGenEtV` and `DivLineGenV` (no published source, possibly false
as formalised). -/
theorem etThCor219Cyc_thetaClassV_of_gen {N : ℕ} [NeZero N] (h : ThetaYddCompatV hv)
    (hPX : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v))
    (hc : PivCountable D v) (hs : PivGalSurj D v) (hNS : NikolovSegalLCSClosed.{0})
    (h2 : DeltaXTwoGenEtV D v) (hB : DivLineGenV hv) :
    EtThCor219Cyc hv N (thetaClassV hv N h) :=
  etThCor219Cyc_thetaClassV_of_divAt h hPX hc hs hNS h2 (divLineAtV_of_gen hB)

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
