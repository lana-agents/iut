/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.LineGroupCount
import Iut.Multiradial.MonoTheta.DivLineSplit
import Iut.Util.SkipPremiseIndex

/-!
# `DivLineGenV` from an order statement: half (1) proved (MR30 Phase I, WP-DLG)

WP-DLA (`MonoTheta/DivLineSplit.lean`) reduced the line statement of the cyclotomic-rigidity
chain to the named `DivLineGenV`: for some `V'`, `η` and every `j` some `h ∈ geomDecomp V'` with
`ρ_N(lineGroupV hv j) ⊆ ⟨ρ_N(p̃)⟩` (`N = N_j = 2(j+1)`, `ρ_N = divHomV D v N`, `p̃` = `h` moved
along `η`). Its expected proof has two halves: (1) `ρ_N(lineGroupV hv j)` lies in the line
`μ_N ⊆ E_v[N]`; (2) the decomposition group of a `V'` over a Gauss point maps onto `μ_N`.

## (1), proved in the form of a cardinality bound

* **`encard_lineGroupV_le`**: `ρ_N(lineGroupV hv j)` has **at most `N` elements**. This is the
  generic `CoordChange.encard_divCocHom_liftFixSet_le` (`EtaleTheta/LineGroupCount.lean`) at the
  Θ-data: `ρ_N(σ) = Θ(c(φσφ⁻¹))` for MR14's cocycle `c` on `Ω(E_{q_v})`, which takes at most
  `[L_N : K_v(E_{q^N})] ≤ N` values on automorphisms fixing `K_v(E_{q^N})`
  (`EtaleTheta/LevelQNDegree.lean`: `K_v(E_{q^N})` lies in the source `L_N` of `[N]`, `[L_N : L_X]
  ≤ N²`, `[K_v(E_{q^N}) : L_X] ≥ N`; `EtaleTheta/MulByNDegree.lean`).
  Classically the image is the line `μ_N`; that identification is **not** formalised (no Tate
  uniformisation of torsion points), only `#ρ_N(lineGroupV hv j) ≤ N`.
* **`lineGroupSub hv j`**: `lineGroupV hv j` is a subgroup of `Δ_X` (proved).
* **`vertexDelta_mem_lineGroupV`**: every `p̃` (any `V'`, `η`, `h`) lies in `lineGroupV hv j`:
  `p̃ ∈ Ȳ` (WP-DLV's `exists_tempToDelta_eq`) and `Ȳ ⊆ lineGroupV hv j` (WP-DLA's
  `ybar_subset_lineGroupV`).

So `⟨ρ_N(p̃)⟩ ⊆ ρ_N(lineGroupV hv j)`, a set with at most `N` elements; if `ρ_N(p̃)` has order
`≥ N`, the two coincide (`mem_zpowers_of_encard_le`).

## (2), named: `DivLineOrdV` (NO published source)

**`DivLineOrdV hv`**: for some `V'` of `Ω_v` over `O_v` and `η : F_{Vv} ≅ F_{V'}`, for every `j`
some `h ∈ geomDecomp V'` with `N_j ≤ orderOf ρ_{N_j}(p̃)`. It mentions neither `Δ^tp_Y̲` nor
`K_v(E_{q^N})`: only the `[N]`-division homomorphism at moved elements of the geometric
decomposition group of `V'`. Expected TRUE for `V'` over a type-II (Gauss) point of the
skeleton of `E_v^{an}` (the stabiliser in `E[N]` of a point of `[N]^{-1}` of the Gauss point is
the line `μ_N`, cyclic of order `N`, and the decomposition group maps onto it; `ρ_N(c⁻¹hc)` is a
Galois conjugate of `ρ_N(h)`, of the same order); nothing of this is formalised (valuations of
`Ω_v` over type-II points, their decomposition groups) in WP-DLG. It does not come from a
published statement in this form. **WP-DOV**: `DivLineOrdV` now follows from `PivCountable`,
`PivGalSurj` alone (`divLineOrdV`, `MonoTheta/DecompOrdGauss.lean`: a valuation ring of the Gauss
point is constructed and `DecompOrdV` proved).

**`divLineGenV_of_ord`** (proved): `DivLineOrdV hv → DivLineGenV hv`. Consumers `*_of_ord`
(`divLineAtV_of_ord`, `divLineV_of_ord`, `vertexLineOpenV_of_ord`, `thetaCommTempV_of_ord`,
`etThCor219Cyc_thetaClassV_of_ord`); `DivLineOrdV` replaces `DivLineGenV` as the only
unpublished input of this chain. A reduction: `DivLineOrdV` is not proved.

**WP-DLO** (`MonoTheta/DivLineDecomp.lean`): the order of `ρ_N(p̃)` does not depend on `η`
(`orderOf_divFam_vertexDelta`), and `DivLineOrdV` follows from `PivCountable`, `PivGalSurj` and
the named `DecompOrdV` (no tempered group, no `η`) by `divLineOrdV_of_decomp`; `DecompOrdV` is
proved by WP-DOV (`decompOrdV`).
-/

open CategoryTheory TemperedFundamentalGroups TemperedFundamentalGroups.Kummer Pi1.Orbifold
  AffOrbicurve KummerTheory KummerTheory.Curve

noncomputable section

universe u

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField
  Iut.Reconstruction.HemiGenuine AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian
  CurvesJacobian.Kummer TateCurvesTheta CurvesJacobian CurvesJacobian.Cusp

attribute [local instance] Classical.propDecidable

/-- **A cyclic subgroup filling a small image** (proved, generic): if `x ∈ S`, `ρ(S)` has at
most `N` elements and `ρ(x)` has order `≥ N > 0`, then `ρ(S) ⊆ ⟨ρ(x)⟩`. -/
theorem mem_zpowers_of_encard_le {G A : Type*} [Group G] [Group A] (ρ : G →* A)
    (S : Subgroup G) {x : G} (hx : x ∈ S) {N : ℕ} (hN : 0 < N)
    (hS : (ρ '' (S : Set G)).encard ≤ N) (hord : N ≤ orderOf (ρ x)) :
    ∀ δ ∈ S, ρ δ ∈ Subgroup.zpowers (ρ x) := by
  have hZ : ((Subgroup.zpowers (ρ x) : Subgroup A) : Set A) ⊆ ρ '' (S : Set G) := by
    rintro _ ⟨k, rfl⟩
    exact ⟨x ^ k, zpow_mem hx k, map_zpow ρ x k⟩
  have hfin : (ρ '' (S : Set G)).Finite := Set.finite_of_encard_le_coe hS
  have hpos : 0 < orderOf (ρ x) := lt_of_lt_of_le hN hord
  have hcard : ((Subgroup.zpowers (ρ x) : Subgroup A) : Set A).encard = orderOf (ρ x) := by
    rw [← (hfin.subset hZ).cast_ncard_eq, ← Nat.card_coe_set_eq]
    exact_mod_cast Nat.card_zpowers (ρ x)
  have heq := hfin.eq_of_subset_of_encard_le' hZ
    (by rw [hcard]; exact hS.trans (by exact_mod_cast hord))
  intro δ hδ
  have : ρ δ ∈ ρ '' (S : Set G) := ⟨δ, hδ, rfl⟩
  rw [← heq] at this
  exact this

section Generic

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  {D₁ D₂ : GaloisData k t} (hH : D₁.H ≤ D₂.H) (hHL : D₁.HL ≤ D₂.HL)
  (O : ValuationSubring k) {V : ValuationSubring Ω} (hV : V.comap (algebraMap k Ω) = O)
  {V' : ValuationSubring Ω} (hV' : V'.comap (algebraMap k Ω) = O)
  (η : tempFibre O D₁.R D₁.A V hV ≅ tempFibre O D₁.R D₁.A V' hV')

/-- **`p̃` lies in every set containing the image of `Δ^tp_X̲ ∩ Ker χ_T`** (proved;
`exists_tempToDelta_eq`). -/
theorem coverDeltaMap_vertexDelta_mem [IsReduced D₁.R] [Subsingleton D₁.A]
    (h : geomDecomp D₁ V') (T : TateObject.Data O D₁.R) (S : Set (deltaPi D₂))
    (hS : ∀ b : (augT D₁ O V hV).ker,
      (b : TempPi D₁ O V hV) ∈ (TateObject.character (A := D₁.A) T V hV).ker →
        coverDeltaMap hH hHL (tempToDelta O V hV b) ∈ S) :
    coverDeltaMap hH hHL (vertexDelta O hV hV' η h) ∈ S := by
  obtain ⟨b, hb, hbe⟩ := exists_tempToDelta_eq O hV hV' η h
  rw [← hbe]
  exact hS b (hb T)

end Generic

section Genuine

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-- **`lineGroupV hv j` as a subgroup of `Δ_X`** (a definition; `CoordChange.liftFixSubgroup`). -/
def lineGroupSub (j : ℕ) : Subgroup (deltaPi (DGXv D v)) :=
  CoordChange.liftFixSubgroup (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) (tateS hv).hC j

lemma coe_lineGroupSub (j : ℕ) : (lineGroupSub hv j : Set (deltaPi (DGXv D v))) = lineGroupV hv j :=
  rfl

set_option maxHeartbeats 2000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
/-- **(1): `ρ_{N_j}(lineGroupV hv j)` has at most `N_j` elements** (proved;
`CoordChange.encard_divCocHom_liftFixSet_le` at the Θ-data). -/
theorem encard_lineGroupV_le (j : ℕ) :
    (divHomV D v (2 * (j + 1)) '' lineGroupV hv j).encard ≤ 2 * (j + 1) :=
  CoordChange.encard_divFam_liftFixSet_le (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    (tateS hv).hC j

set_option maxHeartbeats 2000000 in
-- as `ybar_subset_lineGroupV`
/-- **Every moved geometric decomposition element `p̃` lies in `lineGroupV hv j`** (proved:
`p̃ ∈ Ȳ`, `exists_tempToDelta_eq`, and `ybar_subset_lineGroupV`). -/
theorem vertexDelta_mem_lineGroupV {V' : ValuationSubring (OmV D v)}
    (hV' : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v))
    (η : tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A (Vv D v)
      (Vv_comap D v) ≅ tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A V'
        hV') (h : geomDecomp (DGv D v) V') (j : ℕ) :
    coverDeltaMap (DGv_H_le (D := D) (v := v)) DGv_HL_le
      (vertexDelta (canonicalValuationSubring (Kv D v)) (Vv_comap D v) hV' η h) ∈
        lineGroupV hv j := by
  haveI : IsDomain (DGv D v).R :=
    inferInstanceAs (IsDomain (Iut.Anabelian.Genuine.galoisData _ _ _ false).R)
  haveI : Subsingleton (DGv D v).A := Iut.EtaleTheta.subsingleton_A_of_le _ (DGv_HL D v).ge
  exact coverDeltaMap_vertexDelta_mem _ _ _ _ _ η h (tateDataCoverV hv) (lineGroupV hv j)
    fun b hb => ybar_subset_lineGroupV hv j b ((piYTemp_iff hv b.1).2 hb)

/-- **Named statement `DivLineOrdV`** ((2) of the module docstring; no published source in this
form; **implied by `PivCountable`, `PivGalSurj`** (WP-DOV, `divLineOrdV`)): for some
base point `V'` of `Ω_v` over `O_v` and some `η : F_{Vv} ≅ F_{V'}`, for every `j` some `h` in the
geometric decomposition group of `V'` such that the value of the `[N_j]`-division homomorphism
(`N_j = 2(j+1)`) at `h` moved along `η` has order at least `N_j`. -/
def DivLineOrdV (_hv : v ∈ D.VBad) : Prop :=
  ∃ (V' : ValuationSubring (OmV D v))
    (hV' : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v))
    (η : tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A (Vv D v)
      (Vv_comap D v) ≅ tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A V'
        hV'),
    ∀ j : ℕ, ∃ h : geomDecomp (DGv D v) V', 2 * (j + 1) ≤
      orderOf (divHomV D v (2 * (j + 1)) (coverDeltaMap (DGv_H_le (D := D) (v := v)) DGv_HL_le
        (vertexDelta (canonicalValuationSubring (Kv D v)) (Vv_comap D v) hV' η h)))

variable {hv}

/-- **`DivLineGenV` from `DivLineOrdV`** (proved; (1) `encard_lineGroupV_le`,
`vertexDelta_mem_lineGroupV` and `mem_zpowers_of_encard_le`). A reduction, not a proof of
`DivLineGenV`. -/
theorem divLineGenV_of_ord (hO : DivLineOrdV hv) : DivLineGenV hv :=
  hO.imp fun _ => Exists.imp fun hV' => Exists.imp fun η hη j => (hη j).imp fun h hh =>
    mem_zpowers_of_encard_le _ (lineGroupSub hv j) (vertexDelta_mem_lineGroupV hv hV' η h j)
      (Nat.mul_pos two_pos j.succ_pos) (encard_lineGroupV_le hv j) hh

/-- **`DivLineAtV` from `DivLineOrdV`** (proved; a reduction). -/
theorem divLineAtV_of_ord (hO : DivLineOrdV hv) : DivLineAtV hv :=
  divLineAtV_of_gen (divLineGenV_of_ord hO)

/-- **`DivLineV` from `DivLineOrdV`** (proved; a reduction). -/
theorem divLineV_of_ord (hO : DivLineOrdV hv) : DivLineV hv :=
  divLineV_of_gen (divLineGenV_of_ord hO)

/-- **`VertexLineOpenV` from `DeltaXTwoGenEtV` and `DivLineOrdV`** (proved; a reduction, not a
proof of `VertexLineOpenV` outright). -/
theorem vertexLineOpenV_of_ord (h2 : DeltaXTwoGenEtV D v) (hO : DivLineOrdV hv) :
    VertexLineOpenV hv :=
  vertexLineOpenV_of_gen h2 (divLineGenV_of_ord hO)

/-- **`ThetaCommTempV` from `DivLineOrdV`** (proved; a reduction, not a proof of [EtTh]
Prop. 2.12(i)). Inputs: `NikolovSegalLCSClosed` (published), `DeltaXTwoGenEtV`, `PivCountable`,
`PivGalSurj` (Phase I debts of `Π_v`) and `DivLineOrdV` (proved from `PivCountable` and
`PivGalSurj`: `divLineOrdV`, WP-DOV, `MonoTheta/DecompOrdGauss.lean`). -/
theorem thetaCommTempV_of_ord (hNS : NikolovSegalLCSClosed.{0}) (h2 : DeltaXTwoGenEtV D v)
    (hc : PivCountable D v) (hs : PivGalSurj D v) (hO : DivLineOrdV hv) :
    ThetaCommTempV D v :=
  thetaCommTempV_of_gen hNS h2 hc hs (divLineGenV_of_ord hO)

/-- **`EtThCor219Cyc` at the theta class, with `ThetaCommTempV` from `DivLineOrdV`** (a
reduction, not a proof of [EtTh] Cor. 2.19(i)). Remaining inputs: `ThetaYddCompatV` (proved by
`thetaYddCompatV`), `TempSlimPiX` (published), `PivCountable`, `PivGalSurj`,
`NikolovSegalLCSClosed`, `DeltaXTwoGenEtV` and `DivLineOrdV` (proved from `PivCountable` and
`PivGalSurj`: `divLineOrdV`, WP-DOV, `MonoTheta/DecompOrdGauss.lean`). -/
theorem etThCor219Cyc_thetaClassV_of_ord {N : ℕ} [NeZero N] (h : ThetaYddCompatV hv)
    (hPX : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v))
    (hc : PivCountable D v) (hs : PivGalSurj D v) (hNS : NikolovSegalLCSClosed.{0})
    (h2 : DeltaXTwoGenEtV D v) (hO : DivLineOrdV hv) :
    EtThCor219Cyc hv N (thetaClassV hv N h) :=
  etThCor219Cyc_thetaClassV_of_gen h hPX hc hs hNS h2 (divLineGenV_of_ord hO)

end Genuine

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
