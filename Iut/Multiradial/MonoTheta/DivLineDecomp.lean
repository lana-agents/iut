/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.DivLineOrd
import Iut.Util.SkipPremiseIndex

/-!
# `DivLineOrdV` without tempered groups: the order of `σ(Q_N) − Q_N` (MR30 Phase I, WP-DLO)

WP-DLG (`MonoTheta/DivLineOrd.lean`) reduced the line statement of the cyclotomic-rigidity chain
to the named `DivLineOrdV hv`: for some base point `V'` of `Ω_v` over `O_v` and some change of
base point `η : F_{Vv} ≅ F_{V'}`, for every `j` some `h` in the geometric decomposition group
`geomDecomp V'` with `N_j ≤ orderOf ρ_{N_j}(p̃)`, where `N_j = 2(j+1)`, `ρ_N = divHomV D v N`
(`σ ↦ σ(Q_N) − Q_N` on `Δ_X`) and `p̃ = c⁻¹ h c` is `h` moved along `η` (`c = transportPi η`).

## The conjugation `c` does not matter (proved)

* **`divCoc_conj`** (generic, any elliptic `E` over a field of characteristic `0`): for `σ ∈ H_X`
  and `h` fixing every element of `Ω` algebraic over `K`,
  `(σ⁻¹hσ)(Q_N) − Q_N = σ⁻¹(h(Q_N) − Q_N)` (the cocycle identity, `h` fixing the `N`-torsion
  `σ(Q_N) − Q_N`).
* **`orderOf_divFam_vertexDelta`** (generic): for **every** `η` and every `h ∈ geomDecomp V'`,
  `orderOf ρ_N(p̃) = addOrderOf (h(Q_N) − Q_N)` (`σ⁻¹` acts on `E(Ω)` by an injective additive
  map). So the order in `DivLineOrdV` depends on `h` only through the Galois element `h` of `Ω`,
  not on `η`, the tempered group or the quotient `Π_X̲ → Π_X`.

## The named statement `DecompOrdV` (no published source; PROVED by WP-DOV)

**`DecompOrdV hv`**: some valuation subring `V'` of `Ω_v` over `O_v` such that for every `j` some
`h ∈ geomDecomp V'` (an automorphism of `Ω_v` in `H` of `X̲_v`, fixing the coordinate ring `R`
of `X̲_v` and `K̄_v`, with `h(V') = V'`) moves `Q_{N_j}` by a point of additive order `≥ N_j`.
It mentions only `Ω_v`, a valuation ring of it, the Galois action and the division points
`Q_N` (`Genuine.divSys`); no fibre functor, no tempered group, no `η`.

* **`divLineOrdV_of_decomp`** (proved): `PivCountable D v → PivGalSurj D v → DecompOrdV hv →
  DivLineOrdV hv`. The two `Π_v` debts give `η : F_{Vv} ≅ F_{V'}` for the `V'` of `DecompOrdV`
  (`nonempty_fibreIso_V`); `Vv D v` itself is tfg's unspecified `Classical.choose` extension of
  `O_v`, so without them nothing is known about its decomposition group. All consumers of
  `DivLineOrdV` (`thetaCommTempV_of_ord`, `etThCor219Cyc_thetaClassV_of_ord`) already take
  `PivCountable` and `PivGalSurj`, so **`DecompOrdV` replaces `DivLineOrdV`** as the only
  unpublished input of this chain without adding a debt (`thetaCommTempV_of_decomp`,
  `etThCor219Cyc_thetaClassV_of_decomp`). `DecompOrdV` itself is **proved** by WP-DOV
  (`decompOrdV`, `MonoTheta/DecompOrdGauss.lean`, no named hypothesis), so `DivLineOrdV` follows
  from `PivCountable` and `PivGalSurj` alone (`divLineOrdV`).

* **`decompOrdV_of_divLineOrdV`** (proved; converse, no `Π_v` input): the `V'`, `h` of
  `DivLineOrdV` witness `DecompOrdV` (`exists_decomp_of_ord`, by `orderOf_divFam_vertexDelta`).
  Hence **`decompOrdV_iff_divLineOrdV`**: given `PivCountable D v` and `PivGalSurj D v`,
  `DecompOrdV hv ↔ DivLineOrdV hv`. The reduction of WP-DLO loses nothing.

**A necessary condition that holds (WP-DOV check).** An `h ∈ geomDecomp V'` lies in `H` of
`X̲_v = (E, ℓ, M, false)`, i.e. `h(Q_ℓ) − Q_ℓ ∈ M` (`Genuine.Hgp`). For `ℓ ∣ N` we have
`(N/ℓ)•(h(Q_N) − Q_N) = h(Q_ℓ) − Q_ℓ`, so order `N` forces `h(Q_ℓ) − Q_ℓ` to be a generator of
`M`. This is compatible with the Gauss-point picture below only because `M` is the graph line
`μ_ℓ` of the Tate structure (`IsThetaRootModel`, a condition of the Θ-data at `v ∈ V^bad`,
`MonoTheta/ThetaRootV.lean`): the expected `h` moves every `Q_N` by a point of `μ_N`. Had `M`
been a line other than `μ_ℓ`, the Gauss-point route would fail at the levels `N_j` divisible by
`ℓ` (not formalised).

**Why `DecompOrdV` is expected true** (nothing of this is formalised): take `V'` over the Gauss
(type-II) point `|u| = 1` of the skeleton circle of the Tate curve `E_v^{an} = 𝔾_m^{an}/q^ℤ`
(`u` the Tate parameter). The `N²` points `[N]^{-1}` of it lie on the circle,
`|u| = |q|^{k/N}`, `k = 0, …, N − 1`, each of local degree `N`; the stabiliser in `E[N]` of the
point `|u| = 1` is `μ_N` (`u ↦ ζu`), cyclic of order `N`; and the decomposition group of `V'`
maps onto the stabiliser (transitivity of `Gal(L_N/L_X)` on the extensions of the valuation).
For `p ∤ N` this is visible on residue fields (`k̃(ū^{1/N}) / k̃(ū)` has group `μ_N`); for `p | N`
the residue extension is inseparable and the count needs the fundamental inequality.
**The Gauss-point heuristic for `X̲_v`.** `Ω_v` is an algebraic closure of `K_v(E)` and the
decomposition group in question is that of `Gal(Ω_v / K̄_v(E))`; for `σ` geometric,
`σ ∈ H` of `X̲_v` iff `σ(Q_ℓ) − Q_ℓ ∈ μ_ℓ`. Over a type-II point of the skeleton circle every
element of the decomposition group moves `Q_N` by a point of the stabiliser `μ_N`, so it lies in
`H` of `X̲_v` as soon as it moves `Q_ℓ` into `μ_ℓ`, which it does; the image of the geometric
decomposition group of `V'` in `E[N]` should be all of `μ_N` (`u^{1/N} ↦ ζ_N u^{1/N}`).
This route is formalised in WP-DOV (`MonoTheta/DecompOrdGauss.lean`): embed `K_v(E)` into the
completion `C`
of `Frac(K̄_v[w^ℚ])` with the Gauss norm, by the Tate parametrisation at the generic unit `w`
(`x ↦ X(w)`, `y ↦ Y(w)` in the model `E_q`); extend to `ι : Ω_v → C̄`, put
`V' = {z : ‖ι z‖ ≤ 1}` (spectral norm); the isometric automorphism `w^r ↦ χ(r) w^r` of `C`
(`χ : ℚ → μ_∞`, `χ(1) = 1`, `χ(1/N)` primitive) fixes `X(w)`, `Y(w)`, hence pulls back to some
`h ∈ geomDecomp V'` with `ι(h(Q_N) − Q_N) = X,Y-point of χ(1/N)`, of order `N`.

**Proved as formalised** (WP-DOV, `decompOrdV`): for the genuine `geomDecomp` inside
continuous-kummer-theory's `H` of `X̲_v` and the chosen division points `Q_N` of `Genuine.divSys`.
The heuristic statements above about stabilisers and residue fields are **not** formalised; the
proof constructs `V'` and `h` directly.

**Inputs actually used.** `divLineOrdV_of_decomp` uses `DecompOrdV`, `PivCountable D v` and
`PivGalSurj D v` (the latter two only to obtain some `η` to the `V'` of `DecompOrdV`); the order
computation uses only that `η`'s transport element `c` lies in `Π_X̲` (any `c` works).
-/

open CategoryTheory TemperedFundamentalGroups TemperedFundamentalGroups.Kummer Pi1.Orbifold
  AffOrbicurve KummerTheory KummerTheory.Curve WeierstrassCurve

noncomputable section

universe u

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField
  Iut.Anabelian Iut.Anabelian.Genuine Iut.EtaleTheta.DivCocycle Iut.EtaleTheta.CoordChange

attribute [local instance] Classical.propDecidable

section Generic

variable {K : Type u} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]

local notation "Gx" => Ω E ≃ₐ[K₀ K (xG E)] Ω E

/-- **The cocycle under conjugation** (proved): for `σ ∈ H_X` and `h` fixing every element of `Ω`
integral over `K`, `(σ⁻¹hσ)(Q_ℓ) − Q_ℓ = σ⁻¹(h(Q_ℓ) − Q_ℓ)`. -/
theorem divCoc_conj {ℓ : ℕ} (hℓ : 0 < ℓ) {σ : Gx} (hσ : σ ∈ (dataXG E).H) {h : Gx}
    (hh : ∀ z : Ω E, IsIntegral K z → h z = z) :
    divCoc E ℓ (σ⁻¹ * h * σ) = act E (galHom E σ⁻¹) (divCoc E ℓ h) := by
  have hT : act E (galHom E h) (divCoc E ℓ σ) = divCoc E ℓ σ :=
    act_torsion_of_fix E hℓ hh (nsmul_divCoc E hℓ hσ)
  have h1 : act E (galHom E σ) (Qpt E ℓ) = Qpt E ℓ + divCoc E ℓ σ := by
    rw [divCoc]; abel
  have h2 : act E (galHom E h) (Qpt E ℓ) = Qpt E ℓ + divCoc E ℓ h := by
    rw [divCoc]; abel
  have key : act E (galHom E σ⁻¹) (Qpt E ℓ) + act E (galHom E σ⁻¹) (divCoc E ℓ σ) =
      Qpt E ℓ := by
    rw [← map_add, ← h1, ← act_mul, ← map_mul, inv_mul_cancel, map_one, act_one]
  have hL : divCoc E ℓ (σ⁻¹ * h * σ) =
      act E (galHom E (σ⁻¹ * h * σ)) (Qpt E ℓ) - Qpt E ℓ := rfl
  rw [hL, map_mul, map_mul, act_mul, act_mul, h1, map_add, h2, hT, map_add, map_add]
  generalize act E (galHom E σ⁻¹) (Qpt E ℓ) = a at key ⊢
  rw [← key]
  abel

omit [E.IsElliptic] in
/-- `σ` acts injectively on `E(Ω)`. -/
theorem act_injective (σ : Gx) : Function.Injective (act E (galHom E σ)) := by
  intro P P' hPP
  have h := congrArg (act E (galHom E σ⁻¹)) hPP
  rwa [← act_mul, ← act_mul, ← map_mul, inv_mul_cancel, map_one, act_one, act_one] at h

variable {E} {D₁ : GaloisData K (xG E)}

omit [E.IsElliptic] in
/-- Geometric elements of `H` (trivial image in `G_K`) fix every element integral over `K`
(for any Galois data; as `DivCocycle.fix_of_hToGk`). -/
theorem fix_of_hToGk' {σ : D₁.H} (hσ : hToGk D₁ σ = 1) (z : Ω E) (hz : IsIntegral K z) :
    (σ : Gx) z = z := by
  have hmem : z ∈ kbar K (Ω E) := (mem_algebraicClosure_iff').2 hz
  have h := algebraMap_hToGk_apply D₁ σ ⟨z, hmem⟩
  rw [hσ] at h
  exact h.symm

variable (hH : D₁.H ≤ (dataXG E).H) (hHL : D₁.HL ≤ (dataXG E).HL) (O : ValuationSubring K)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)
  {V' : ValuationSubring (Ω E)} (hV' : V'.comap (algebraMap K (Ω E)) = O)
  (η : tempFibre O D₁.R D₁.A V hV ≅ tempFibre O D₁.R D₁.A V' hV')

set_option maxHeartbeats 800000 in
-- unfolding `vertexDelta` and `coverDeltaMap` to representatives is slow
set_option synthInstance.maxHeartbeats 400000 in
-- `DivisionMonoid (Pi D₁)` is slow to find
/-- **The order of `ρ_n(p̃)` does not depend on `η`** (proved, generic): for every change of base
point `η` and every `h ∈ geomDecomp V'`, `orderOf ρ_n(c⁻¹hc) = addOrderOf (h(Q_n) − Q_n)`
(`divCoc_conj`, `act_injective`). -/
theorem orderOf_divFam_vertexDelta (h : geomDecomp D₁ V') {n : ℕ} (hn : 0 < n) :
    orderOf (divFam E n (coverDeltaMap hH hHL (vertexDelta O hV hV' η h))) =
      addOrderOf (divCoc E n ((h : D₁.H) : Gx)) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨σ, hσ⟩ := QuotientGroup.mk_surjective (transportPi D₁ O V hV V' hV' η)
  have hpi : (coverDeltaMap hH hHL (vertexDelta O hV hV' η h) : Pi (dataXG E)) =
      ((Subgroup.inclusion hH (σ⁻¹ * (h : D₁.H) * σ) : (dataXG E).H) : Pi (dataXG E)) := by
    rw [coe_coverDeltaMap]
    change coverPiMap hH hHL ((transportPi D₁ O V hV V' hV' η)⁻¹ * ((h : D₁.H) : Pi D₁) *
      (transportPi D₁ O V hV V' hV' η)⁻¹⁻¹) = _
    rw [inv_inv, ← hσ]
    rfl
  have hval : Multiplicative.toAdd (divFam E n (coverDeltaMap hH hHL (vertexDelta O hV hV' η h)))
      = act E (galHom E (σ : Gx)⁻¹) (divCoc E n ((h : D₁.H) : Gx)) := by
    rw [divFam, dif_neg hn.ne', divCocHom_apply, hpi, divCocPi_mk E hn]
    exact divCoc_conj E hn (hH σ.2) (fix_of_hToGk' h.2.2)
  refine (orderOf_ofAdd_eq_addOrderOf
    (Multiplicative.toAdd (divFam E n (coverDeltaMap hH hHL (vertexDelta O hV hV' η h))))).trans ?_
  rw [hval]
  exact addOrderOf_injective _ (act_injective E _) _

/-- **The order statement from the decomposition statement, at any base point isomorphic to all
others** (proved, generic): if the fibre functor at `V` is isomorphic to the one at every `V'`
over `O`, an `h ∈ geomDecomp V'` with `addOrderOf (h(Q_n) − Q_n) ≥ n` gives
`orderOf ρ_n(p̃) ≥ n` for every `η` (`orderOf_divFam_vertexDelta`). -/
theorem exists_ord_of_decomp
    (hiso : ∀ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O),
      Nonempty (tempFibre O D₁.R D₁.A V hV ≅ tempFibre O D₁.R D₁.A V' hV'))
    (hd : ∃ (V' : ValuationSubring (Ω E)) (_ : V'.comap (algebraMap K (Ω E)) = O),
      ∀ j : ℕ, ∃ h : geomDecomp D₁ V',
        2 * (j + 1) ≤ addOrderOf (divCoc E (2 * (j + 1)) ((h : D₁.H) : Gx))) :
    ∃ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O)
      (η : tempFibre O D₁.R D₁.A V hV ≅ tempFibre O D₁.R D₁.A V' hV'),
      ∀ j : ℕ, ∃ h : geomDecomp D₁ V', 2 * (j + 1) ≤
        orderOf (divFam E (2 * (j + 1)) (coverDeltaMap hH hHL (vertexDelta O hV hV' η h))) := by
  obtain ⟨V', hV', hd⟩ := hd
  obtain ⟨η⟩ := hiso V' hV'
  refine ⟨V', hV', η, fun j => (hd j).imp fun h hh => ?_⟩
  rw [orderOf_divFam_vertexDelta hH hHL O hV hV' η h (Nat.mul_pos two_pos j.succ_pos)]
  exact hh

/-- **The decomposition statement from the order statement** (proved, generic; the converse of
`exists_ord_of_decomp`, with no hypothesis on fibre functors): an `η` and `h ∈ geomDecomp V'`
with `orderOf ρ_n(p̃) ≥ n` give `addOrderOf (h(Q_n) − Q_n) ≥ n` for the same `V'` and `h`
(`orderOf_divFam_vertexDelta`). -/
theorem exists_decomp_of_ord
    (ho : ∃ (V' : ValuationSubring (Ω E)) (hV' : V'.comap (algebraMap K (Ω E)) = O)
      (η : tempFibre O D₁.R D₁.A V hV ≅ tempFibre O D₁.R D₁.A V' hV'),
      ∀ j : ℕ, ∃ h : geomDecomp D₁ V', 2 * (j + 1) ≤
        orderOf (divFam E (2 * (j + 1)) (coverDeltaMap hH hHL (vertexDelta O hV hV' η h)))) :
    ∃ (V' : ValuationSubring (Ω E)) (_ : V'.comap (algebraMap K (Ω E)) = O),
      ∀ j : ℕ, ∃ h : geomDecomp D₁ V',
        2 * (j + 1) ≤ addOrderOf (divCoc E (2 * (j + 1)) ((h : D₁.H) : Gx)) := by
  obtain ⟨V', hV', η, ho⟩ := ho
  refine ⟨V', hV', fun j => (ho j).imp fun h hh => ?_⟩
  rwa [orderOf_divFam_vertexDelta hH hHL O hV hV' η h (Nat.mul_pos two_pos j.succ_pos)] at hh

end Generic

section Genuine

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-- **Named statement `DecompOrdV`** (no published source in this form; **PROVED** by WP-DOV:
`decompOrdV`, `MonoTheta/DecompOrdGauss.lean`, for `V'` the valuation ring of the Gauss point of the
Tate curve; see the module docstring): some valuation subring `V'` of `Ω_v` over `O_v` such that
for every `j`
some element `h` of the geometric decomposition group of `V'` (inside `H` of `X̲_v`: fixing the
coordinate ring of `X̲_v` and `K̄_v`, with `h(V') = V'`) moves the division point `Q_{N_j}`
(`N_j = 2(j+1)`) by a point of additive order at least `N_j`. No fibre functor, tempered group or
change of base point enters. -/
def DecompOrdV (_hv : v ∈ D.VBad) : Prop :=
  ∃ (V' : ValuationSubring (OmV D v))
    (_ : V'.comap (algebraMap (Kv D v) (OmV D v)) = canonicalValuationSubring (Kv D v)),
    ∀ j : ℕ, ∃ h : geomDecomp (DGv D v) V', 2 * (j + 1) ≤
      addOrderOf (divCoc (Xv D v).E (2 * (j + 1))
        ((h : (DGv D v).H) : OmV D v ≃ₐ[K₀ (Kv D v) (xG (Xv D v).E)] OmV D v))

variable {hv : v ∈ D.VBad}

/-- **`DivLineOrdV` from `DecompOrdV`** (proved; a reduction, not a proof of `DivLineOrdV`):
`PivCountable`, `PivGalSurj` give `η : F_{Vv} ≅ F_{V'}` (`nonempty_fibreIso_V`), and the order
does not depend on `η` (`exists_ord_of_decomp`). -/
theorem divLineOrdV_of_decomp (hc : PivCountable D v) (hs : PivGalSurj D v)
    (hd : DecompOrdV hv) : DivLineOrdV hv :=
  exists_ord_of_decomp (DGv_H_le (D := D) (v := v)) DGv_HL_le _ (Vv_comap D v)
    (fun V' hV' => nonempty_fibreIso_V V' hV' hc hs) hd

/-- **`DecompOrdV` from `DivLineOrdV`** (proved; no `Π_v` input is needed in this direction:
`exists_decomp_of_ord`). Together with `divLineOrdV_of_decomp`: given `PivCountable D v` and
`PivGalSurj D v`, `DecompOrdV hv ↔ DivLineOrdV hv` (`decompOrdV_iff_divLineOrdV`). -/
theorem decompOrdV_of_divLineOrdV (ho : DivLineOrdV hv) : DecompOrdV hv :=
  exists_decomp_of_ord (DGv_H_le (D := D) (v := v)) DGv_HL_le _ (Vv_comap D v) ho

/-- **`DecompOrdV ↔ DivLineOrdV` given the `Π_v` inputs** (proved: `divLineOrdV_of_decomp`,
`decompOrdV_of_divLineOrdV`). So the reduction of WP-DLO loses nothing. -/
theorem decompOrdV_iff_divLineOrdV (hc : PivCountable D v) (hs : PivGalSurj D v) :
    DecompOrdV hv ↔ DivLineOrdV hv :=
  ⟨divLineOrdV_of_decomp hc hs, decompOrdV_of_divLineOrdV⟩

/-- **`ThetaCommTempV` from `DecompOrdV`** (proved; a reduction, not a proof of [EtTh]
Prop. 2.12(i)). Inputs: `NikolovSegalLCSClosed` (published), `DeltaXTwoGenEtV`, `PivCountable`,
`PivGalSurj` (Phase I debts of `Π_v`) and `DecompOrdV` (proved: `decompOrdV`; see
`thetaCommTempV_of_pi`, `MonoTheta/DecompOrdGauss.lean`). -/
theorem thetaCommTempV_of_decomp (hNS : NikolovSegalLCSClosed.{0}) (h2 : DeltaXTwoGenEtV D v)
    (hc : PivCountable D v) (hs : PivGalSurj D v) (hd : DecompOrdV hv) :
    ThetaCommTempV D v :=
  thetaCommTempV_of_ord hNS h2 hc hs (divLineOrdV_of_decomp hc hs hd)

/-- **`EtThCor219Cyc` at the theta class, with `ThetaCommTempV` from `DecompOrdV`** (a
reduction, not a proof of [EtTh] Cor. 2.19(i)). Remaining inputs: `ThetaYddCompatV` (proved by
`thetaYddCompatV`), `TempSlimPiX` (published), `PivCountable`, `PivGalSurj`,
`NikolovSegalLCSClosed`, `DeltaXTwoGenEtV` and `DecompOrdV` (proved: `decompOrdV`; see
`etThCor219Cyc_thetaClassV_of_pi`). -/
theorem etThCor219Cyc_thetaClassV_of_decomp {N : ℕ} [NeZero N] (h : ThetaYddCompatV hv)
    (hPX : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v))
    (hc : PivCountable D v) (hs : PivGalSurj D v) (hNS : NikolovSegalLCSClosed.{0})
    (h2 : DeltaXTwoGenEtV D v) (hd : DecompOrdV hv) :
    EtThCor219Cyc hv N (thetaClassV hv N h) :=
  etThCor219Cyc_thetaClassV_of_ord h hPX hc hs hNS h2 (divLineOrdV_of_decomp hc hs hd)

end Genuine

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
