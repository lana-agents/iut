/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.DecompOrdGauss
import Iut.Util.SkipPremiseIndex

/-!
# IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`: cyclotomic rigidity at the theta class (WP-CYCR)

IUT III, Thm. 3.11 (iii)(c) (`references/iut3.txt`, l.9220–9240) compares `n,◦R` with the data
arising from "the projective system of mono-theta environments […] via the Kummer isomorphisms
and poly-isomorphisms of projective systems of mono-theta environments discussed in
Proposition 2.1, (ii), (iii)". At `v ∈ V^bad` these are the data (av)–(dv) of Thm. 2.2 (ii); by
IUT III Rem. 2.2.1 (i) (l.3771–3785), the projective system of mono-theta environments (cv)
"allows the reconstruction of the mono-theta-theoretic cyclotomic rigidity isomorphism
`(l · Δ_Θ) ⥲ Π_μ` [cf. [IUTchII], Proposition 1.5, (iii)] — i.e., not just the `Ẑ^×`-orbit of
this isomorphism!". The input of that reconstruction is [EtTh] Cor. 2.19 (i)
(`references/etth.txt`, l.3384–3410, "(Cyclotomic Rigidity)"): a "functorial group-theoretic
algorithm" constructing from a mod `N` mono-theta environment `M•` isomorphic to `M_N` the
subquotients `Π•|(l·Δ•_Θ) ⊆ …` and two splittings whose difference is an isomorphism of
cyclotomes `(l · Δ•_Θ) ⊗ (ℤ/Nℤ) ⥲ Π•_μ`, such that any isomorphism `M• ⥲ M_N` carries it to the
natural isomorphism determined by `s^alg`, `s^Θ`.

For the genuine `Π_v` this is the statement `MonoTheta.EtThCor219Cyc hv N x`
(`MonoTheta/GenuineRigidity.lean`; debts.txt `EtThCor219Cyc`) at `x = thetaClassV hv N hY`, the
theta class mod `N` of `Π_v` (its docstring states the **model caveat**: the inserted class is
`η̈^Θ` itself, not its `ℓ`-th root, so the resulting pairing `l·Δ_Θ ⊗ ℤ/N → μ_N` is `ℓ` times an
isomorphism, degenerate for `ℓ ∣ N`; a deviation from IUT I Def. 3.1 (e)). Since WP-DOV
(`MonoTheta/DecompOrdGauss.lean`) it is **proved** at the theta class for every `N`
(`MonoTheta.etThCor219Cyc_thetaClassV_of_pi`) from

* `ThetaYddCompatV hv` (proved, `thetaYddCompatV`; here the same explicit hypothesis `hY` as in the
  other `V^bad` conjuncts of `Thm311iii`),
* `PivCountable D v`, `PivGalSurj D v` (from `Phase1Hyp`, `h.1.pivCountable`, `h.1.pivGalSurj`),
* and three inputs that are **not** in `Phase1Hyp`:
  - `TateObject.TempSlimPiX` at `X̲_v` (debts.txt `TempSlimPiX`; [SemiAnbd] = [Mzk14] Example 3.10,
    last sentence: "both `Δ` and `Π` are temp-slim" for a smooth log curve over a finite extension
    of `ℚ_p`, `references/semianbd.txt`). Published; stated for tempered-fundamental-groups'
    `temperedPi1`, identified with André's `π₁^temp` by that dependency's (proved) Theorem A.
  - `NikolovSegalLCSClosed.{0}` (debts.txt `NikolovSegalLCSClosed`; Nikolov–Segal, Ann. of Math.
    165 (2007), checked against the arXiv abstract only, paper not in references/). Published; a
    statement about all topologically finitely generated profinite groups.
  - `DeltaXTwoGenEtV D v` (debts.txt `DeltaXTwoGenEtV`; [SGA1] Exp. XIII Cor. 2.12, numbering
    unchecked, SGA1 not in references/). **Published only modulo an identification that is not
    formalised**: the statement is about the étale `π₁` of `Spec R_{K̄_v}`, `R` the coordinate ring
    of the base change of `DGXv D v`, which is mathematically `E_v ⊗ K̄_v ∖ {O}`; SGA1 is about
    the curve. So it is **not a verbatim published statement**.

## Design choice: an implication inside `Thm311iii`, not a new conjunct of `Phase1Hyp`

Because `DeltaXTwoGenEtV` is not verbatim published (and `NikolovSegalLCSClosed` is checked only
against an abstract), the three inputs are **not** added to `Phase1Hyp`, whose conjuncts are the
inputs of the rest of `thm311`. Instead the new conjunct `Thm311iiicCycV hv hY` of the `V^bad`
part of `Thm311iii` is the **implication** "the three inputs at `v` ⇒ cyclotomic rigidity at the
theta class for all `N`", proved under `Phase1Hyp` (which supplies `PivCountable`, `PivGalSurj`).
So the hypotheses under which the cyclotomic rigidity is proved are visible in the statement, and
`thm311`'s hypothesis is unchanged. The bundle `Phase1HypCyc` (`Multiradial/Thm311.lean`) collects
the three inputs for all `v ∈ V^bad` and `thm311_cyc` states the unconditional form under
`Phase1Hyp D ∧ Phase1HypCyc D`.

**Vacuity caveat.** The implication is vacuously true if one of the three inputs fails at `v`.
`TempSlimPiX` and `NikolovSegalLCSClosed` are published theorems; `DeltaXTwoGenEtV` is expected
true (SGA1 plus the unformalised identification), not proved.

## What this is not

* Not the reconstruction of `Π_μ` and of `(l·Δ_Θ) ⥲ Π_μ` from an abstract projective system of
  mono-theta environments (the statement is about `envD hv N (thetaClassV hv N hY)` and all
  environments isomorphic to it, one `N` at a time; the compatibility over `N`, [EtTh] Cor. 2.19
  (ii) discrete rigidity, is not stated).
* Not an upgrade of WP-GAPJ's torsion limit `lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)` to `Π_μ ⊗ ℚ/ℤ`: at the
  theta class `η̈^Θ` (not its `ℓ`-th root, model caveat) the cyclotomic rigidity pairing is `ℓ`
  times an isomorphism `l·Δ_Θ ⊗ ℤ/N ≅ μ_N`, so it does not identify `μ_N(Ω_v)` with a
  group-theoretic cyclotome of `Π_v` for `ℓ ∣ N`; even for `ℓ ∤ N` the surjectivity of the pairing
  (Weil pairing) and the compatibility over `N` are not formalised. The Kummer classes of
  WP-GAP2/GAP3/GAPJ keep the field-theoretic `μ(K_v)`, `μ(Ω)`.
-/

noncomputable section

namespace Iut.Multiradial.Kummer

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip Iut.Multiradial.MonoTheta
  NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-- **IUT III Thm. 3.11 (iii)(c) at `v ∈ V^bad`: cyclotomic rigidity at the theta class**
(WP-CYCR; [EtTh] Cor. 2.19 (i) for the mono-theta environment `envD hv N (thetaClassV hv N h)` of
the genuine `Π_v`, every `N ≥ 1`), **under** the three inputs `NikolovSegalLCSClosed.{0}`
(published), `TempSlimPiX` at `X̲_v` (published, [SemiAnbd] Ex. 3.10) and `DeltaXTwoGenEtV D v`
(published [SGA1] XIII 2.12 only modulo an unformalised identification, **not verbatim**): an
implication, vacuous if an input fails. The conclusion is the named statement `EtThCor219Cyc`
(debts.txt), which is substantive (it quantifies over all mono-theta environments isomorphic to
`envD` and pins the algorithmic relation `MonoThetaEnv.IsCyc` (the paper's isomorphism of
cyclotomes) to `s^alg(l) ↦ x(l)⁻¹`); it is not true by definition. Model caveat: for `x = η̈^Θ`
(not its `ℓ`-th root) the pairing is `ℓ` times an isomorphism (`EtThCor219Cyc` docstring). The
conclusion is weaker than [EtTh] Cor. 2.19 (i): `EtThCor219Cyc` identifies the algorithm's relation
`IsCyc` with `s^alg(l) ↦ x(l)⁻¹`, but does not assert that it is an isomorphism of cyclotomes. At
`x = η̈^Θ` this map is `ℓ` times an isomorphism, so for `ℓ ∣ N` it is not one, and for `ℓ ∤ N`
bijectivity is not stated either. -/
def Thm311iiicCycV (h : ThetaYddCompatV hv) : Prop :=
  NikolovSegalLCSClosed.{0} →
    TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v) →
    DeltaXTwoGenEtV D v →
    ∀ (N : ℕ) [NeZero N], EtThCor219Cyc hv N (thetaClassV hv N h)

/-- **`Thm311iiicCycV`** from `ThetaYddCompatV hv` and the debts `PivCountable D v`,
`PivGalSurj D v` (WP-DOV's `etThCor219Cyc_thetaClassV_of_pi`, which goes through WP-CYC's
reduction `etThCor219Cyc_thetaClassV_of`, WP-TCT/WP-DLO's `thetaCommTempV_of_decomp` and WP-DOV's
`decompOrdV`). A pass-through: all the content is in those results. -/
theorem thm311iiicCycV (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    Thm311iiicCycV hv h :=
  fun hNS hPX h2 _ _ => etThCor219Cyc_thetaClassV_of_pi hv h hPX hc hs hNS h2

end Iut.Multiradial.Kummer

end

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
