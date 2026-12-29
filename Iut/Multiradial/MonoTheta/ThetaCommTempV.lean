/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.ThetaCommTop
import Iut.Multiradial.MonoTheta.GenuineCyc
import Iut.Util.SkipPremiseIndex

/-!
# `ThetaCommTempV` reduced to density, Nikolov–Segal, finite generation and a vertex line
(MR30 Phase I, WP-TCT)

`ThetaCommTempV D v` (`MonoTheta/GenuineCyc.lean`) is `CoverCommTemp` for the cover
`X̲_v → X_v` at `v ∈ V^bad`, i.e. `l·Δ_Θ = [Δ_X̲^Θ, Δ_X̲^Θ] ⊆ [(Δ^tp_X̲)^Θ, (Δ^tp_X̲)^Θ]` in
`Δ_X^Θ = Δ_X/[[Δ_X, Δ_X], Δ_X]`. Since WP-CYC3 it is the only input of `EtThCor219Cyc` at the
theta class, besides `TempSlimPiX`, `PivCountable` and `PivGalSurj` (`ThetaYddCompatV` is proved,
`thetaYddCompatV`), that is not proved.

**`thetaCommTempV_of_top`** (proved) derives it from:

* `NikolovSegalLCSClosed` (**published**; Nikolov–Segal, Ann. of Math. 165 (2007), 171–238,
  arXiv:math/0604399, abstract: "in every finitely generated profinite group, each term of the
  lower central series is closed"; the paper is not in references/, checked against the abstract
  only). A statement about all profinite groups (universe `0`), not about the Θ-data; used for
  `γ_3(Δ_X) = [[Δ_X, Δ_X], Δ_X]`.
* `DeltaXFinGenV D v` (**published for the étale fundamental group**): the geometric group
  `Δ_X` of `X_v = E_v ∖ {O}` (`deltaPi (DGXv D v)`) is topologically finitely generated. Source:
  SGA 1, Exp. XIII, Cor. 2.12 (the prime-to-`p` fundamental group of a smooth curve of genus `g`
  minus `n` points over an algebraically closed field of characteristic `p` is the prime-to-`p`
  completion of the group with `2g + n` generators and one relation; in characteristic `0`, here
  `K̄_v`, this is the full `π₁`, so `Δ_X` is free profinite of rank `2`); SGA 1 is not in
  references/, the statement is quoted from memory. **Model caveat**: `deltaPi (DGXv D v)` is the
  Galois-theoretic model `Ker(Gal(Ω/L_X)/⟨⟨inertia⟩⟩ ↠ G_{K_v})` of continuous-kummer-theory;
  that it is the étale `π₁(X_{K̄_v})` is not proved in the stack (it is the Galois theory of the
  maximal extension of the function field unramified over `X_v`). Possibly false as formalised
  only through that model gap.
* `TempDenseV D v` (**published for André's tempered group**): the image of the geometric
  tempered group `Δ^tp_X̲ = Ker(Π_v ↠ G_{K_v})` in the profinite `Δ_X̲` is dense. Source:
  [SemiAnbd] §6, references/semianbd.txt l.3440–3446: "we shall write `Π_{X_K} = (Π^temp_{X_K})^∧`;
  `Δ_X = (Δ^temp_X)^∧`" (`∧` the profinite completion; tempered group of [André] §4), and the
  image of a group in its profinite completion is dense. **Model caveat** (as for all of tfg's
  `Π_v`, `MonoTheta/GenuineRigidity.lean`): tfg's `temperedPi1` and the map `tempToPi` are not
  checked to be André's group and the completion map; possibly false as formalised.
* `TempVertexLineV hv` (**no published source; possibly false as formalised**): `CoverVertexLine`
  for `PY = Π^tp_Y̲` (`piYTemp hv`): a compact commutative subgroup `P` of `Δ_X^Θ` inside the
  image of `Δ^tp_X̲` such that the image of `Δ^tp_Y̲ = Δ^tp_X̲ ∩ Ker χ_v` lies in `P · Z(Δ_X^Θ)`.
  Expected true by the description of the tempered group of the Tate curve as the tempered
  fundamental group of a graph of profinite groups ([André] §4; [SemiAnbd] Ex. 3.10, §3): the
  graph coordinate of `Δ^tp_Y̲` is trivial, so modulo the centre its image is the `Ẑ(1)`-line
  `T(𝔾_m) ⊆ Δ_X^{ab}` of the Tate uniformisation, which the image of one vertex group (the
  profinite fundamental group of a component, its two node loops mapping to `±` a generator of
  that line and its cusp loops into `[Δ_X, Δ_X]`) fills; the image of a vertex group is then
  commutative (its generators commute modulo the centre and pairwise by class `2`). None of this
  is formalised: tfg has no vertex groups of `Π^tp`, and the identification of `Δ_X^{ab}` with the
  Tate module is not in the stack. This is the remaining **coordinate** content of WP-CYC3's
  analysis (b); the Weil pairing (a) and the continuity (c) are **not** needed any more.
  **WP-VLINE** (`MonoTheta/TempVertexGal.lean`): the candidate for `P` that tfg's model offers is
  the image `vertexGal η` of the geometric decomposition group of a base point `V'`, moved to
  `Vv` along `η`; it is proved compact, inside the image of `Δ^tp_X̲` and inside the image of
  `Δ^tp_Y̲`. `TempVertexLineV` follows from the named, unpublished `TempVertexGalV`
  (commutativity of `vertexGal η` and the covering condition for some `V'`, `η`;
  `tempVertexLineV_of_gal`). Neither is proved.
* `PivCountable D v`, `PivGalSurj D v` (Phase I debts of `Π_v`, unchanged): they give, with
  tfg's Theorem B (`exists_chiTemp_ne_one`), the geometric `δ` of normalised graph character `1`
  (`exists_normChar_geom`, WP-CYC3), so that `Δ^tp_X̲ = δ^ℤ · Δ^tp_Y̲`.

Proof (generic, `Env/ThetaCommTop.lean`): `[[Δ_X, Δ_X], Δ_X] = γ_3(Δ_X)` is closed
(Nikolov–Segal), so `Δ_X^Θ` is Hausdorff; the image of `[Δ^tp_X̲, Δ^tp_X̲]` is
`{⁅p, δ̄⁆ | p ∈ P}` (class `2`), compact, hence closed; by density and continuity of the
commutator it contains `[Δ_X̲^Θ, Δ_X̲^Θ]`.

Inputs actually used: `thetaCommTempV_of_top` uses `Π_v` only through tfg's `temperedPi1` of
`DGv D v` at `Vv D v`, its augmentation, `chiTemp hv` (the Tate data of `v`), the Galois data
`DGXv D v` of `X_v` and the cover maps `DGv_H_le`, `DGv_HL_le`. **This is a reduction, not a
proof of [EtTh] Prop. 2.12(i)**; `ThetaCommTempV` keeps its debt line, now with these inputs.
-/

open scoped commutatorElement

open CategoryTheory TemperedFundamentalGroups Pi1.Orbifold KummerTheory KummerTheory.Curve

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-! ### Named statements (see `scripts/debts.txt`) -/

variable (D v) in
/-- **Named debt `DeltaXFinGenV`** (published for the étale `π₁`: SGA 1, Exp. XIII, Cor. 2.12,
characteristic `0`; quoted from memory, not in references/): the geometric fundamental group
`Δ_X = deltaPi (DGXv D v)` of `X_v = E_v ∖ {O}` is topologically finitely generated (it is free
profinite of rank `2`). Model caveat: `deltaPi` is continuous-kummer-theory's Galois-theoretic
model, not proved to be the étale `π₁(X_{K̄_v})`. -/
def DeltaXFinGenV : Prop :=
  ∃ s : Finset (deltaPi (DGXv D v)),
    Dense (Subgroup.closure (s : Set (deltaPi (DGXv D v))) : Set (deltaPi (DGXv D v)))

variable (D v) in
/-- **Named debt `TempDenseV`** (published for André's tempered group: [SemiAnbd] §6,
references/semianbd.txt l.3440–3446, "`Δ_X = (Δ^temp_X)^∧`", citing [André] §4): the image of
the geometric tempered group `Δ^tp_X̲ = Ker(Π_v ↠ G_{K_v})` in the profinite `Δ_X̲` is dense.
For tfg's model `temperedPi1`/`tempToPi`, not checked to be André's. Status: expected true
for tfg's model, not verified; possibly false as formalised. WP-VLINE: it implies, with
`PivCountable`, `PivGalSurj`, the arithmetic density `PivTempDense` at every base point (WP-PSI4),
which is therefore no longer a named debt (`pivTempDense_of_tempDenseV`,
`MonoTheta/TempDenseBasePoint.lean`). -/
def TempDenseV : Prop :=
  DenseRange (tempToDelta (D₁ := DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v)
    (Vv_comap D v))

/-- **Named debt `TempVertexLineV`** (NO published source in this form; expected true, POSSIBLY
FALSE as formalised): `CoverVertexLine` for the cover `X̲_v → X_v` and `PY = Π^tp_Y̲`: a compact
commutative subgroup of `Δ_X^Θ` inside the image of `Δ^tp_X̲` containing, modulo the centre, the
image of `Δ^tp_Y̲`. Why expected true (the image of a vertex group of `Δ^tp_Y̲` fills the
`Ẑ(1)`-line of the Tate uniformisation): module docstring. Adapted from the description of the
tempered group of the Tate curve ([André] §4, [SemiAnbd] Ex. 3.10); not formalised (tfg has no
vertex groups). WP-VLINE: implied by `TempVertexGalV` (`tempVertexLineV_of_gal`,
`MonoTheta/TempVertexGal.lean`; there `P` is a moved geometric decomposition group, proved
compact and inside the image of `Δ^tp_X̲`), not proved. -/
def TempVertexLineV (hv : v ∈ D.VBad) : Prop :=
  CoverVertexLine (DGv_H_le (D := D) (v := v)) DGv_HL_le (canonicalValuationSubring (Kv D v))
    (Vv D v) (Vv_comap D v) (piYTemp hv)

/-! ### The reduction -/

variable {hv : v ∈ D.VBad}

/-- **`[[Δ_X, Δ_X], Δ_X]` is closed in `Δ_X`** (proved from `NikolovSegalLCSClosed` and
`DeltaXFinGenV`; `isClosed_thetaKernel_deltaPi`). -/
theorem isClosed_thetaKernel_Xv (hNS : NikolovSegalLCSClosed.{0}) (hfg : DeltaXFinGenV D v) :
    IsClosed (thetaKernel (deltaPi (DGXv D v)) : Set (deltaPi (DGXv D v))) :=
  isClosed_thetaKernel_deltaPi _ hNS hfg

/-- **`ThetaCommTempV` from the topological inputs** (proved; a reduction, not a proof of [EtTh]
Prop. 2.12(i)). Inputs: `NikolovSegalLCSClosed` (published), `DeltaXFinGenV` (published for the
étale `π₁`, model caveat), `TempDenseV` (published for André's tempered group, model caveat),
`TempVertexLineV` (no published source, possibly false as formalised), `PivCountable`,
`PivGalSurj` (Phase I debts of `Π_v`). The geometric `δ` of normalised graph character `1` is
`exists_normChar_geom` (tfg's Theorem B and `hsurj_of_piv`); the rest is
`coverCommTemp_of_top`. -/
theorem thetaCommTempV_of_top (hNS : NikolovSegalLCSClosed.{0}) (hfg : DeltaXFinGenV D v)
    (hd : TempDenseV D v) (hP : TempVertexLineV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : ThetaCommTempV D v := by
  obtain ⟨χ', hker, δ, hδ, hχ⟩ :=
    exists_normChar_geom (augTemp D v) (chiTemp hv) (exists_chiTemp_ne_one hv) (hsurj_of_piv hc hs)
  have hP' : CoverVertexLine (DGv_H_le (D := D) (v := v)) DGv_HL_le
      (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v) χ'.ker := by
    rw [hker]
    exact hP
  exact coverCommTemp_of_top _ _ _ _ _ hd (isClosed_thetaKernel_Xv hNS hfg) χ' hδ hχ hP'

/-- **`EtThCor219Cyc` at the theta class, with `ThetaCommTempV` reduced** (a reduction, not a
proof of [EtTh] Cor. 2.19(i)): `etThCor219Cyc_thetaClassV_of` with `thetaCommTempV_of_top`.
Remaining inputs: `ThetaYddCompatV` (proved by `thetaYddCompatV`), `TempSlimPiX` (published),
`PivCountable`,
`PivGalSurj` (Phase I debts of `Π_v`), `NikolovSegalLCSClosed` (published), `DeltaXFinGenV`,
`TempDenseV` (published for the étale / André's groups; model caveats), `TempVertexLineV` (no
published source, possibly false as formalised). -/
theorem etThCor219Cyc_thetaClassV_of_top {N : ℕ} [NeZero N] (h : ThetaYddCompatV hv)
    (hPX : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v))
    (hc : PivCountable D v) (hs : PivGalSurj D v) (hNS : NikolovSegalLCSClosed.{0})
    (hfg : DeltaXFinGenV D v) (hd : TempDenseV D v) (hP : TempVertexLineV hv) :
    EtThCor219Cyc hv N (thetaClassV hv N h) :=
  etThCor219Cyc_thetaClassV_of h hPX hc hs (thetaCommTempV_of_top hNS hfg hd hP hc hs)

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
