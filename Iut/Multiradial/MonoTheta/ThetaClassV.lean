/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Cor312.ThetaData.BadPlaceNorm
import Iut.EtaleTheta.ThetaClassPullKer
import Iut.Multiradial.MonoTheta.GaussMonoid
import Iut.Multiradial.MonoTheta.GenuineRigidity
import Iut.Util.SkipPremiseIndex

/-!
# The theta class of the genuine `Π_v` at `v ∈ V^bad` (MR30 Phase I, WP-B0c)

`MonoTheta/Genuine.lean` builds `envD hv N x`, the mono-theta environment of the genuine `Π_v`,
with the theta class `x ∈ H¹(Π^tp_Ÿ̲, μ_N)` as an argument. This file computes a class from `D`
and `v`: MR14's étale theta class mod `N` of the Tate curve `E_{q_v} ∖ {O}` over `K_v`, pulled
back to `Π^tp_Ÿ̲ ⊆ Π_v` along

  `ι : Π_v = Π^tp_X̲_v → Π^tp_{X_v} ≅ Π^tp_{E_{q_v} ∖ {O}}`

(the tempered map of the cover `X̲_v → X_v`, then the transport along the Tate variable change
`C • E_v = E_{q_v}` of `D.localData.tateX v hv`; `EtaleTheta/ThetaClassTransport.lean`), under
**one flagged compatibility**, `ThetaYddCompatV hv`: `ι(Π^tp_Ÿ̲) ⊆ Π^tp_Ÿ` (MR14's `piYddotX`).

* `norm_two_Kv`: `‖2‖ = 1` in `K_v` (`V^bad` has odd residue characteristic, IUT I Def 3.1 (b));
* **`ThetaYddCompatV hv`**: the compatibility (a `Prop` about constructed subgroups and the
  constructed `ι`; no class in it). Not proved; see "Status" below;
* **`thetaClassV hv h N`** `: H¹(Π^tp_Ÿ̲, μ_N)`, `h : ThetaYddCompatV hv`;
* **`envDTheta hv h N := envD hv N (thetaClassV hv h N)`** (by definition);
* `hx13_thetaClassV` (proved), `etThCor219Cyc_thetaClassV` (reduction);
* `thetaMonoidTheta`, `valueProfileTheta`, `gaussMonoidTheta`: WP-B1's theta monoid and
  WP-B2b's value profile / Gaussian monoid of `envD` at this class (by definition; the sections
  `s` are still inputs). The Gaussian values of the class at the evaluation points and the
  sections `evalSecV` are in `MonoTheta/EvalSectionV.lean` (WP-B2c).

## What the class depends on (honesty requirement (1))

`thetaClassV hv h N` depends on `D` only through `K_v`, the curve `E_v` and model `X̲_v` (its
level and `M`), the Tate structure `D.localData.tateX v hv` (`t`, `C`, `hC`), `s_v = q_v^{1/2}`
(`sv`, from `qRootExists`), the base point `Vv` of `Π_v`; and on **one theta system of MR14 chosen
by `Classical.choose`** (`thetaSys`, from `exists_thetaSys`); and on the non-canonical
isomorphism `omegaEquiv hC : Ω(E_v) ≃ₐ[K_v] K_v(Ē_q)^alg`, chosen by `IsAlgClosure.equiv` and
pinned down only on `K(E)`. MR14 proves the existence of the system, not its uniqueness; that the
class mod `N` is independent of the choice of system and of `omegaEquiv` (up to the expected
ambiguity) is [EtTh] Thm 1.6-type rigidity and is **not** proved here.

## Status (honest)

* The class is a genuine construction (no input class), conditional on the compatibility
  `ThetaYddCompatV hv`, which is **not proved**. It is not a published theorem: it says that `ι`
  maps `Π^tp_Ÿ̲ = Ker(χ_v, ε_v)` (graph character of `tateDataV` in the coordinates of `X̲_v`,
  double cover `√(x − e)`, `e = X(q_v^{1/2})`) into MR14's `Π^tp_Y ∩ Π^tp_{L 0}` (graph character
  of `tateDataX`, level `L 0` of the chosen system). Expected true (argument in the docstring of
  `CoordChange.ThetaYddCompat`: naturality of tfg's graph character, which tfg does not provide,
  and `Π^tp_Y ∩ Ker ε_v = Π^tp_Y ∩ Π^tp_Ẍ ⊆ Π^tp_{L 0}` by the Weil pairing), but unverified in
  Lean and possibly false as formalised; flagged in `scripts/debts.txt` and the plan.
* `hx13` ([EtTh] Prop 1.3: the class vanishes on `thetaKV`) **is proved** (`hx13_thetaClassV`),
  from MR14's Prop 1.3 for the chosen system and `ι(Kθ of the cover) ⊆ Kθ`
  (`EtaleTheta/ThetaClassPullKer.lean`); hence `etThCor219Cyc_thetaClassV` reduces the cyclotomic
  debt `EtThCor219Cyc` ([EtTh] Cor. 2.19(i)) at this class to the other hypotheses of
  `cyclotomicRigidity_env`. The class-level form of Cor. 2.19(iii) at this class is derived from
  `EtThThm16` in `MonoTheta/ThetaClassVAutLift.lean` (WP-B0d).
* Nothing about the class beyond its definition is asserted in this file (in particular no
  paper statement about `η̈^Θ` "carries over").
-/

open scoped commutatorElement

open CategoryTheory TemperedFundamentalGroups Pi1.Orbifold KummerTheory KummerTheory.Curve

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

section Class

variable (hv : v ∈ D.VBad)

include hv in
/-- **`‖2‖ = 1` in `K_v`** for `v ∈ V^bad` (the places of `V^bad_mod` have odd residue
characteristic, IUT I Def 3.1 (b), `bad_odd`; `sectFin v` lies over `v`).
`elab_without_expected_type`: as an argument of the generic `CoordChange` constructions the
expected type is `‖2‖ = 1` in a still unknown normed field, and unifying it first with
`‖(2 : Kv ?D ?v)‖ = 1` fails only after about 12 s each time. -/
@[elab_without_expected_type]
lemma norm_two_Kv : ‖(2 : Kv D v)‖ = 1 :=
  Iut.norm_two_eq_one_of_notMem (Iut.two_notMem_of_isBadPlace D.E D.prime.torsionField
    (fun w hw h => by
      have := D.global.bad_odd w hw
      rw [h] at this
      exact (Nat.not_odd_iff_even.2 even_two) this)
    ⟨v, hv, D.V.sectFin_liesOver v⟩)

lemma twelve_ne_zero_Kv : (12 : Kv D v) ≠ 0 := by norm_num

instance tateCurve_isElliptic_V : (tateS hv).t.tateCurve.IsElliptic :=
  (tateS hv).t.tateCurve_isElliptic twelve_ne_zero_Kv

/-- **The compatibility `ι(Π^tp_Ÿ̲) ⊆ Π^tp_Ÿ`** at `v ∈ V^bad` (`ThetaYddCompat` of
`EtaleTheta/ThetaClassPull.lean` at the data of `X̲_v`). **Flagged, not proved**: an identification
of two constructions of the same subgroup (no published source; expected true, see the module
docstring, but unverified and possibly false as formalised), recorded in `scripts/debts.txt`. -/
def ThetaYddCompatV : Prop :=
  CoordChange.ThetaYddCompat (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
    hgp_Xv_le (tateS hv).hC (Vv_comap D v) (piYddTemp hv)

variable (N : ℕ) [NeZero N]

set_option maxHeartbeats 1000000 in
-- unifying the generic `[NormedField K]` objects with those of `K_v` is slow (not a loop)
/-- **The theta class mod `N` of the genuine `Π_v`**: MR14's étale theta class mod `N` of
`E_{q_v} ∖ {O}` (one chosen system), pulled back along `ι : Π^tp_Ÿ̲ → Π^tp_Ÿ` and
`μ_N(K_v(Ē_q)^alg) ≅ μ_N(Ω_v)`. Uses `ThetaYddCompatV hv` (flagged). A construction; no property
of it is asserted here. -/
def thetaClassV (h : ThetaYddCompatV hv) : ContH1 (piYddTemp hv) (Mu N (OmV D v)) :=
  CoordChange.thetaClassPull (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
    hgp_Xv_le (tateS hv).hC (Vv_comap D v) (piYddTemp hv) h N

/-- **The mono-theta environment of the genuine `Π_v` at the theta class** (by definition:
`envD` at `thetaClassV`). -/
def envDTheta (h : ThetaYddCompatV hv) : MonoThetaEnv.{0} :=
  envD hv N (thetaClassV hv N h)

/-- **WP-B1's theta monoid at the theta class** (by definition: `thetaMonoidV` at
`thetaClassV`). -/
def thetaMonoidTheta (h : ThetaYddCompatV hv) : Submonoid (piYddV hv → Mu N (OmV D v)) :=
  thetaMonoidV hv N (thetaClassV hv N h)

set_option maxHeartbeats 1000000 in
-- as for `thetaClassV`
/-- **`hx13` at the theta class** ([EtTh] Prop 1.3: the class vanishes on `thetaKV`): proved,
from MR14's Prop 1.3 for the chosen system and `ι(Kθ of the cover) ⊆ Kθ`
(`CoordChange.repCocycle_thetaClassPull_eq_one`). -/
theorem hx13_thetaClassV (h : ThetaYddCompatV hv) :
    ∀ k (hk : k ∈ piYddTemp hv), k ∈ thetaKV hv → repCocycle (thetaClassV hv N h) ⟨k, hk⟩ = 1 := by
  intro k hk hkK
  have h' : k ∈ coverThetaKernelTemp (CoordChange.cover_H_le hgp_Xv_le)
      (CoordChange.cover_HL_le hgp_Xv_le) (canonicalValuationSubring (Kv D v)) (Vv D v)
      (Vv_comap D v) := hkK.2
  exact CoordChange.repCocycle_thetaClassPull_eq_one (norm_two_Kv hv) twelve_ne_zero_Kv
    (sv_sq hv) mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) (piYddTemp hv) h N ⟨k, hk⟩
    h'

/-- **The debt `EtThCor219Cyc` ([EtTh] Cor. 2.19(i)) at the theta class, reduced** to the remaining
hypotheses of MR15's `cyclotomicRigidity_env`, with `TempSlimPiX` (temp-slimness of `Π^tp_X`,
[SemiAnbd] Ex 3.10, debt line `TempSlimPiX`) in place of `TempSlim Π^tp_Y̲`; `G_{K_v}`
center-free; surjectivity; `hLgen`; none discharged here): `etThCor219Cyc_of_tempSlimPiX` with
`hx13` proved (`hx13_thetaClassV`).
Still conditional on `ThetaYddCompatV hv` (needed for the class to exist). WP-CYC
(`MonoTheta/GenuineCyc.lean`, `etThCor219Cyc_thetaClassV_of`): `hG` is proved there
(`gkv_center_free`), `hsurj` and `hLgen` are reduced to named statements. -/
theorem etThCor219Cyc_thetaClassV (h : ThetaYddCompatV hv)
    (hPX : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v))
    (hG : ∀ τ : GKV D v, (∀ σ, τ * σ = σ * τ) → τ = 1)
    (hsurj : ∀ σ : GKV D v, ∃ g ∈ piYTemp hv, (augTemp D v) g = σ)
    (hLgen : Subgroup.closure {c | c ∈ thetaLV hv ∧ ∃ a b, augTemp D v a = 1 ∧
      b ∈ piYTemp hv ∧ augTemp D v b = 1 ∧ c = ⁅a, b⁆} ⊔ thetaKV hv = thetaLV hv) :
    EtThCor219Cyc hv N (thetaClassV hv N h) :=
  etThCor219Cyc_of_tempSlimPiX hPX hG hsurj hLgen (hx13_thetaClassV hv N h)

variable {J : Type}

/-- **The value profile at the theta class** along sections `s` (by definition:
`valueProfileV` at `thetaClassV`; the sections are inputs). -/
def valueProfileTheta (h : ThetaYddCompatV hv) (s : J → GKV D v →* piYddV hv) :
    J → GKV D v → Mu N (OmV D v) :=
  valueProfileV hv N (thetaClassV hv N h) s

/-- **The Gaussian monoid at the theta class** along sections `s` (by definition:
`gaussMonoidV` at `thetaClassV`; the sections are inputs). -/
def gaussMonoidTheta (h : ThetaYddCompatV hv) (s : J → GKV D v →* piYddV hv) :
    Submonoid (J → GKV D v → Mu N (OmV D v)) :=
  gaussMonoidV hv N (thetaClassV hv N h) s

end Class

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
