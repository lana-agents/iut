/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.Thm311iiicTors
import Iut.Multiradial.LogLink.Prop12
import Iut.Multiradial.PrimeStrip.PivTate
import Iut.Util.SkipPremiseIndex

/-!
# IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`: `∞Ψ^{×μ}_env → O^{×μ}(G_v)` (WP-GAP3)

IUT III, Thm. 2.2 (ii) (`references/iut3.txt`, l.3690–3712), which Thm. 3.11 (iii)(c) invokes at
`v ∈ V^bad` (l.9220–9240, "the Kummer isomorphisms and poly-isomorphisms […] the second display of
Theorem 2.2, (ii)"), has in its commutative diagram the final upper horizontal arrow

  `∞Ψ_env(†D>)^{×μ}_v ⥲ Ψ^ss_cns(†D⊢_△)^{×μ}_v`

("the final upper horizontal arrow is the poly-isomorphism determined by composing the
isomorphism determined by the inverse of the second displayed natural isomorphism of
Proposition 2.1, (vi), with the poly-automorphism of `Ψ^ss_cns(†D⊢_△)^{×μ}_v` induced by the
full poly-automorphism of the `D⊢`-prime-strip `†D⊢_△`", l.3727–3732). Its target is the
`×μ`-part of the mono-analytic monoid of the `D⊢`-prime-strip, which WP-A1 constructs from the
topological group `G_v` alone: `O^{×μ}(G_v) = unitsBar(G_v)/μ` (`LogShell.OxMuG`, [AbsTopIII]
Cor. 1.10). This is the part of item 3 of `Plans/MR30Phase1.md` §6.x that WP-GAP2 left open
("the comparison with `Ψ^ss_cns(†F⊢_△)^{×μ}_v = O^{×μ}(G_v)`").

This file constructs, at the level `J = Π_v` of WP-iii3's `∞Ψ_env`, a homomorphism

  `cnsKumV : ∞Ψ^{×μ}_env → O^{×μ}(G_v)`,   `kumXmuV a ↦ kumUnits v [ι a]`   (`a ∈ O^×_{K_v}`),

and proves that it is **injective** with image **exactly the lattice of `G_v`**,
`latticeG G_v ⊤` = the image of `O^×(G_v)` (the image of inertia in `G_v^{ab}`) in `O^{×μ}(G_v)`,
a subset constructed from `G_v` alone. So `∞Ψ^{×μ}_env` (level `J = Π_v`) is identified with
the level-`G_v` part of `Ψ^ss_cns(†D⊢_△)^{×μ}_v`, compatibly with the Kummer maps.

## What is used (honesty requirement (1))

* `∞Ψ_env`, `kumXmuV`, `kumXmuVEquiv` (WP-iii3, WP-IIIC, WP-GAP2): they depend on `D` and `v`
  only through `Π_v` with its canonical Galois presentation, `Π_Ÿ̲`, `K_v ⊆ Ω`, chosen `N`-th
  roots (the classes do not depend on them) and MR14's chosen theta system, under
  `h : ThetaYddCompatV hv` (proved, `thetaYddCompatV`). `kumXmuVEquiv` uses the debts
  `PivCountable D v`, `PivGalSurj D v` (available under `Phase1Hyp` as `h.1.pivCountable`,
  `h.1.pivGalSurj`): the definition of `cnsKumV` needs the surjectivity of `kumXmuV` (WP-IIIC)
  and its kernel `μ(K_v)` (WP-GAP2).
* `kumUnits v : O^{×μ}_{\bar{ℚ}_p} ≃* O^{×μ}(G_v)` (WP-K, `Kummer/Split.lean`): WP-A1's
  `oxMuGalEquiv` (local class field theory, the colimit of the reciprocity maps along the
  transfer), depending on `v` only.
* the chosen embedding `ι = LogLink.iotaV v : K_v → \bar{ℚ}_p` (`PrimeStrip.iota`, a choice,
  `IsAlgClosed.lift`), with `L_v = ι(K_v)` and `G_v = Gal(\bar{ℚ}_p/L_v)` by definition
  (`PrimeStrip.Lv`, `PrimeStrip.Gv`).
* for the image: WP-A1's `mem_latticeG_iff_fixed` (the lattice of an open `U ⊆ G_k` is the
  image of the units fixed by `U`; local class field theory), `fixed_top_iff` (Galois descent
  for `\bar{ℚ}_p / L_v`), and `nrm_map`, `hball_auto` (the norm of `K_v` and the spectral norm
  agree on the unit ball).

No new debt; `Phase1Hyp` is unchanged.

## Results, and how they hold (honesty requirement (2))

* Generic: `mem_latticeG_top_iff` (**proved**; WP-A1's `mem_latticeG_iff_fixed` at `U = G_K` and
  `fixed_top_iff`: the lattice of `G_K` consists of the classes of the units of `\bar{ℚ}_p` lying
  in `K`), `oxMuMap_conjCont_of_mem` (WP-A1's `oxMuMap_inner_of_mem`), and `liftEquiv`,
  `liftEquiv_mk`, `liftEquiv_injective`, `range_liftEquiv` (elementary group theory: the map
  `X → M`, `e [a] ↦ f a`, for `e : A/S ≃* X` and `f` with kernel `S`).
* `unitsKvToUnitGroup`, `oxBarKv`, `cnsKv`: `O^×_{K_v} → O^{×μ}(G_v)`, `a ↦ kumUnits v [ι a]`
  (**definitions**; `oxBarKv a = LogLink.unitOfKv v a` **by definition**).
* `cnsKv_eq_one_iff` (**proved**; elementary: `ι` and `kumUnits v` are injective): its kernel is
  `μ(K_v)`.
* `range_cnsKv` (**proved**, the content of this file): `range cnsKv = latticeG G_v ⊤`. From
  WP-A1's local class field theory (`mem_latticeG_iff_fixed`) and Galois descent.
* `cnsKumV` (**definition**; well defined and everywhere defined because
  `O^×_{K_v}/μ(K_v) ≃* ∞Ψ^{×μ}_env` via `kumXmuV`, WP-GAP2's `kumXmuVEquiv`):
  `cnsKumV (kumXmuV a) = cnsKv a` (`cnsKumV_kumXmuV`, **by definition** up to `kumXmuVEquiv_mk`).
  Since `kumXmuV` is surjective, this identity **determines** `cnsKumV`.
* `cnsKumV_injective` (**proved**, from `cnsKv_eq_one_iff`) and `range_cnsKumV`
  (**proved**, from `range_cnsKv`).
* `cnsKumV_conj` (**formal** from `range_cnsKumV` and WP-A1's `oxMuMap_inner_of_mem`): the
  image is fixed by the inner automorphisms of `G_v` acting on `O^{×μ}(G_v)`.
* **`Thm311iiicCnsV`** / `thm311iiicCnsV`: these, bundled as a conjunct of `Thm311iii`.

## What this is not (precisely)

* **Not the group-theoretic arrow of Thm. 2.2 (ii).** The paper's arrow is "determined by" the
  natural isomorphism of Prop. 2.1 (vi), i.e. by the group-theoretic relation between the
  mono-theta environment and `†D⊢_△` (via `Π_v ↠ G_v`). `cnsKumV` is built **through the field**
  `K_v`: the Kummer map of `K_v` on `Π_Ÿ̲` on one side, `ι : K_v → \bar{ℚ}_p` and local class field
  theory on the other. The Galois group `G_{K_v} = Gal(k̄/K_v)` of the Galois presentation of
  `Π_v` (through which `kumV` is defined) is **not** compared with `G_v = Gal(\bar{ℚ}_p/ι K_v)` here
  (nor is `Π_v → G_{K_v}` compared with `piToG D v`); at the level `J = Π_v` the Galois action on
  `∞Ψ^{×μ}_env` plays no role, and the image is `G_v`-fixed (`cnsKumV_conj`).
* **Not an isomorphism onto `Ψ^ss_cns(†D⊢_△)^{×μ}_v`**: only onto the lattice `latticeG G_v ⊤`
  (the image of `O^×(G_v)`, i.e. of `O^×_{L_v}`). The paper's arrow is an isomorphism because both
  sides are ind-objects over all open `J ⊆ Π_v` (resp. all open `U ⊆ G_v`); the direct limit over
  `J` of `∞Ψ_env` is still not formed (item 2 of the §6.x list). `latticeG G_v U` for smaller `U`
  is not reached.
* **A single map, not the poly-isomorphism**: the paper composes with the full
  poly-automorphism of `†D⊢_△`; `Thm311iiicV`'s last conjunct (compatibility with **every**
  automorphism of `fmuTri D v`, formal) is the poly-part. `cnsKumV` gives an explicit injective
  member `φ` of the maps quantified there.
* **Not the lower row** (`∞Ψ_{F_env}(†HT^Θ)^{×μ}_v → Ψ^ss_cns(†F⊢_△)^{×μ}_v`): the
  Frobenius-like monoid of a Hodge theater at `V^bad` does not exist in the library.
* Cyclotomic rigidity (`EtThCor219Cyc`), (bv) over the direct limit, (dv) stay open as in
  `Kummer/Thm311iiicTors.lean`.
-/

noncomputable section

namespace Iut.Multiradial.Kummer

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN Iut.Multiradial.PrimeStrip
  Iut.Multiradial.MonoTheta Iut.Multiradial.LogShell Iut.Reconstruction Iut.Frobenioid PadicField
  NumberField
open TemperedFundamentalGroups (canonicalValuationSubring)

/-! ### Generic: the lattice of `G_K` is the image of the units of `K` -/

section Generic

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
  [FiniteDimensional ℚ_[p] K]

/-- **The lattice of `G_K` is the image of `O^×_K`** (**proved**; WP-A1's
`mem_latticeG_iff_fixed` at `U = G_K` and Galois descent `fixed_top_iff`): `x ∈ O^{×μ}(G_K)` lies
in `latticeG G_K ⊤` iff under `oxMuGalEquiv` it is the class of a unit of `\bar{ℚ}_p` lying
in `K`. -/
theorem mem_latticeG_top_iff (x : OxMuG (PAdicGalois.GK p K)) :
    x ∈ latticeG (PAdicGalois.GK p K) (topIdx _) ↔
      ∃ u : unitsΩ p (PadicAlgCl p), ((u : (PadicAlgCl p)ˣ) : PadicAlgCl p) ∈ K ∧
        QuotientGroup.mk u = oxMuGalEquiv p K (PadicAlgCl p) x := by
  rw [mem_latticeG_iff_fixed (p := p)]
  refine exists_congr fun u => and_congr_left fun _ => ?_
  rw [fixed_top_iff (p := p) (k := K) (Ω := PadicAlgCl p), AlgHom.mem_fieldRange]
  constructor
  · rintro ⟨l, hl⟩
    rw [← hl]
    exact l.2
  · intro hu
    exact ⟨⟨_, hu⟩, rfl⟩

/-- The lattice of `G` is fixed by the inner automorphisms (WP-A1's `oxMuMap_inner_of_mem`). -/
theorem oxMuMap_conjCont_of_mem {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (σ : G) {a : OxMuG G} (ha : a ∈ latticeG G (topIdx G)) :
    oxMuMap (conjCont σ) a = a :=
  oxMuMap_inner_of_mem (conjCont σ) σ (conjCont_apply σ) ha

end Generic

/-! ### Generic: a homomorphism out of a quotient presented by an isomorphism -/

section LiftEquiv

variable {A X M : Type*} [CommGroup A] [CommGroup X] [CommGroup M] (S : Subgroup A)
  (e : A ⧸ S ≃* X) (f : A →* M) (hf : ∀ a, f a = 1 ↔ a ∈ S)

/-- For `e : A/S ≃* X` and `f : A → M` with kernel `S`: the map `X → M`, `e [a] ↦ f a`. -/
def liftEquiv : X →* M :=
  (QuotientGroup.lift S f fun a ha => MonoidHom.mem_ker.2 ((hf a).2 ha)).comp e.symm.toMonoidHom

theorem liftEquiv_mk (a : A) : liftEquiv S e f hf (e (QuotientGroup.mk a)) = f a := by
  rw [liftEquiv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
    QuotientGroup.lift_mk]

theorem liftEquiv_injective : Function.Injective (liftEquiv S e f hf) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e.symm x)
  have hx' : x = e (QuotientGroup.mk a) := by rw [ha, MulEquiv.apply_symm_apply]
  rw [hx', liftEquiv_mk, hf] at hx
  rw [hx', (QuotientGroup.eq_one_iff a).2 hx, map_one]

theorem range_liftEquiv : Set.range (liftEquiv S e f hf) = Set.range f := by
  ext m
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (e.symm x)
    refine ⟨a, ?_⟩
    rw [← liftEquiv_mk S e f hf a, ha, MulEquiv.apply_symm_apply]
  · rintro ⟨a, rfl⟩
    exact ⟨_, liftEquiv_mk S e f hf a⟩

end LiftEquiv

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv isAlgebraic_padicAlg

/-! ### `O^×_{K_v} → O^{×μ}(G_v)` -/

lemma norm_le_one_of_mem_unitsKv (a : unitsKv D v) :
    ‖((a : (Kv D v)ˣ) : Kv D v)‖ ≤ 1 :=
  (mem_canonical_iff _).1 a.2.1

/-- A unit of `O_{K_v}` has norm `1`. -/
lemma norm_eq_one_of_mem_unitsKv (a : unitsKv D v) :
    ‖((a : (Kv D v)ˣ) : Kv D v)‖ = 1 := by
  have h1 := norm_le_one_of_mem_unitsKv a
  have h2 : ‖(((a : (Kv D v)ˣ)⁻¹ : (Kv D v)ˣ) : Kv D v)‖ ≤ 1 := (mem_canonical_iff _).1 a.2.2
  rw [Units.val_inv_eq_inv_val, norm_inv] at h2
  have h0 : 0 < ‖((a : (Kv D v)ˣ) : Kv D v)‖ := norm_pos_iff.2 (a : (Kv D v)ˣ).ne_zero
  exact le_antisymm h1 ((inv_le_one₀ h0).1 h2)

variable (D v) in
/-- `O^×_{K_v}` (units of the valuation ring) inside `unitGroup` (norm one for the spectral norm
of `local-class-field-theory`): the inclusion (**definition**). -/
def unitsKvToUnitGroup : unitsKv D v →* unitGroup (pv D v) (Kv D v) where
  toFun a := ⟨a, (norm_eq_one_iff_nrm hball_auto _).1 (norm_eq_one_of_mem_unitsKv a)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

variable (D v) in
/-- `O^×_{K_v} → O^×_{\bar{ℚ}_p}`, `a ↦ ι a` (`ι = LogLink.iotaV v`). -/
def unitsKvToBar : unitsKv D v →* unitsOneBar (pv D v) :=
  (MulEquiv.subgroupCongr (LogLink.unitsOneBar_eq (pv D v))).symm.toMonoidHom.comp
    ((unitsΩOf (LogLink.iotaV v)).comp (unitsKvToUnitGroup D v))

lemma coe_unitsKvToBar (a : unitsKv D v) :
    (((unitsKvToBar D v a : unitsOneBar (pv D v)) : (PadicAlgCl (pv D v))ˣ) :
      PadicAlgCl (pv D v)) = LogLink.iotaV v ((a : (Kv D v)ˣ) : Kv D v) :=
  rfl

lemma unitsKvToBar_injective : Function.Injective (unitsKvToBar D v) := by
  intro a b hab
  have h := congrArg (fun x : unitsOneBar (pv D v) => ((x : (PadicAlgCl (pv D v))ˣ) :
    PadicAlgCl (pv D v))) hab
  simp only [coe_unitsKvToBar] at h
  exact Subtype.ext (Units.ext ((LogLink.iotaV v).injective h))

variable (D v) in
/-- `O^×_{K_v} → O^{×μ}_{\bar{ℚ}_p}`, `a ↦ [ι a]` (**definition**; `= LogLink.unitOfKv v a`,
`oxBarKv_eq_unitOfKv`). -/
def oxBarKv : unitsKv D v →* OxMuBar (pv D v) :=
  (QuotientGroup.mk' _).comp (unitsKvToBar D v)

/-- `oxBarKv` is WP-L's `unitOfKv` (**by definition**). -/
lemma oxBarKv_eq_unitOfKv (a : unitsKv D v) :
    oxBarKv D v a = LogLink.unitOfKv v (unitsKvToUnitGroup D v a) :=
  rfl

variable (D v) in
/-- **`O^×_{K_v} → O^{×μ}(G_v)`**, `a ↦ kumUnits v [ι a]` (**definition**): the units of `K_v`,
embedded by `ι`, read through WP-K's Kummer isomorphism `kumUnits v` (local class field
theory). -/
def cnsKv : unitsKv D v →* OxMuG (Gv D v) :=
  (kumUnits v).toMonoidHom.comp (oxBarKv D v)

lemma cnsKv_apply (a : unitsKv D v) :
    cnsKv D v a = kumUnits v (LogLink.unitOfKv v (unitsKvToUnitGroup D v a)) :=
  rfl

/-- **The kernel of `cnsKv` is `μ(K_v)`** (**proved**; `ι`, `kumUnits v` injective). -/
theorem cnsKv_eq_one_iff (a : unitsKv D v) : cnsKv D v a = 1 ↔ IsOfFinOrder a := by
  rw [cnsKv, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_eq_one_iff _
    (kumUnits v).injective, oxBarKv, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff, CommGroup.mem_torsion, ← orderOf_pos_iff,
    orderOf_injective _ unitsKvToBar_injective a, orderOf_pos_iff]

/-- `oxMuGalEquiv ∘ cnsKv` is the class of `ι a` in `O^{×μ}_{\bar{ℚ}_p}` (**by definition** of
`kumUnits`, up to `oxMuEquiv_mk`). -/
lemma oxMuGalEquiv_cnsKv (a : unitsKv D v) :
    oxMuGalEquiv (pv D v) (Lv D v) (PadicAlgCl (pv D v)) (cnsKv D v a) =
      QuotientGroup.mk (unitsΩOf (LogLink.iotaV v) (unitsKvToUnitGroup D v a)) := by
  change oxMuGalEquiv _ _ _ ((oxMuGalEquiv _ _ _).symm (LogLink.oxMuEquiv _
    (QuotientGroup.mk (unitsKvToBar D v a)))) = _
  rw [MulEquiv.apply_symm_apply, LogLink.oxMuEquiv_mk]
  rfl

set_option maxHeartbeats 1000000 in
-- the algebra instances of `L_v ⊆ \bar{ℚ}_p` at the concrete `K_v`
/-- **The image of `O^×_{K_v}` in `O^{×μ}(G_v)` is the lattice of `G_v`** (**proved**; WP-A1's
local class field theory `mem_latticeG_iff_fixed` and Galois descent, via
`mem_latticeG_top_iff`): `range cnsKv = latticeG G_v ⊤`, the image of `O^×(G_v)` in
`O^{×μ}(G_v)` (constructed from `G_v` alone). -/
theorem range_cnsKv : Set.range (cnsKv D v) = latticeG (Gv D v) (topIdx _) := by
  ext x
  rw [Set.mem_range, mem_latticeG_top_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨unitsΩOf (LogLink.iotaV v) (unitsKvToUnitGroup D v a), ?_,
      (oxMuGalEquiv_cnsKv a).symm⟩
    exact ⟨((a : (Kv D v)ˣ) : Kv D v), rfl⟩
  · rintro ⟨u, hu, hux⟩
    obtain ⟨b, hb⟩ := AlgHom.mem_fieldRange.1 hu
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact (u : (PadicAlgCl (pv D v))ˣ).ne_zero (by rw [← hb, map_zero])
    have hnrm : nrm (pv D v) (Kv D v) b = 1 := by
      rw [← nrm_map (LogLink.iotaV v), hb]
      exact u.2
    have hnorm : ‖b‖ = 1 := (norm_eq_one_iff_nrm hball_auto b).2 hnrm
    let a : unitsKv D v := ⟨Units.mk0 b hb0,
      (mem_canonical_iff _).2 hnorm.le,
      (mem_canonical_iff _).2 (by
        rw [Units.val_inv_eq_inv_val, Units.val_mk0, norm_inv, hnorm, inv_one])⟩
    refine ⟨a, (oxMuGalEquiv (pv D v) (Lv D v) (PadicAlgCl (pv D v))).injective ?_⟩
    rw [oxMuGalEquiv_cnsKv, ← hux]
    congr 1
    exact Subtype.ext (Units.ext hb)

/-! ### `∞Ψ^{×μ}_env → O^{×μ}(G_v)` -/

variable (hv : v ∈ D.VBad)

/-- **The Kummer map `∞Ψ^{×μ}_env → O^{×μ}(G_v)`** at `v ∈ V^bad`, level `J = Π_v`
(**definition**): `kumXmuV a ↦ cnsKv a = kumUnits v [ι a]`, i.e. `cnsKv` (which kills `μ(K_v)`,
`cnsKv_eq_one_iff`) transported along WP-GAP2's `O^×_{K_v}/μ(K_v) ≃* ∞Ψ^{×μ}_env`. Under
`ThetaYddCompatV hv` and the debts `PivCountable D v`, `PivGalSurj D v` (for `kumXmuVEquiv`).
Built through the field `K_v`, not by the group-theoretic algorithm of IUT III Prop. 2.1 (vi)
(module docstring). -/
def cnsKumV (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    infPsiXmu hv h →* OxMuG (Gv D v) :=
  liftEquiv (CommGroup.torsion (unitsKv D v)) (kumXmuVEquiv hv h hc hs) (cnsKv D v) fun a =>
    (cnsKv_eq_one_iff a).trans (CommGroup.mem_torsion _).symm

/-- **`cnsKumV ∘ kumXmuV = cnsKv`** (**by definition**, via `kumXmuVEquiv_mk`). Since
`kumXmuV` is surjective (WP-IIIC), this determines `cnsKumV`. -/
theorem cnsKumV_kumXmuV (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v)
    (a : unitsKv D v) : cnsKumV hv h hc hs (kumXmuV hv h a) = cnsKv D v a :=
  (congrArg (cnsKumV hv h hc hs) (kumXmuVEquiv_mk hv h hc hs a)).symm.trans
    (liftEquiv_mk _ _ _ _ a)

/-- **`cnsKumV` is injective** (**proved**, from `cnsKv_eq_one_iff`). -/
theorem cnsKumV_injective (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : Function.Injective (cnsKumV hv h hc hs) :=
  liftEquiv_injective _ _ _ _

/-- **The image of `cnsKumV` is the lattice of `G_v`** (**proved**, from `range_cnsKv`; `cnsKumV`
and `cnsKv` have the same image since `kumXmuVEquiv` is an isomorphism). -/
theorem range_cnsKumV (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    Set.range (cnsKumV hv h hc hs) = latticeG (Gv D v) (topIdx (Gv D v)) :=
  (range_liftEquiv _ _ _ _).trans range_cnsKv

/-- **The image of `cnsKumV` is fixed by the inner automorphisms of `G_v`** (**formal** from
`range_cnsKumV` and WP-A1's `oxMuMap_inner_of_mem`). -/
theorem cnsKumV_conj (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v)
    (σ : Gv D v) (y : infPsiXmu hv h) :
    oxMuMap (conjCont σ) (cnsKumV hv h hc hs y) = cnsKumV hv h hc hs y :=
  oxMuMap_conjCont_of_mem σ ((range_cnsKumV hv h hc hs).subset (Set.mem_range_self y))

/-- **IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`: the Kummer map `∞Ψ^{×μ}_env → O^{×μ}(G_v)`**
(WP-GAP3; level `J = Π_v`; the final upper horizontal arrow of the diagram of IUT III
Thm. 2.2 (ii), l.3702–3732, at that level; for WP-iii3's `∞Ψ_env`, under
`h : ThetaYddCompatV hv`). There is a homomorphism `κ : ∞Ψ^{×μ}_env → O^{×μ}(G_v)` with:

1. `κ (kumXmuV a) = kumUnits v (unitOfKv v a)` for `a ∈ O^×_{K_v}` (the Kummer isomorphism of
   WP-K on `[ι a]`); **by definition** of `cnsKumV`, but it **determines** `κ` (`kumXmuV` is
   surjective, WP-IIIC) and its existence needs `ker kumXmuV ⊆ μ(K_v)` (WP-GAP2);
2. `κ` is injective (**proved**; content: `ker kumXmuV = μ(K_v)`, WP-GAP2);
3. the image of `κ` is exactly `latticeG G_v ⊤`, the image of `O^×(G_v)` in `O^{×μ}(G_v)`, built
   from the topological group `G_v` alone (**proved**; content: WP-A1's local class field theory
   and Galois descent for `\bar{ℚ}_p/ι K_v`);
4. the image is fixed by the inner automorphisms of `G_v` (**formal** from 3).

What this is **not**: the arrow is built through the field `K_v` and `ι` (not by the
group-theoretic algorithm of Prop. 2.1 (vi); `G_{K_v}` of the Galois presentation of `Π_v` is
not compared with `G_v`); it is an isomorphism onto the lattice of `G_v` only, not onto
`O^{×μ}(G_v)` (no direct limit over `J`); it is one map, not the poly-isomorphism; the lower
(Frobenius-like) row is absent (module docstring). -/
def Thm311iiicCnsV (h : ThetaYddCompatV hv) : Prop :=
  ∃ κ : infPsiXmu hv h →* OxMuG (Gv D v),
    (∀ a : unitsKv D v, κ (kumXmuV hv h a) =
      kumUnits v (LogLink.unitOfKv v (unitsKvToUnitGroup D v a))) ∧
    Function.Injective κ ∧
    Set.range κ = latticeG (Gv D v) (topIdx _) ∧
    ∀ (σ : Gv D v) (y : infPsiXmu hv h), oxMuMap (conjCont σ) (κ y) = κ y

/-- **`Thm311iiicCnsV`** from `ThetaYddCompatV hv` and the debts `PivCountable D v`,
`PivGalSurj D v` (through WP-GAP2's `kumXmuVEquiv` and WP-IIIC's `kumXmuV_surjective`), with
WP-A1's local class field theory. Not the paper's poly-isomorphism; see `Thm311iiicCnsV`. -/
theorem thm311iiicCnsV (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    Thm311iiicCnsV hv h :=
  ⟨cnsKumV hv h hc hs, cnsKumV_kumXmuV hv h hc hs, cnsKumV_injective hv h hc hs,
    range_cnsKumV hv h hc hs, cnsKumV_conj hv h hc hs⟩

end Iut.Multiradial.Kummer

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
