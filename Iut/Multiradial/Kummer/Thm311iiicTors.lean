/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.FrobThetaV
import Iut.Util.SkipPremiseIndex

/-!
# IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`: `∞Ψ^μ_env` and `∞Ψ^{×μ}_env` computed (WP-GAP2)

IUT III, Thm. 3.11 (iii)(c) (`references/iut3.txt`, l.9220–9240) relates the data `n,◦R` of
Cor. 2.3 (ii) to "corresponding data that arises from the projective system of mono-theta
environments […] via the Kummer isomorphisms and poly-isomorphisms of projective systems of
mono-theta environments discussed in Proposition 2.1, (ii), (iii) [cf. also Proposition 2.1,
(vi); the second display of Theorem 2.2, (ii)]". At `v ∈ V^bad` the data are `(cR)` = "the data
(av), (bv), (cv), (dv) of Theorem 2.2, (ii)" (IUT III Cor. 2.3, l.4077), where (l.3746–3750)

  "(bv) `Πμ(M^Θ_∗(†D>,v)) ⊗ Q/Z` [cf. the discussion of Proposition 2.1, (iii)], relative to the
  natural isomorphism `Πμ(M^Θ_∗(†D>,v)) ⊗ Q/Z ⥲ ∞Ψ_env(†D>)^μ_v` of [IUTchII], Remark 1.5.2
  [cf. (av)]"

and the diagram of Thm. 2.2 (ii) (l.3690–3712) ends in the `×μ`-Kummer isomorphisms
`∞Ψ_{F_env}(†HT^Θ)^{×μ}_v ⥲ ∞Ψ_env(†D>)^{×μ}_v` (vertical arrows "determined by the inverse of
the second Kummer isomorphism of the third display of Proposition 2.1, (ii)").

This file computes, for WP-iii3's `lim_N` theta monoid `∞Ψ_env = M^×_TM · ∞θ^ℕ` at the level
`J = Π_v` (`Kummer/ThetaLink3.lean`, `infPsiEnv`), its torsion `∞Ψ^μ_env` and its `×μ`-quotient
`∞Ψ^{×μ}_env` in terms of `K_v`, through the Kummer map `kumV`. This is the item "(iii)(c),
(bv)" of `Plans/MR30Phase1.md` §6.x (item 2), **at the level `J = Π_v` only**, together with
item 3 of that list (injectivity of `kumXmuV` modulo torsion), which follows from the same
inputs.

## What is used (honesty requirement (1))

All objects are those of WP-iii3/WP-IIIC (`infPsiEnv`, `infPsiTors`, `infPsiXmu`, `kumV`,
`kumXmuV`): they depend on `D` and `v` only through `Π_v` with its canonical Galois presentation,
`Π_Ÿ̲`, `K_v ⊆ Ω`, chosen `N`-th roots (the classes do not depend on them), and MR14's chosen theta
system pulled back along `ι` (for `∞θ_env`), under the explicit hypothesis
`h : ThetaYddCompatV hv` (proved, `thetaYddCompatV`). The proofs use two further proved results,
both under the debts `PivCountable D v` and `PivGalSurj D v` (available under `Phase1Hyp` as
`h.1.pivCountable`, `h.1.pivGalSurj`), besides WP-IIIC's `kumXmuV_surjective` (which comes from
WP-F2's `infPsiUnits_eq'`, also under these debts):

* WP-F2's `infPsiTors_eq'`: `∞Ψ^μ_env = (M^×_TM)^μ` (from the geometric nontriviality of the
  theta classes, `thetaGeomNontriv`);
* WP-KUMINJ's `kumV_injective`: the Kummer map `K_v^× → ∏_N H¹(Π_Ÿ̲, μ_N)` is injective
  (`aug(Π_Ÿ̲)` of finite index in `G_{K_v}`, and `⋂_N (L^×)^N = 1` for `L/ℚ_p` finite).

No new debt; `Phase1Hyp` is unchanged.

**What is by construction.** `∞Ψ_env` is generated **by construction** by `kumV(O^×_{K_v})` and
`∞θ`. So `kumV(μ(K_v)) ⊆ ∞Ψ^μ_env` and `μ(K_v) ⊆ ker kumXmuV` hold by construction. The content is
that the θ-part adds no torsion or units (WP-F2) and that `kumV` is injective (WP-KUMINJ); the
steps added here are elementary group theory.

## Results, and how they hold (honesty requirement (2))

* Generic (`Env.LimN`): `torsionOf_map_of_injective` (the torsion of an injective image is the
  image of the torsion) and `xmuOfHom_eq_one_iff` (for `φ` injective, `xmuOfHom φ S hS a = 1` iff
  `a` is torsion); both **proved** (elementary group theory).
* **`infPsiTors_eq_map_kumV`** (**proved**): `∞Ψ^μ_env = kumV(μ(K_v))`, `μ(K_v)` the torsion
  subgroup of `K_v^×`. Before this file only `kumV(μ(K_v)) ⊆ ∞Ψ^μ_env` was known
  (`kumV_mem_infPsiTors`) and the ThetaLink3 docstring said "this is not computed".
* **`torsKumV`** (`μ(K_v) ≃* ∞Ψ^μ_env`, `ζ ↦ kumV ζ`): the isomorphism given by the Kummer map;
  as a construction it is formal from the two items above (`Subgroup.equivMapOfInjective`).
* **`kumXmuV_eq_one_iff`** (**proved**): the kernel of `kumXmuV : O^×_{K_v} → ∞Ψ^{×μ}_env` is the
  torsion `μ(K_v)`. With WP-IIIC's `kumXmuV_surjective`: **`kumXmuVEquiv`**,
  `O^×_{K_v}/μ(K_v) ≃* ∞Ψ^{×μ}_env`, `[a] ↦ kumXmuV a` (first isomorphism theorem).
* **`Thm311iiicTorsV`** / `thm311iiicTorsV`: these, bundled as a conjunct of `Thm311iii`.

## What this is not (precisely)

* **Not (bv) itself.** The paper's `∞Ψ_env(†D>)_v` is a direct limit over the open subgroups `J`
  of `Π_v` (Kummer theory over all finite extensions of `K_v`, IUT II Prop. 3.1), and (bv)
  identifies its torsion with `Πμ ⊗ Q/Z`, i.e. with **all** roots of unity `μ_∞` (with
  `G_{K_v}`-action). The direct limit over `J` is still not formed. At the level `J = Π_v` the
  torsion is `μ(K_v) = μ_∞^{G_{K_v}}` (the identification of `μ(K_v)` with the
  `G_{K_v}`-invariants of `μ_∞(k̄)` is **not** formalised), so `torsKumV` is the `J = Π_v` shadow
  of (bv), **not** the isomorphism `Πμ ⊗ Q/Z ⥲ ∞Ψ^μ_env` of IUT II Rem. 1.5.2. The exterior
  cyclotome `Πμ` of the environments is not used.
* **Not the vertical Kummer isomorphisms of Thm. 2.2 (ii).** `kumXmuVEquiv` starts at
  `O^×_{K_v}/μ(K_v)` (field-theoretic, from `D`), not at the Frobenius-like monoid
  `∞Ψ_{F_env}(†HT^Θ)^{×μ}_v` of a Hodge theater (which does not exist in the library at `V^bad`:
  the tempered Frobenioid `tempFrobVF` has no theta function, see `Kummer/ThetaLink3.lean`); and it
  is at `J = Π_v`.
* **Not the Kummer poly-isomorphism `∞Ψ^{×μ}_env ⥲ Ψ^ss_cns(†F⊢_△)^{×μ}_v`** (IUT II Cor. 4.6
  (ii)): the target `O^{×μ}(G_v) = unitsBar G_v / μ` is constructed from the abstract group
  `G_v` (WP-A1) and is not compared with `O^×_{K_v}/μ(K_v)` here (it is an ind-object over the
  finite extensions; its comparison needs the same direct limit over `J`).
* Cyclotomic rigidity (`EtThCor219Cyc`, reduced to the possibly false `DivLineGenV`), (dv) (the
  evaluation sections of the genuine `Π_v` into `Π_Ÿ̲` are not constructed) and the rest of the
  list in `Kummer/Thm311iiic.lean` stay open.
-/

noncomputable section

namespace Iut.EtaleTheta.Env.LimN

section Generic

variable {A Γ : Type*} [CommGroup A] [CommGroup Γ]

/-- **The torsion of an injective image is the image of the torsion** (**proved**): for
`φ : A →* Γ` injective and a subgroup `U ≤ A`, `(φ U)^μ = φ(U^μ)`. -/
theorem torsionOf_map_of_injective (φ : A →* Γ) (hφ : Function.Injective φ) (U : Subgroup A) :
    torsionOf (U.map φ).toSubmonoid = (torsionOf U.toSubmonoid).map φ := by
  ext c
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, hc⟩
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    rw [← orderOf_pos_iff, ← orderOf_injective φ hφ a]
    exact orderOf_pos_iff.2 hc
  · rintro ⟨a, ⟨ha, hfin⟩, rfl⟩
    exact ⟨⟨a, ha, rfl⟩, MonoidHom.isOfFinOrder φ hfin⟩

variable {M : Submonoid Γ}

/-- **The kernel of `xmuOfHom` is the torsion** for `φ` injective (**proved**):
`[φ a] = 1` in `M^{×μ}` iff `φ a` is torsion iff `a` is. -/
theorem xmuOfHom_eq_one_iff (φ : A →* Γ) (hφ : Function.Injective φ) (S : Subgroup A)
    (hS : S.map φ ≤ unitsOf M) (a : S) : xmuOfHom φ S hS a = 1 ↔ IsOfFinOrder a := by
  rw [xmuOfHom_apply, xmuProj, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf]
  change ((φ a ∈ M) ∧ IsOfFinOrder (φ a)) ↔ _
  have e : orderOf (φ a) = orderOf a :=
    orderOf_injective (φ.comp S.subtype) (hφ.comp Subtype.val_injective) a
  have hiff : IsOfFinOrder (φ a) ↔ IsOfFinOrder a := by
    rw [← orderOf_pos_iff, e, orderOf_pos_iff]
  rw [hiff]
  exact ⟨fun hx => hx.2, fun hx => ⟨(hS ⟨a, a.2, rfl⟩).1, hx⟩⟩

/-- `xmuOfHom` for `φ` injective has kernel the torsion subgroup of `S`. -/
theorem ker_xmuOfHom (φ : A →* Γ) (hφ : Function.Injective φ) (S : Subgroup A)
    (hS : S.map φ ≤ unitsOf M) : (xmuOfHom φ S hS).ker = CommGroup.torsion S := by
  ext a
  rw [MonoidHom.mem_ker, xmuOfHom_eq_one_iff φ hφ, CommGroup.mem_torsion]

end Generic

end Iut.EtaleTheta.Env.LimN

namespace Iut.Multiradial.Kummer

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN Iut.Multiradial.PrimeStrip
  Iut.Multiradial.MonoTheta NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

variable (D v) in
/-- **`μ(K_v)`**: the torsion subgroup of `K_v^×` (the roots of unity of `K_v`). -/
abbrev muKv : Subgroup (Kv D v)ˣ := CommGroup.torsion (Kv D v)ˣ

/-- The roots of unity of `K_v` are exactly the torsion of `O^×_{K_v}` (as subgroups of `K_v^×`;
`mem_units_of_pow_eq_one`). -/
lemma torsionOf_unitsKv : torsionOf (unitsKv D v).toSubmonoid = muKv D v := by
  ext a
  refine ⟨fun ha => (CommGroup.mem_torsion _).2 ha.2,
    fun ha => ⟨?_, (CommGroup.mem_torsion _).1 ha⟩⟩
  obtain ⟨n, hn, han⟩ := isOfFinOrder_iff_pow_eq_one.1 ((CommGroup.mem_torsion _).1 ha)
  exact mem_units_of_pow_eq_one hn han

/-- **`∞Ψ^μ_env = kumV(μ(K_v))`** at `v ∈ V^bad`, level `J = Π_v` (**proved**, from WP-F2's
`infPsiTors_eq'` and WP-KUMINJ's `kumV_injective`; under `ThetaYddCompatV hv` and the debts
`PivCountable D v`, `PivGalSurj D v`): the torsion of `∞Ψ_env` consists exactly of the Kummer
classes of the roots of unity of `K_v`. The `J = Π_v` shadow of (bv) of IUT III, Thm. 2.2 (ii),
not (bv) (module docstring). -/
theorem infPsiTors_eq_map_kumV (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : infPsiTors hv h = (muKv D v).map (kumV hv) := by
  rw [infPsiTors_eq' hv h hc hs, infUnitKum,
    torsionOf_map_of_injective (kumV hv) (kumV_injective hv hc hs), torsionOf_unitsKv]

/-- **The Kummer isomorphism `μ(K_v) ≃* ∞Ψ^μ_env`**, `ζ ↦ kumV ζ` (level `J = Π_v`; under
`ThetaYddCompatV hv`, `PivCountable D v`, `PivGalSurj D v`). The content is
`infPsiTors_eq_map_kumV` and `kumV_injective`; given these, the construction is formal. -/
def torsKumV (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    muKv D v ≃* infPsiTors hv h :=
  ((muKv D v).equivMapOfInjective (kumV hv) (kumV_injective hv hc hs)).trans
    (MulEquiv.subgroupCongr (infPsiTors_eq_map_kumV hv h hc hs).symm)

/-- `torsKumV` is the Kummer map on elements (**by definition**). -/
lemma torsKumV_apply (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v)
    (ζ : muKv D v) : (torsKumV hv h hc hs ζ : ∀ N, ClsV hv N) = kumV hv ζ :=
  rfl

/-- **The kernel of the `×μ`-Kummer map is `μ(K_v)`** (**proved**, from WP-KUMINJ's
`kumV_injective`; under `ThetaYddCompatV hv`, `PivCountable D v`, `PivGalSurj D v`):
`kumXmuV a = 1` iff `a ∈ O^×_{K_v}` is a root of unity. -/
theorem kumXmuV_eq_one_iff (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) (a : unitsKv D v) : kumXmuV hv h a = 1 ↔ IsOfFinOrder a :=
  xmuOfHom_eq_one_iff (kumV hv) (kumV_injective hv hc hs) _ _ a

/-- **The `×μ`-Kummer isomorphism `O^×_{K_v}/μ(K_v) ≃* ∞Ψ^{×μ}_env`** (level `J = Π_v`; under
`ThetaYddCompatV hv`, `PivCountable D v`, `PivGalSurj D v`): the map induced by `kumXmuV`
(first isomorphism theorem). The content is `kumXmuV_eq_one_iff` (kernel) and WP-IIIC's
`kumXmuV_surjective`. -/
def kumXmuVEquiv (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    unitsKv D v ⧸ CommGroup.torsion (unitsKv D v) ≃* infPsiXmu hv h :=
  (QuotientGroup.quotientMulEquivOfEq
      (ker_xmuOfHom (kumV hv) (kumV_injective hv hc hs) _ (map_kumV_le hv h)).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (kumXmuV_surjective hv h hc hs))

/-- `kumXmuVEquiv` is `kumXmuV` on classes (**by definition**). -/
lemma kumXmuVEquiv_mk (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v)
    (a : unitsKv D v) : kumXmuVEquiv hv h hc hs (QuotientGroup.mk a) = kumXmuV hv h a :=
  rfl

/-- **IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`: the torsion and `×μ` parts of `∞Ψ_env`
computed** (WP-GAP2; level `J = Π_v`; for WP-iii3's `∞Ψ_env`, under `h : ThetaYddCompatV hv`).
Conjuncts, and how each holds:

1. `∞Ψ^μ_env = kumV(μ(K_v))` (**proved**, `infPsiTors_eq_map_kumV`).
2. There is an isomorphism `μ(K_v) ≃* ∞Ψ^μ_env` given on elements by the Kummer map `kumV`
   (`torsKumV`; **formal** given 1 and the injectivity of `kumV`, which is the last conjunct of
   `FrobRowV`).
3. For `a ∈ O^×_{K_v}`: `kumXmuV a = 1 ↔ a` is a root of unity (**proved**,
   `kumXmuV_eq_one_iff`; this was "not shown" in WP-IIIC's `Thm311iiicV`).
4. There is an isomorphism `O^×_{K_v}/μ(K_v) ≃* ∞Ψ^{×μ}_env` given on classes by `kumXmuV`
   (`kumXmuVEquiv`; **formal** given 3 and the surjectivity in `Thm311iiicV`).

What this is **not**: (bv) itself (`Πμ ⊗ Q/Z ⥲ ∞Ψ^μ_env` over the direct limit over `J`: at
`J = Π_v` the torsion is only `μ(K_v)`), the vertical Kummer isomorphisms of Thm. 2.2 (ii) (the
source here is `O^×_{K_v}/μ`, not a Frobenius-like monoid of a Hodge theater), or the Kummer
poly-isomorphism to `Ψ^ss_cns(†F⊢_△)^{×μ}_v` (module docstring). -/
def Thm311iiicTorsV (h : ThetaYddCompatV hv) : Prop :=
  infPsiTors hv h = (muKv D v).map (kumV hv) ∧
    (∃ e : muKv D v ≃* infPsiTors hv h, ∀ ζ, (e ζ : ∀ N, ClsV hv N) = kumV hv ζ) ∧
    (∀ a : unitsKv D v, kumXmuV hv h a = 1 ↔ IsOfFinOrder a) ∧
    ∃ e : unitsKv D v ⧸ CommGroup.torsion (unitsKv D v) ≃* infPsiXmu hv h,
      ∀ a, e (QuotientGroup.mk a) = kumXmuV hv h a

/-- **`Thm311iiicTorsV`** from `ThetaYddCompatV hv` and the debts `PivCountable D v`,
`PivGalSurj D v` (WP-F2's `infPsiTors_eq'`, WP-KUMINJ's `kumV_injective`, WP-IIIC's
`kumXmuV_surjective`). Not a proof of (bv); see `Thm311iiicTorsV`. -/
theorem thm311iiicTorsV (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    Thm311iiicTorsV hv h :=
  ⟨infPsiTors_eq_map_kumV hv h hc hs, ⟨torsKumV hv h hc hs, torsKumV_apply hv h hc hs⟩,
    kumXmuV_eq_one_iff hv h hc hs, ⟨kumXmuVEquiv hv h hc hs, kumXmuVEquiv_mk hv h hc hs⟩⟩

end Iut.Multiradial.Kummer

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
