/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.ThetaGeomNontriv
import Iut.Util.SkipPremiseIndex

/-!
# IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`, as far as it is stated (MR30 Phase I, WP-IIIC)

IUT III, Thm. 3.11 (iii)(c) (`references/iut3.txt`, l.9213–9259): "Recall the data `n,◦R` [cf.
Corollary 2.3, (ii)] associated to the `D-Θ±ellNF`-Hodge theater `n,◦HT^{D-Θ±ellNF}` — data which
appears implicitly in the construction of the `F⊩`-prime-strips […]. This data that arises from
`n,◦HT^{D-Θ±ellNF}` is related to corresponding data that arises from the projective system of
mono-theta environments associated to the tempered Frobenioids of the `Θ±ellNF`-Hodge theater
`n,mHT^{Θ±ellNF}` at `v ∈ V^bad` via the Kummer isomorphisms and poly-isomorphisms of projective
systems of mono-theta environments discussed in Proposition 2.1, (ii), (iii) [cf. also
Proposition 2.1, (vi); the second display of Theorem 2.2, (ii)] and Theorem 1.5, (iii) [cf. also
(a), (b) above], (v). The algorithmic construction of these Kummer isomorphisms and
poly-isomorphisms of projective systems of mono-theta environments, as well as of the
poly-isomorphism `n,◦R ⥲ n+1,◦R` induced by any permutation symmetry of the étale-picture […] is
compatible with the horizontal arrows of the LGP-Gaussian log-theta-lattice under consideration,
e.g., with the full poly-isomorphism of `F⊢×μ`-prime-strips `n,mF⊢×μ_△ ⥲ n+1,mF⊢×μ_△` induced
[cf. Theorem 1.5, (ii)] by these horizontal arrows [cf. Corollary 2.3, (iv)], in the sense that
these constructions are stabilized/equivariant/functorial with respect to arbitrary
automomorphisms of the domain and codomain of these horizontal arrows of the LGP-Gaussian
log-theta-lattice. Finally, the algorithmic construction of the poly-isomorphisms of the first
display above, the various related Kummer isomorphisms, and the various evaluation maps implicit
in the portion of the log-Kummer correspondence discussed in (ii), (b), are compatible with the
horizontal arrows […], i.e., up to the indeterminacies (Ind1), (Ind2), (Ind3) described in (i),
(ii) […], in the sense that these constructions are stabilized/equivariant/functorial with respect
to arbitrary automomorphisms of the domain and codomain of these horizontal arrows of the
LGP-Gaussian log-theta-lattice." (The spelling "automomorphisms" is the paper's.)

The data `n,◦R` are those of IUT III, Cor. 2.3 (l.4055–4141): `(aR)`–`(eR)`, where `(cR)` is
"the data (av), (bv), (cv), (dv) of Theorem 2.2, (ii), for `v ∈ V^bad`, which we denote by
`†R^bad`". The only part of `n,◦R` that the library computes at `v ∈ V^bad` is (part of) `R^bad`:
WP-iii3's `lim_N` theta monoids (`Kummer/ThetaLink3.lean`) at the level `J = Π_v`.

## What is constructed, and from which inputs (honesty requirement (1))

All objects are at `v ∈ V^bad` and take `h : ThetaYddCompatV hv` as an **explicit
hypothesis** (proved by `thetaYddCompatV hv`, WP-YDD; `thetaClassV` needs it to
exist). Apart from `h` they depend on `D` and `v`
only through the inputs of WP-iii3's `infPsiEnv` (`Π_v` with its canonical Galois presentation,
`Π_Ÿ̲`, `K_v ⊆ Ω`, chosen `N`-th roots for the Kummer classes, MR14's chosen theta system pulled
back along `ι`). Nothing here depends on a vertex `(n, m)` of the log-theta-lattice or on an
`F⊢×μ`-prime-strip.

* Generic (`Env.LimN`): `xmuOfHom φ S hS : S →* M^{×μ}`, the map induced by a homomorphism `φ`
  that sends a subgroup `S` into the units of a submonoid `M`.
* **`kumXmuV hv h : O^×_{K_v} →* ∞Ψ^{×μ}_env`**: the `×μ`-Kummer map at the level `J = Π_v`,
  `a ↦ [kumV a]` (`kumV`: WP-iii3's Kummer map, `a ↦ (N ↦ [κ_N(a) ∘ augV])`). It is the map
  induced on `×μ` by the Kummer map of the units of `K_v`, in the direction Frobenius-like
  (`O^×_{K_v}`) `→` étale-like (`∞Ψ_env`).

## Results, and how they hold (honesty requirement (2))

* `perpOf_inf_unitsOf` (generic, **proved**), `infPsiPerp_inf_infPsiUnits` (**proved**, from WP-F2's
  `thetaGeomNontriv`, i.e. under `h` and the debts `PivCountable D v`, `PivGalSurj D v`):
  `∞Ψ⊥_env ∩ ∞Ψ^×_env = ∞Ψ^μ_env`. This is the algebraic shape of the splitting
  `∞Ψ⊥_env ↠ ∞Ψ^μ_env` of (av)/(dv) of Thm. 2.2 (ii): the only units in `∞Ψ⊥_env` are torsion. It
  is **not** (dv): the paper's splitting is "by means of restriction to zero-labeled evaluation
  points", and the evaluation sections at `V^bad` are not used here.
* `kumXmuV_surjective` (**proved**, from WP-F2's `infPsiUnits_eq'`: `∞Ψ^×_env = M^×_TM`): the
  `×μ`-Kummer map is surjective. `kumXmuV_eq_one_of_isOfFinOrder` (**proved**): it kills the
  roots of unity of `K_v`. The inputs for the kernel are now available
  (`Kummer.kumV_injective`, WP-KUMINJ: injectivity of `H¹(G_{K_v}, μ_N) → H¹(Π_Ÿ̲, μ_N)` from
  `aug(Π_Ÿ̲)` of finite index (≤ 2) in `G_{K_v}`, and `⋂_N (L^×)^N = 1` for finite `L/ℚ_p`),
  but "kernel of `kumXmuV` = `μ(K_v)`" is **not formalised**.
  So `kumXmuV` is **not** shown to be an isomorphism, and the Kummer poly-isomorphism
  `∞Ψ^{×μ}_env ⥲ Ψ^ss_cns(†F⊢_△)^{×μ}_v` (IUT II, Cor. 4.6 (ii)) is not constructed.
* **`Thm311iiicV`** / **`thm311iiicV`**: the statement assembled for `Thm311iii` (see its
  docstring for how each conjunct holds). Its last conjunct, the compatibility with arbitrary
  automorphisms of `F⊢×μ_△(D⊢_△)_v`, is **formal** (by definition of `×μ`, as in the paper's
  one-line proof of Thm. 2.2).

## Not done (precisely; why (iii)(c) is not faithful)

* **The Frobenius-like side.** The "corresponding data that arises from the projective system of
  mono-theta environments associated to the tempered Frobenioids of `n,mHT^{Θ±ellNF}`" does not
  exist: the tempered Frobenioid of the genuine Hodge theater at `V^bad` (`tempFrobVF`) carries no
  theta function (WP-iii3, `Kummer/ThetaLink3.lean`). The only Frobenius-like theta data are
  MR14's theta units (`EtaleTheta/ThetaClassFrob.lean`), whose Kummer classes are the theta
  classes **by definition**. So the Kummer isomorphisms of Prop. 2.1 (ii), (iii) for the theta
  part are not stated; only the unit part `kumXmuV` is (its kernel is `μ(K_v)` at `J = Π_v`,
  `Kummer.Thm311iiicTorsV`; the Kummer poly-isomorphism to `Ψ^ss_cns` is still not constructed).
* **Cyclotomic rigidity** of the environments (the "algorithmic construction" of the Kummer
  isomorphisms, [EtTh] Cor. 2.19 (i)) is the named debt `EtThCor219Cyc` (reduced, not discharged;
  `MonoTheta/GenuineRigidity.lean`, `etThCor219Cyc_thetaClassV`). It is not used here.
* **Stabilization under automorphisms of `Π_v`** (lifting to the environments, [EtTh] Cor. 2.18):
  `MonoTheta.etThCor218_thetaClassV` under the debts `EtThThm16V`, `EtThProp24V`, and
  `TempSlimPiX` (`ThetaYCompatV` is proved, `thetaYCompatV`). Not included in `Thm311iiicV`, to
  keep further debts out of `thm311`. The theta monoids `thetaMonoidTheta` are not shown to be
  preserved by `Aut(Π_v)`:
  `ThetaAutLift` allows an arbitrary cocycle `κ` of `G_{K_v}` (not only unit Kummer classes).
* **`n,◦R ⥲ n+1,◦R` and the permutation symmetries.** `R^bad` is computed from `D` and `v` with
  no vertex argument, so the poly-isomorphisms induced by permutations of the étale-picture are
  the identity **by construction**; no statement is made about them.
* (bv) (direct limit over `J`), (dv) (evaluation sections), `F⊩_env`, the evaluation maps of
  (ii)(b), `θ^{ℚ≥0}` exponents, `V^arc`.
-/

noncomputable section

universe u

namespace Iut.EtaleTheta.Env.LimN

section Xmu

variable {Γ A : Type*} [CommGroup Γ] [CommGroup A] {M : Submonoid Γ}

/-- **The map `S → M^{×μ}` induced by a homomorphism `φ : A → Γ`** that sends the subgroup `S`
into the units of `M`: `a ↦ [φ a]`. -/
def xmuOfHom (φ : A →* Γ) (S : Subgroup A) (hS : S.map φ ≤ unitsOf M) : S →* xmuOf M :=
  (xmuProj M).comp ((φ.comp S.subtype).codRestrict (unitsOf M) fun a => hS ⟨a, a.2, rfl⟩)

lemma xmuOfHom_apply (φ : A →* Γ) (S : Subgroup A) (hS : S.map φ ≤ unitsOf M) (a : S) :
    xmuOfHom φ S hS a = xmuProj M ⟨φ a, hS ⟨a, a.2, rfl⟩⟩ :=
  rfl

/-- `xmuOfHom` is surjective if `φ(S)` contains all units of `M`. -/
theorem xmuOfHom_surjective (φ : A →* Γ) (S : Subgroup A) (hS : S.map φ ≤ unitsOf M)
    (h : unitsOf M ≤ S.map φ) : Function.Surjective (xmuOfHom φ S hS) := by
  intro y
  obtain ⟨u, rfl⟩ := xmuProj_surjective M y
  obtain ⟨a, ha, hau⟩ := h u.2
  exact ⟨⟨a, ha⟩, congrArg (xmuProj M) (Subtype.ext hau)⟩

/-- `xmuOfHom` kills the torsion of `S`. -/
theorem xmuOfHom_eq_one_of_isOfFinOrder (φ : A →* Γ) (S : Subgroup A) (hS : S.map φ ≤ unitsOf M)
    {a : S} (ha : IsOfFinOrder a) : xmuOfHom φ S hS a = 1 := by
  rw [xmuOfHom_apply]
  refine (QuotientGroup.eq_one_iff _).2 ⟨(hS ⟨a, a.2, rfl⟩).1, ?_⟩
  obtain ⟨n, hn, han⟩ := isOfFinOrder_iff_pow_eq_one.1 ha
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, ?_⟩
  have e : φ (a : A) ^ n = 1 := by
    rw [← map_pow, ← Subgroup.coe_pow, han, Subgroup.coe_one, map_one]
  exact e

end Xmu

section Perp

variable {Γ : Type*} [CommGroup Γ] {U : Subgroup Γ} {θ : Γ}

/-- `M^⊥ ⊆ M^μ · θ^ℕ`. -/
lemma perpOf_le_sup (M : Submonoid Γ) (θ : Γ) :
    perpOf M θ ≤ (torsionOf M).toSubmonoid ⊔ Submonoid.powers θ :=
  Submonoid.closure_le.2 (Set.insert_subset_iff.2
    ⟨Submonoid.mem_sup_right (Submonoid.mem_powers θ), fun _ ht => Submonoid.mem_sup_left ht⟩)

/-- **`M^⊥ ∩ M^× = M^μ`** for `M = U · θ^ℕ` when no positive power of `θ` lies in `U`
(**proved**): an element `t · θ^n` (`t` torsion) of `M^⊥` that is a unit lies in `U`, hence so does
`θ^n`, so `n = 0`. -/
theorem perpOf_inf_unitsOf (hθ : ∀ k : ℕ, 0 < k → θ ^ k ∉ U) :
    perpOf (envOf U θ) θ ⊓ (unitsOf (envOf U θ)).toSubmonoid =
      (torsionOf (envOf U θ)).toSubmonoid := by
  refine le_antisymm (fun x hx => ?_) (le_inf (torsionOf_le_perpOf _ _)
    (fun _ ht => torsionOf_le_unitsOf _ ht))
  obtain ⟨hxp, hxu⟩ := hx
  obtain ⟨t, ht, y, hy, rfl⟩ := Submonoid.mem_sup.1 (perpOf_le_sup _ _ hxp)
  obtain ⟨n, rfl⟩ := hy
  have hU : (U : Set Γ) = unitsOf (envOf U θ) := by rw [unitsOf_envOf hθ]
  have htU : t ∈ U := by
    have : t ∈ (unitsOf (envOf U θ) : Set Γ) := torsionOf_le_unitsOf _ ht
    rwa [← hU] at this
  have hxU : t * θ ^ n ∈ U := by
    have : t * θ ^ n ∈ (unitsOf (envOf U θ) : Set Γ) := hxu
    rwa [← hU] at this
  have hθU : θ ^ n ∈ U := by
    have := U.mul_mem (U.inv_mem htU) hxU
    rwa [inv_mul_cancel_left] at this
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using ht
  · exact absurd hθU (hθ n hn)

end Perp

end Iut.EtaleTheta.Env.LimN

namespace Iut.Multiradial.Kummer

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN Iut.Multiradial.PrimeStrip
  Iut.Multiradial.MonoTheta NumberField
open TemperedFundamentalGroups (canonicalValuationSubring)

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

variable (D v) in
/-- **`O^×_{K_v}`**, as a subgroup of `K_v^×`. -/
abbrev unitsKv : Subgroup (Kv D v)ˣ := unitsSub (canonicalValuationSubring (Kv D v))

/-- The Kummer classes of `O^×_{K_v}` are units of `∞Ψ_env` (`le_unitsOf_envOf`). -/
lemma map_kumV_le (h : ThetaYddCompatV hv) : (unitsKv D v).map (kumV hv) ≤ infPsiUnits hv h :=
  le_unitsOf_envOf

/-- **The `×μ`-Kummer map `O^×_{K_v} → ∞Ψ^{×μ}_env`** at `v ∈ V^bad` (level `J = Π_v`):
`a ↦ [kumV a]`. Under the `ThetaYddCompatV hv` (needed for `∞Ψ_env`). Its kernel is `μ(K_v)`
(`Kummer.kumXmuV_eq_one_iff`, `Thm311iiicTors.lean`; the Kummer poly-isomorphism to `Ψ^ss_cns`
is still not constructed). -/
def kumXmuV (h : ThetaYddCompatV hv) : unitsKv D v →* infPsiXmu hv h :=
  xmuOfHom (kumV hv) (unitsKv D v) (map_kumV_le hv h)

/-- **The `×μ`-Kummer map is surjective** (**proved**, from `infPsiUnits_eq'`, WP-F2: the unit
Kummer classes exhaust `∞Ψ^×_env`). Under `ThetaYddCompatV hv` and the debts `PivCountable D v`,
`PivGalSurj D v`. -/
theorem kumXmuV_surjective (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : Function.Surjective (kumXmuV hv h) :=
  xmuOfHom_surjective _ _ _ (infPsiUnits_eq' hv h hc hs).le

/-- **The `×μ`-Kummer map kills the roots of unity of `K_v`** (**proved**). -/
theorem kumXmuV_eq_one_of_isOfFinOrder (h : ThetaYddCompatV hv) {a : unitsKv D v}
    (ha : IsOfFinOrder a) : kumXmuV hv h a = 1 :=
  xmuOfHom_eq_one_of_isOfFinOrder _ _ _ ha

/-- **`∞Ψ⊥_env ∩ ∞Ψ^×_env = ∞Ψ^μ_env`** at `v ∈ V^bad` (**proved**, `perpOf_inf_unitsOf` with
`infTheta_pow_notMem` and WP-F2's `thetaGeomNontriv`). Under `ThetaYddCompatV hv` and the debts
`PivCountable D v`, `PivGalSurj D v`. -/
theorem infPsiPerp_inf_infPsiUnits (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) :
    infPsiPerp hv h ⊓ (infPsiUnits hv h).toSubmonoid = (infPsiTors hv h).toSubmonoid :=
  perpOf_inf_unitsOf (infTheta_pow_notMem hv h (thetaGeomNontriv hv h hc hs))

/-- **IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`, the part that is stated** (for the data
`R^bad` = WP-iii3's `lim_N` theta monoids at the level `J = Π_v`, under
`h : ThetaYddCompatV hv` (proved, WP-YDD)). Conjuncts, and how each holds:

1. (av) of Thm. 2.2 (ii): `∞θ_env ∈ ∞Ψ⊥_env ⊆ ∞Ψ_env` and `∞Ψ^μ_env ⊆ ∞Ψ⊥_env` (WP-iii3,
   `thm22_ii_V`; `∞θ_env ∈ ∞Ψ⊥_env` and `∞Ψ^μ_env ⊆ ∞Ψ⊥_env` hold **by definition** of `∞Ψ⊥_env`).
2. The data are nondegenerate: `∞θ_env` is not a unit, `∞Ψ^×_env = M^×_TM` (WP-F2, **proved** under
   `PivCountable`, `PivGalSurj`), and `∞Ψ⊥_env ∩ ∞Ψ^×_env = ∞Ψ^μ_env` (**proved** here; the
   algebraic shape of the splitting of (av)/(dv), not the splitting by evaluation).
3. The unit part of the Kummer relation: the `×μ`-Kummer map `kumXmuV : O^×_{K_v} → ∞Ψ^{×μ}_env`
   is surjective and kills the torsion (**proved**; its kernel is exactly `μ(K_v)` at `J = Π_v`,
   `Kummer.Thm311iiicTorsV`; the Kummer poly-isomorphism to `Ψ^ss_cns` is still not constructed).
4. (cv): the transition morphisms `M^Θ_n → M^Θ_m` (`m ∣ n`) of the projective system of
   mono-theta environments at the genuine theta classes exist, as isomorphisms from the induced
   environment formed in the model (`envTrans`, WP-iii3; **proved** content: compatibility of the
   genuine classes in `N`).
5. The compatibility with the horizontal arrows, "stabilized/equivariant/functorial with respect
   to arbitrary automomorphisms of the domain and codomain": for every homomorphism
   `φ : ∞Ψ^{×μ}_env → O^{×μ}(G_v)` into the monoid of `F⊢×μ_△(D⊢_△)_v = fmuTri D v` and **every**
   automorphism `α` of `fmuTri D v` (e.g. the Kummer transport `kumConj L v` of an element `L` of
   a horizontal arrow), `α ∘ φ ∘ (∞Ψ^μ → ∞Ψ^{×μ}) = φ ∘ (∞Ψ^μ → ∞Ψ^{×μ})`. **Formal** (by definition
   of `×μ`), as in the paper's proof ("follow immediately from the definitions"). The other half,
   that the data do not depend on the domain/codomain, holds **by construction** (`R^bad` has no
   vertex argument) and is not a separate statement.

Not stated (module docstring): the Frobenius-like theta side and its Kummer isomorphism,
cyclotomic rigidity (debt `EtThCor219Cyc`), the lifting of `Aut(Π_v)` to the environments,
(bv), (dv), the evaluation maps of (ii)(b), `V^arc`. -/
def Thm311iiicV (h : ThetaYddCompatV hv) : Prop :=
  (infTheta hv h ∈ infPsiPerp hv h ∧ infPsiPerp hv h ≤ infPsiEnv hv h ∧
      (infPsiTors hv h).toSubmonoid ≤ infPsiPerp hv h) ∧
    (infTheta hv h ∉ infPsiUnits hv h ∧ infPsiUnits hv h = infUnitKum hv ∧
      infPsiPerp hv h ⊓ (infPsiUnits hv h).toSubmonoid = (infPsiTors hv h).toSubmonoid) ∧
    (Function.Surjective (kumXmuV hv h) ∧
      ∀ a : unitsKv D v, IsOfFinOrder a → kumXmuV hv h a = 1) ∧
    (∀ {m n : ℕ+} (hmn : (m : ℕ) ∣ n),
      Nonempty (MonoThetaEnv.Iso (envDTempRed hv hmn (thetaClassV hv (n : ℕ) h))
        (envDTemp hv (m : ℕ) (thetaClassV hv (m : ℕ) h)))) ∧
    ∀ (φ : infPsiXmu hv h →* (fmuTri D v).M) (α : (fmuTri D v).Iso (fmuTri D v)),
      α.M.toMonoidHom.comp (φ.comp ((xmuProj (infPsiEnv hv h)).comp
          (torsToUnits (infPsiEnv hv h)))) =
        φ.comp ((xmuProj (infPsiEnv hv h)).comp (torsToUnits (infPsiEnv hv h)))

/-- **`Thm311iiicV`** (IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`, the part that is stated), from
the `ThetaYddCompatV hv` and the debts `PivCountable D v`, `PivGalSurj D v` (both
conjuncts of `Phase1StripHyp`). Assembled from WP-iii3 (`thm22_ii_V`, `envTrans`), WP-F2
(`infTheta_notMem_infPsiUnits'`, `infPsiUnits_eq'`) and this file. Not a proof of (iii)(c); see
`Thm311iiicV`. -/
theorem thm311iiicV (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    Thm311iiicV hv h :=
  ⟨⟨(thm22_ii_V hv h).1.1, (thm22_ii_V hv h).1.2, (thm22_ii_V hv h).2.1.1⟩,
    ⟨infTheta_notMem_infPsiUnits' hv h hc hs, infPsiUnits_eq' hv h hc hs,
      infPsiPerp_inf_infPsiUnits hv h hc hs⟩,
    ⟨kumXmuV_surjective hv h hc hs, fun _ ha => kumXmuV_eq_one_of_isOfFinOrder hv h ha⟩,
    fun hmn => ⟨envTrans hv h hmn⟩, (thm22_ii_V hv h).2.2.2⟩

end Iut.Multiradial.Kummer

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
