/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.PivBadTransfer
import Iut.Multiradial.PrimeStrip.GenuineRep
import Iut.Multiradial.PrimeStrip.PivTate
import Iut.Anabelian.Genuine.RatPoint

/-!
# H3 at `V^bad` from the countability input (MR20, MR18)

`PrimeStrip/PivBad.lean` reduced H3 (`PiToGQuotient D v`, `Π_v ↠ G_v` a quotient map) at
`v ∈ V^bad` to a compact lift. This file builds the compact lift by a change of base point and
reduces H3 at `v ∈ V^bad` to `PivCountable D v` and one further input (tempered Galois theory).

**No orbifold case.** `X̲_v` has `± = false` (`Xv_pm`), so its Galois data `DGv D v` has
`H_L = H` by definition (both are `Hgp … false`): tfg's `Kummer.galA` applies as it is
(`DGv_HL`).

**Base point.** iut's `Π_v` is `Kummer.TempPi` at the base point `Vv D v`
(`AffineOrbifold.V`, an arbitrary extension of the valuation of `K_v`). tfg's compact lift
`Kummer.galA` needs a base point `V' ≤ A` over a `K_v`-rational point `A` (a `RatPoint`).

* `quotient_of_conj`: the quotient property transfers along an isomorphism `T ≃ₜ* T'` which
  intertwines the two maps up to an inner automorphism of the target;
* **`tempQuotient_of_ratPoint`** (any Galois data with `H_L = H`): given a rational point,
  `GalFibreSurjOI` and a dominating sequence of pointed Galois objects at `V`, the map
  `Π^tp_V → G_k` is surjective with open images of open subgroups: choose `V' ≤ A`
  (`ValuationSubring.exists_le_comap_eq`), compare `tempFibre V ≅ tempFibre V'`
  (`exists_tempFibre_isoOI`), use the compact lift `D_A → Π^tp_{V'}` (`Kummer.galA`,
  `Kummer.piToGk_galA_surjective`) at `V'`, and transport by conjugation
  (`temperedToEtale_conjEquiv`);
* `quotient_of_ker`: the quotient property transfers from `a ∘ t` to `b ∘ j ∘ t` when
  `ker a ⊆ ker (b ∘ j)`, `j` is an isomorphism, `b` is surjective and its source compact;
* `pi1EquivOfEq_mk`, `pi1EquivC_mk`, `pi1Equiv_symm_mk`: the identifications of the genuine
  fundamental group with tfg's `Pi D` on representatives;
* `piToGX_pi1Equiv_eq_one`: an element of `Pi D` acting trivially on `k̄` (`piToGk`) maps to `1`
  under `π₁(X) → G_v`;
* `comp_trans_apply`: the comparison of the two composites, for abstract isomorphisms (the casts
  `pi1EquivC`, `pi1Equiv` are never unfolded definitionally, see `GenuineRep`);
* **`piTempToGX_quotient`** (and `piTempToGX_quotient_of_pm`, transport along `X.pm = false`),
  **`piToGQuotient_of_pivCountable`**: H3 at `v ∈ V^bad` from
  the two inputs named below;
* **`pivRatPoint`** (proved, formerly the named input `PivRatPoint`): `X̲_v` has a
  `K_v`-rational point in the sense of tfg's `RatPoint` of its Galois data `DGv D v`, a place of `Ω`
  over the origin of the curve with generic point `Q_ℓ` (`Genuine.nonempty_ratPoint`,
  `Anabelian/Genuine/RatPoint.lean`; uses only that `K_v` has characteristic `0` and `E_v` is
  elliptic); `tempPiv_quotient` is `tempPiv_quotient_of_ratPoint` applied to it.

What remains for H3 at `V^bad`: `PivCountable D v` (MR18, `PrimeStrip/PivTemp.lean`) and
`PivGalSurj D v` (tempered Galois theory, `GalFibreSurjOI` in `PrimeStrip/GalOI.lean`, for tfg's
open-immersion class `galOI`; since WP-GALOI). Since WP-GFSOI `PivGalSurj D v` is proved from
`PivModelFibreTrans D v` (`PrimeStrip/PivModelFibreTrans.lean`), a statement about models only.
Its former form `PivGalSurjO D v` (`GalFibreSurj`, class `galO`) is false as formalised unless a
named input fails (WP-GFS2, `PrimeStrip/PivGalSurjFalse.lean`); that counterexample is not in
`galOI` (`PrimeStrip/GalOICounter.lean`).
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory NumberField TemperedFundamentalGroups Iut.Anabelian Iut.Frobenioid
  IsLocalRing Pi1.Orbifold TemperedFundamentalGroups.GaloisLimit

universe u

/-! ### `Π_v → G_v` through tfg's `Pi D` -/

section ConstGal

open KummerTheory.Curve Iut.Anabelian.Genuine GenuineRep

variable {k : Type} [Field k] [CharZero k] (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k]
  [Algebra.IsAlgebraic ℚ_[p] k]

attribute [local instance low] Classical.propDecidable

/-- `Pi D ≃ₜ* π₁(X)` for the Galois data of a curve `X = (E, ℓ, M, false)`. -/
def piEquivGenuine (X : Orbicurve k) :
    GaloisPi1.pi1 (galoisData X.E X.level X.M X.pm).H (galoisData X.E X.level X.M X.pm).S
        (galoisData X.E X.level X.M X.pm).isClosed_H ≃ₜ* X.genuinePi1 :=
  (pi1Equiv X.E X.level X.M X.pm).symm.trans (pi1EquivC X.E X.level X.M X.pm)

/-- **An element of `Pi D` acting trivially on `k̄` maps to `1` in `G_v`.** -/
theorem piToGX_piEquivGenuine_eq_one (X : Orbicurve k)
    (π : GaloisPi1.pi1 (galoisData X.E X.level X.M X.pm).H (galoisData X.E X.level X.M X.pm).S
        (galoisData X.E X.level X.M X.pm).isClosed_H)
    (hπ : piToGk (galoisData X.E X.level X.M X.pm) π = 1) :
    piToGX X p (piEquivGenuine X π) = 1 := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective π
  have hres : resConst X ((galEquiv X.E).symm h.1) = 1 := by
    refine AlgEquiv.ext fun c => Subtype.ext ?_
    change (CurvesJacobian.Cusp.galResConst (xG X.E) (galEquiv X.E ((galEquiv X.E).symm h.1)) c :
      Ω X.E) = c
    rw [ContinuousMulEquiv.apply_symm_apply, CurvesJacobian.Cusp.galResConst_apply]
    have e := algebraMap_hToGk_apply (galoisData X.E X.level X.M X.pm) h c
    have h1 : hToGk (galoisData X.E X.level X.M X.pm) h = 1 := hπ
    rw [h1] at e
    exact e.symm
  -- No definitional unfolding through the casts `pi1EquivC`, `pi1Equiv` (see `GenuineRep`).
  have e1 : piEquivGenuine X (QuotientGroup.mk h) =
      pi1EquivC X.E X.level X.M X.pm ((pi1Equiv X.E X.level X.M X.pm).symm (QuotientGroup.mk h)) :=
    ContinuousMulEquiv.trans_apply _ _ _
  rw [e1, pi1Equiv_symm_mk, pi1EquivC_mk]
  change galK X p (resConst X ((galEquiv X.E).symm h.1)) = 1
  rw [hres, map_one]

/-- `b ∘ ((E ≫ Q⁻¹) ≫ C) ∘ t_E = b ∘ (Q⁻¹ ≫ C) ∘ t_P` if `E ∘ t_E = t_P`. Stated for abstract
isomorphisms, so that the casts `pi1EquivC`, `pi1Equiv` are never unfolded (see `GenuineRep`). -/
lemma comp_trans_apply {T A Pd P₁ G H : Type*} [Group T] [Group A] [TopologicalSpace A]
    [Group Pd] [TopologicalSpace Pd] [Group P₁] [TopologicalSpace P₁] [Group G]
    [TopologicalSpace G] [Group H] (tE : T →* A) (E : A ≃ₜ* Pd) (Q : P₁ ≃ₜ* Pd) (C : P₁ ≃ₜ* G)
    (b : G →* H) (tP : T →* Pd) (h : ∀ τ, E (tE τ) = tP τ) (τ : T) :
    b.comp (((E.trans Q.symm).trans C).toMulEquiv.toMonoidHom.comp tE) τ =
      b ((Q.symm.trans C) (tP τ)) :=
  congrArg (fun x => b (C (Q.symm x))) (h τ)

/-- The quotient property for the tempered presentation `P`, from the one for tfg's map
`Π^tp → Pi D → G_k`. -/
theorem quotient_of_presentation (X : Orbicurve k)
    (P : Σ Y : TemperedFundamentalGroups.AffineOrbifold k,
      {φ : Y.etalePi1 →* X.genuinePi1 // Continuous φ})
    (hP : P = ⟨Genuine.orbifold X.E X.level X.M X.pm,
      ((Genuine.etaleEquiv X.E X.level X.M X.pm).trans
        (Genuine.pi1EquivC X.E X.level X.M X.pm)).toMulEquiv.toMonoidHom,
      ((Genuine.etaleEquiv X.E X.level X.M X.pm).trans
        (Genuine.pi1EquivC X.E X.level X.M X.pm)).continuous⟩)
    (h : Function.Surjective ((piToGk (galoisData X.E X.level X.M X.pm)).comp
        (TemperedFundamentalGroups.Kummer.tempToPi (galoisData X.E X.level X.M X.pm)
          (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
          (tempV_comap X.E X.level X.M X.pm))) ∧
      ∀ U : Subgroup (TemperedFundamentalGroups.Kummer.TempPi (galoisData X.E X.level X.M X.pm)
          (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
          (tempV_comap X.E X.level X.M X.pm)), IsOpen (SetLike.coe U) →
        IsOpen (U.map ((piToGk (galoisData X.E X.level X.M X.pm)).comp
          (TemperedFundamentalGroups.Kummer.tempToPi (galoisData X.E X.level X.M X.pm)
            (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
            (tempV_comap X.E X.level X.M X.pm))) : Set (Gk k (Ω X.E)))) :
    Function.Surjective ((piToGX X p).comp (P.2.1.comp
        (P.1.temperedToEtale (canonicalValuationSubring k)))) ∧
      ∀ U : Subgroup (P.1.canonicalTemperedPi1), IsOpen (SetLike.coe U) →
        IsOpen (SetLike.coe (U.map ((piToGX X p).comp (P.2.1.comp
          (P.1.temperedToEtale (canonicalValuationSubring k)))))) := by
  subst hP
  exact quotient_of_ker
    (TemperedFundamentalGroups.Kummer.tempToPi (galoisData X.E X.level X.M X.pm)
      (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm) (tempV_comap X.E X.level X.M X.pm))
    (piToGk (galoisData X.E X.level X.M X.pm)) (continuous_piToGk _) (piEquivGenuine X) (piToGX X p)
    (continuous_piToGX X p) (piToGX_surjective X p)
    (piToGX_piEquivGenuine_eq_one p X) _
    (comp_trans_apply ((Genuine.orbifold X.E X.level X.M X.pm).temperedToEtale
        (canonicalValuationSubring k)) (galoisData X.E X.level X.M X.pm).equivPi1
      (pi1Equiv X.E X.level X.M X.pm) (pi1EquivC X.E X.level X.M X.pm) (piToGX X p)
      (TemperedFundamentalGroups.Kummer.tempToPi (galoisData X.E X.level X.M X.pm)
        (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
        (tempV_comap X.E X.level X.M X.pm)) (fun _ => rfl)) h

/-- **H3 for the tempered `π₁` of a model orbicurve**, from tfg's form of it for the Galois
presentation at the base point `tempV`. -/
theorem piTempToGX_quotient (X : Orbicurve k)
    (h : Function.Surjective ((piToGk (galoisData X.E X.level X.M X.pm)).comp
        (TemperedFundamentalGroups.Kummer.tempToPi (galoisData X.E X.level X.M X.pm)
          (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
          (tempV_comap X.E X.level X.M X.pm))) ∧
      ∀ U : Subgroup (TemperedFundamentalGroups.Kummer.TempPi (galoisData X.E X.level X.M X.pm)
          (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
          (tempV_comap X.E X.level X.M X.pm)), IsOpen (SetLike.coe U) →
        IsOpen (U.map ((piToGk (galoisData X.E X.level X.M X.pm)).comp
          (TemperedFundamentalGroups.Kummer.tempToPi (galoisData X.E X.level X.M X.pm)
            (canonicalValuationSubring k) (tempV X.E X.level X.M X.pm)
            (tempV_comap X.E X.level X.M X.pm))) : Set (Gk k (Ω X.E)))) :
    Function.Surjective (piTempToGX X p) ∧
      ∀ U : Subgroup X.temperedPi1, IsOpen (U : Set X.temperedPi1) →
        IsOpen (U.map (piTempToGX X p) : Set (PAdicGalois.GK p (Lfield p k))) :=
  quotient_of_presentation p X _ X.temperedPresentation_of_charZero h

/-- `piTempToGX_quotient` for a curve (`X.pm = false`), with the hypothesis stated at `false`. -/
theorem piTempToGX_quotient_of_pm (X : Orbicurve k) (hpm : X.pm = false)
    (h : Function.Surjective ((piToGk (galoisData X.E X.level X.M false)).comp
        (TemperedFundamentalGroups.Kummer.tempToPi (galoisData X.E X.level X.M false)
          (canonicalValuationSubring k) (tempV X.E X.level X.M false)
          (tempV_comap X.E X.level X.M false))) ∧
      ∀ U : Subgroup (TemperedFundamentalGroups.Kummer.TempPi (galoisData X.E X.level X.M false)
          (canonicalValuationSubring k) (tempV X.E X.level X.M false)
          (tempV_comap X.E X.level X.M false)), IsOpen (SetLike.coe U) →
        IsOpen (U.map ((piToGk (galoisData X.E X.level X.M false)).comp
          (TemperedFundamentalGroups.Kummer.tempToPi (galoisData X.E X.level X.M false)
            (canonicalValuationSubring k) (tempV X.E X.level X.M false)
            (tempV_comap X.E X.level X.M false))) : Set (Gk k (Ω X.E)))) :
    Function.Surjective (piTempToGX X p) ∧
      ∀ U : Subgroup X.temperedPi1, IsOpen (U : Set X.temperedPi1) →
        IsOpen (U.map (piTempToGX X p) : Set (PAdicGalois.GK p (Lfield p k))) := by
  cases X
  rename_i pm
  change pm = false at hpm
  subst hpm
  exact piTempToGX_quotient p _ h

end ConstGal

/-! ### H3 at `v ∈ V^bad` -/

section Theta

open KummerTheory.Curve CurvesJacobian.Kummer

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

attribute [local instance low] Classical.propDecidable

/-- **No orbifold case at `V^bad`**: the Galois data of `X̲_v` has `H_L = H` (`X̲_v` is a curve,
`Xv_pm`; both groups are `Hgp … false`). -/
lemma DGv_HL : (DGv D v).HL = (DGv D v).H := rfl

/-- **Input: surjectivity on fibres** of morphisms between orbifold Galois objects **with an
open-immersion model map** (tfg's `galOI`) of the presentation of `X̲_v`, at every base point
(`GalFibreSurjOI`, `PrimeStrip/GalOI.lean`). Since WP-GFSOI **proved** from the named input
`PivModelFibreTrans D v` (`pivGalSurj_of_pivModelFibreTrans`,
`PrimeStrip/PivModelFibreTrans.lean`), which is itself **proved** (WP-MFT) from
`SteinGaloisFibreTrans` and `SemistableNormal` (proved, #146); `SteinGaloisFibreTrans` is itself
proved (WP-SGF, #148) from a published statement, which is a conjunct of `Phase1StripHyp` at
`v ∈ V^bad` together with the other published statements listed there (`Multiradial/Input.lean`)
(classically: connected tempered coverings, [Andre] Ch. III, not checked line by line, not a
verbatim published statement for tfg's category). Since WP-GALOI; it
replaces `PivGalSurjO` (the same for tfg's `galO`), which is **false as formalised** unless one
of two named inputs at `X̲_v` fails (WP-GFS2, `not_pivGalSurjO`,
`PrimeStrip/PivGalSurjFalse.lean`). That counterexample is not in `galOI`
(`not_galOI_coverTateObj`, `PrimeStrip/GalOICounter.lean`); no counterexample to `PivGalSurj` is
known. -/
def PivGalSurj : Prop :=
  GalFibreSurjOI (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
    (Genuine.Ω (Xv D v).E)

/-- **The former input `PivGalSurj` (before WP-GALOI)**: `GalFibreSurj` for tfg's class `galO` at
the presentation of `X̲_v`. Kept only for the refutation of WP-GFS2: it is **false as formalised**
unless `TateLevelGalV` or `FourGonCoverV` fails (`not_pivGalSurjO`,
`PrimeStrip/PivGalSurjFalse.lean`). No consumer. It implies `PivGalSurj`
(`pivGalSurj_of_pivGalSurjO`, formal restriction). -/
def PivGalSurjO : Prop :=
  GalFibreSurj (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
    (Genuine.Ω (Xv D v).E)

/-- `PivGalSurjO` implies `PivGalSurj` (formal restriction along tfg's `galClassOI_le`; only a
comparison: the hypothesis is refuted modulo two named inputs). -/
theorem pivGalSurj_of_pivGalSurjO (h : PivGalSurjO D v) : PivGalSurj D v :=
  galFibreSurjOI_of_galFibreSurj h

/-- **`X̲_v` has a rational point** (a `RatPoint` of its Galois data: a place of `Ω` containing
`K_v` whose residues on the function field of `X̲_v` lie in `K_v`). Proved
(`Genuine.nonempty_ratPoint`: a place over the origin of the curve with generic point `Q_ℓ`); it
depends on `D` only through the curve `X̲_v = (E_v, ℓ, M, false)` over `K_v`. Formerly the named
input `PivRatPoint` (MR20). -/
theorem pivRatPoint : Nonempty (RatPoint (DGv D v)) :=
  Genuine.nonempty_ratPoint (Xv D v).E (Xv D v).level (Xv D v).M false

/-- `PivCountable D v` as the hypothesis `hctbl` for the Galois data `DGv D v`. -/
lemma hctbl_of_pivCountable (hc : PivCountable D v) :
    ∃ s : ℕ → PtGal (tempFibre (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
        (Vv D v) (Vv_comap D v))
      (galO (canonicalValuationSubring (Kv D v)) (DGv D v).R (DGv D v).A
        (Genuine.Ω (Xv D v).E)), ∀ q, ∃ n, Nonempty (s n ⟶ q) := by
  have key : ∀ X : Orbicurve (Kv D v), X.pm = false → tempCountable X →
      ∃ s : ℕ → PtGal (tempFibre (canonicalValuationSubring (Kv D v))
          (Genuine.galoisData X.E X.level X.M false).R
          (Genuine.galoisData X.E X.level X.M false).A
          (Genuine.tempV X.E X.level X.M false) (Genuine.tempV_comap X.E X.level X.M false))
        (galO (canonicalValuationSubring (Kv D v)) (Genuine.galoisData X.E X.level X.M false).R
          (Genuine.galoisData X.E X.level X.M false).A (Genuine.Ω X.E)),
        ∀ q, ∃ n, Nonempty (s n ⟶ q) := by
    intro X hpm hX
    cases X
    rename_i pm
    change pm = false at hpm
    subst hpm
    exact hX
  exact key (Xv D v) (Xv_pm D v) hc

/-- **`Π_v → G_v` in tfg's form at `V^bad`**, from the two inputs and a rational point of `X̲_v`. -/
theorem tempPiv_quotient_of_ratPoint (hc : PivCountable D v) (hs : PivGalSurj D v)
    (hr : Nonempty (RatPoint (DGv D v))) :
    Function.Surjective ((piToGk (DGv D v)).comp
        (TemperedFundamentalGroups.Kummer.tempToPi (DGv D v) (canonicalValuationSubring (Kv D v))
          (Vv D v) (Vv_comap D v))) ∧
      ∀ U : Subgroup (TempPiv D v), IsOpen (U : Set (TempPiv D v)) →
        IsOpen (U.map ((piToGk (DGv D v)).comp
          (TemperedFundamentalGroups.Kummer.tempToPi (DGv D v)
            (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v))) :
          Set (Gk (Kv D v) (Genuine.Ω (Xv D v).E))) := by
  haveI : Algebra.Smooth (Kv D v) (DGv D v).R := Pi1.Orbifold.GaloisData.smooth_R _
  haveI : IsDomain (DGv D v).R := inferInstanceAs (IsDomain (Genuine.galoisData _ _ _ false).R)
  haveI : Finite (DGv D v).A := inferInstanceAs (Finite (Genuine.galoisData _ _ _ false).A)
  obtain ⟨x⟩ := hr
  exact tempQuotient_of_ratPoint (DGv D v) _ (Vv D v) (Vv_comap D v)
    (AdicCompletion.exists_prime_canonical (D.V.sectFin v).maximalIdeal)
    (Pi1.Orbifold.GaloisData.ringKrullDim_R _) (DGv_HL D v) x (hctbl_of_pivCountable D v hc) hs

/-- **`Π_v → G_v` in tfg's form at `V^bad`**, from the two inputs (the rational point is
`pivRatPoint`, proved). -/
theorem tempPiv_quotient (hc : PivCountable D v) (hs : PivGalSurj D v) :
    Function.Surjective ((piToGk (DGv D v)).comp
        (TemperedFundamentalGroups.Kummer.tempToPi (DGv D v) (canonicalValuationSubring (Kv D v))
          (Vv D v) (Vv_comap D v))) ∧
      ∀ U : Subgroup (TempPiv D v), IsOpen (U : Set (TempPiv D v)) →
        IsOpen (U.map ((piToGk (DGv D v)).comp
          (TemperedFundamentalGroups.Kummer.tempToPi (DGv D v)
            (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v))) :
          Set (Gk (Kv D v) (Genuine.Ω (Xv D v).E))) :=
  tempPiv_quotient_of_ratPoint D v hc hs (pivRatPoint D v)

/-- **H3 at `v ∈ V^bad` from `PivCountable`** (and `PivGalSurj`): `Π_v → G_v` is surjective and
maps open subgroups to open subgroups. -/
theorem piToGQuotient_of_pivCountable (hv : v ∈ D.VBad) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : PiToGQuotient D v := by
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  have key := piTempToGX_quotient_of_pm (pv D v) (Xv D v) (Xv_pm D v)
    (tempPiv_quotient D v hc hs)
  unfold PiToGQuotient piToG Piv piData
  rw [if_pos hv]
  exact key

end Theta

end PrimeStrip

end Multiradial

end Iut
