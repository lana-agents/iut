/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.LimNKummer
import Iut.EtaleTheta.ThetaClassFrobConst
import Iut.Multiradial.Kummer.Thm311iiic
import Iut.Multiradial.MonoTheta.GenuineCyc
import Iut.Multiradial.MonoTheta.KummerInj
import Iut.Util.SkipPremiseIndex

/-!
# The Frobenius-like theta monoid at `v ∈ V^bad` and its Kummer isomorphism (WP-FROB)

IUT II, Ex. 3.2 (i) (`references/iut2.txt`, l.5205–5240): "the choice of a Frobenioid-theoretic
theta function `Θ_v ∈ O^×(T÷_Ÿ_v)` […] determines a monoid `O^▷_{C^Θ_v}(−)` on `D^Θ_v`. […] by
evaluating `O^▷_{C^Θ_v}(−)` on […] `A^Θ_∞`, we obtain submonoids
`Ψ_{F^Θ_v,id} = O^×_{C^Θ_v}(A^Θ_∞) · Θ^ℕ_v|_{A^Θ_∞} ⊆ ∞Ψ_{F^Θ_v,id} = O^×_{C^Θ_v}(A^Θ_∞) ·
Θ^{ℚ≥0}_v|_{A^Θ_∞} ⊆ O^×(T÷_{A^Θ_∞})`".

IUT II, Prop. 3.3 (i) (l.5305–5363): "By forming Kummer classes relative to the Frobenioid
structure of `†F_v` […] one obtains […] collections of isomorphisms of monoids
`Ψ_{†F^Θ_v,α} ⥲ Ψ^ι_env(M^Θ_∗)`; `∞Ψ_{†F^Θ_v,α} ⥲ ∞Ψ^ι_env(M^Θ_∗)` — each of which is well-defined
up to composition with an inner automorphism […] and compatible with both the respective
conjugation actions by `Π_X(M^Θ_∗)` and the splittings up to torsion on the monoids under
consideration."

IUT II, Prop. 3.4 (i) (l.5379–5440) composes these with the isomorphisms induced by the full
poly-isomorphism `M^Θ_∗(Π_v) ⥲ M^Θ_∗(†F_v)`; IUT III, Prop. 2.1 (iii) (l.3374–3400) uses the
composite at `v ∈ V^bad` for the Kummer isomorphisms of the theta monoids. Here the étale-like
side is WP-iii3's `∞Ψ_env = M^×_TM · ∞θ^ℕ_env` (`infPsiEnv`, `Kummer/ThetaLink3.lean`), built from
the genuine `Π_v` (so the poly-isomorphism of Prop. 3.4 is the identity of `Π_v`).

## What is constructed, and from which inputs (honesty requirement (1))

All objects are at `v ∈ V^bad`. The Frobenius-like ones depend on `D` and `v` only through `K_v`,
the Tate parameter `q_v` with `s_v = q_v^{1/2}` (`tateS hv`, `sv_sq`), and **MR14's theta system for
`E_{q_v} ∖ {O}` chosen by `Classical.choose`** (`thetaSysL`, `thetaSysEta`; the same choice as for
`thetaClassV`). The Kummer map additionally uses everything `thetaClassV` uses (`X̲_v`, the Tate
variable change, `omegaEquiv`, the base point `Vv` of `Π_v`) and the flagged
`h : ThetaYddCompatV hv` (no published source, **possibly false as formalised**).

* **`FrobContV hv`** (the Frobenius-like container): `∏_{N ≥ 1}` of the units of the coordinate
  ring of the level `Ÿ'_{2N}` (`L (N-1)`) of the chosen system; families of actual functions.
  **Deviation**: IUT II, Ex. 3.2 uses the single analytic theta function `Θ_v` of the tempered
  Frobenioid `F_v` of a Hodge theater, on the universal tempered covering `A^Θ_∞`. The genuine
  Hodge theater's tempered Frobenioid `tempFrobVF` (`PrimeStrip/FaithfulTempFrob.lean`) has only
  the algebraic functions of finite étale coverings of `X̲_v`; it has no theta function. MR14's
  level units `η_{N-1}` are algebraic functions on finite étale coverings of `E_{q_v} ∖ {O}` whose
  Kummer classes mod `N` are the étale theta classes; they are **not** placed inside
  `tempFrobVF`'s function field here (that would need a field embedding compatible with `ι`).
* `constFV hv : K_v^× → FrobContV hv` (the constants at every level) and **`thetaFV hv`**
  (`Θ_F = (η_{N-1})_N`, MR14's units; `CoordChange.thetaF`).
* **`psiFrobV hv`** `= O^×_{K_v} · Θ_F^ℕ` (`envOf`): the Frobenius-like theta monoid, the analogue
  of `Ψ_{F^Θ_v,id}` (with `ℕ`, not `ℚ≥0`, exponents; no `Π_v`-conjugates `Θ^α`).
* `clsV hv N : H¹(Π^tp_Ÿ̲, μ_N) → ClsV hv N` (a class to the class of its representative on
  `Π_Ÿ̲ ⊆ Π_v`; a homomorphism, `clsV_mul`).
* **`kumFrobV hv h`**: `FrobContV hv → ∏_N ClsV hv N`, `kumFrob` (tempered Kummer classes at the
  levels, pulled back along `ι`) followed by `clsV`.

## Results (honesty requirement (2))

* `kumFrobV_thetaFV`: `kumFrobV Θ_F = ∞θ_env`. **By definition** (`kumFrob_thetaFrob` and
  `infTheta` are the same construction); not a proof of IUT II, Prop. 3.3.
* **`kumFrobV_constFV`** (**proved**, no hypothesis besides `h`): on the constants, `kumFrobV` is
  the Kummer map `kumV` of `K_v` read through the augmentation `Π_v → G_{K_v}`
  (`CoordChange.kumFrob_constUnit`: Kummer classes of constants come from `G_K`, plus the action
  of `ι` on constants). This is the content of the unit part `O^× → M^×_TM` of Prop. 3.3 (i)
  (and the part of Prop. 3.3 (ii) on the units of the base field).
* **`map_psiFrobV`** (**proved**): `kumFrobV(Ψ_F) = ∞Ψ_env` (`infPsiEnv`). So the Kummer map
  restricts to a **surjection** `Ψ_F ↠ ∞Ψ_env` (`kumPsiV_surjective`) sending `Θ_F ↦ ∞θ_env`
  and `O^×_{K_v}` onto `M^×_TM`.
* **`kumPsiV_injective_iff`** (**proved**, under the debts `PivCountable D v`, `PivGalSurj D v`
  through WP-F2's `thetaGeomNontriv`): `Ψ_F → ∞Ψ_env` is injective **iff** `kumV` is injective
  on `O^×_{K_v}`. `thetaFV_notMem_units`: `Θ_F` is not a unit of `Ψ_F` (**proved**, same inputs).
* **`kumV_injective`** (WP-KUMINJ, **proved**, from `PivCountable D v`, `PivGalSurj D v` only;
  no new debt): `kumV` is injective on all of `K_v^×`. Surjectivity `Π_Ÿ̲ ↠ G_{K_v}` is not
  needed: it suffices that the image `aug(Π_Ÿ̲)` is open (here: of index `≤ 2`,
  `finiteIndex_map_piYddV`, from `hsurj_of_piv`), so its fixed field `L` is a finite extension of
  `K_v`, plus `⋂_N (L^×)^N = 1` (`Iut.Util.eq_one_of_forall_pow_eq_of_padic`, proved for every
  finite extension of `ℚ_p`). Generic part: `MonoTheta.kumHom_injective`
  (`MonoTheta/KummerInj.lean`).
* **`kumPsiV_injective`**, **`kumPsiVEquiv`** (**proved**, under `ThetaYddCompatV hv`,
  `PivCountable D v`, `PivGalSurj D v`): `Ψ_F → ∞Ψ_env` is injective, and with
  `kumPsiV_surjective` a monoid isomorphism `Ψ_F ≃* ∞Ψ_env` given by the Kummer map. This is the
  analogue of the isomorphism `∞Ψ_{†F^Θ_v,α} ⥲ ∞Ψ^ι_env(M^Θ_∗)` of IUT II, Prop. 3.3 (i) **for
  the monoid `Ψ_F` of this file** (deviations above and below), not that statement itself.
* `kumPsiV_mem_perp`, `kumPsiV_mem_units`, `kumPsiV_mem_tors` (**proved**): compatibility with the
  splittings up to torsion (`⊥`, units, torsion), in the direction Frobenius-like → étale-like.
* **`FrobRowV hv h`** / `frobRowV`: these, bundled as the Frobenius-like row of IUT III, Thm. 3.11
  (iii)(c) at `v ∈ V^bad` (added to `Thm311iii` beside `Thm311iiicV`).

## Not done

The Frobenioid-theoretic `Θ_v` of the Hodge theater (above), `ℚ≥0`-exponents, the
`Π_v`-conjugates `Θ^α` and the equivariance under `Π_v` (inner automorphisms), Prop. 3.3 (ii)
beyond units (the monoid `O^▷` and `Ψ_cns`), Prop. 3.4's compatibility with automorphisms of
`G_v ↷ (Ψ_F)^{×μ}`, cyclotomic rigidity (`EtThCor219Cyc`), `V^arc`.
-/

noncomputable section

universe u

namespace Iut.Multiradial.Kummer

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN Iut.Multiradial.PrimeStrip
  Iut.Multiradial.MonoTheta NumberField KummerTheory
open TemperedFundamentalGroups (canonicalValuationSubring)

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-! ### From classes on `Π^tp_Ÿ̲` to `ClsV` -/

/-- A class on `Π^tp_Ÿ̲` to the class of its representative on `Π_Ÿ̲ ⊆ Π_v` (`thetaCocV`). -/
def clsVFun (N : ℕ+) (x : ContH1 (piYddTemp hv) (Mu (N : ℕ) (OmV D v))) : ClsV hv N :=
  QuotientGroup.mk (thetaCocV hv (N : ℕ) x)

set_option maxHeartbeats 1000000 in
-- as for `thetaClassV`
lemma clsVFun_eq_of_cohomologous (N : ℕ+) (x : ContH1 (piYddTemp hv) (Mu (N : ℕ) (OmV D v)))
    (f : piYddTemp hv → Mu (N : ℕ) (OmV D v))
    (hf : Cohomologous (actDD (augTemp D v) (psiMu (N : ℕ)) (piYddTemp hv)) (repCocycle x) f) :
    clsVFun hv N x = QuotientGroup.mk (pullEtaT (pivEquivTemp D v hv) f) :=
  mk_eq_of_cohomologous (cohomologous_pullEtaT (augTemp D v) (psiMu (N : ℕ))
    (pivEquivTemp D v hv) hf)

/-- The action of `Π^tp_Ÿ̲` on `μ_N` is the one through the augmentation. -/
lemma actDD_augTemp_smul (N : ℕ+) (g : piYddTemp hv) (m : Mu (N : ℕ) (OmV D v)) :
    actDD (augTemp D v) (psiMu (N : ℕ)) (piYddTemp hv) g m = g • m :=
  act_augT_psiMu (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v) (N : ℕ)
    (g : TempPiv D v) m

/-- **`clsV`**: `clsVFun` as a homomorphism (**proved**: `cohomologous_repCocycle_mul`). -/
def clsV (N : ℕ+) : ContH1 (piYddTemp hv) (Mu (N : ℕ) (OmV D v)) →* ClsV hv N where
  toFun := clsVFun hv N
  map_one' := (clsVFun_eq_of_cohomologous hv N 1 _ (cohomologous_repCocycle_one _
    (actDD_augTemp_smul hv N))).trans rfl
  map_mul' x y := (clsVFun_eq_of_cohomologous hv N (x * y) _ (cohomologous_repCocycle_mul _
    (actDD_augTemp_smul hv N) x y)).trans rfl

/-- `clsV` at the genuine theta class is `∞θ_env` at level `N` (**by definition**). -/
lemma clsV_thetaClassV (h : ThetaYddCompatV hv) (N : ℕ+) :
    clsV hv N (thetaClassV hv (N : ℕ) h) = infTheta hv h N :=
  rfl

/-- `kumV` at level `N`, with the chosen root (**by definition**). -/
lemma kumV_apply (a : (Kv D v)ˣ) (N : ℕ+) :
    kumV hv a N = QuotientGroup.mk (resAug (augV hv) (piYddV hv)
      (kummerCocycleK (N : ℕ) a (rootV D v N a) (rootV_pow N a))) :=
  rfl

/-- Pulling back `κ ∘ aug` along `e` is restricting `κ` along the pulled-back augmentation
(**by definition**). -/
lemma pullEtaT_comp_aug {PX G μ : Type u} [Group PX] [Group G] [CommGroup μ]
    [TopologicalSpace PX] {P : Type u} [Group P] [TopologicalSpace P] (e : P ≃ₜ* PX)
    (aug : PX →* G) (PYdd : Subgroup PX) (κ : G → μ) :
    pullEtaT e (fun γ : PYdd => κ (aug γ)) = resAug (pullAug aug e) (pullSub e PYdd) κ :=
  rfl

/-- The augmentation `P → G_{K_v}` of `CoordChange` at `Π^tp_Ÿ̲` is that of `Π_v` (`augTemp`;
**by definition**). -/
lemma augP_eq (γ : piYddTemp hv) :
    CoordChange.augP (E := (Xv D v).E) (ℓ := (Xv D v).level) (M := (Xv D v).M)
      (canonicalValuationSubring (Kv D v)) (Vv_comap D v) (piYddTemp hv) γ =
      augT (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v)
        (γ : TempPiv D v) := by
  exact CoordChange.augP_apply _ _ _ γ

/-- `kummerCocycleK` unfolded (**by definition**). -/
lemma kummerCocycleK_rootV (N : ℕ+) (a : (Kv D v)ˣ) (σ : GKV D v) :
    kummerCocycleK (N : ℕ) a (rootV D v N a) (rootV_pow N a) σ =
    KummerTheory.muMap (N : ℕ) (KummerTheory.Curve.kbar (Kv D v) (OmV D v)) (OmV D v)
      (kummerFun (rootV D v N a) (smul_pow_of_pow_eq (rootV_pow N a)) σ) := by
  unfold kummerCocycleK
  rfl

/-- The pulled-back Kummer cocycle of `CoordChange.kumAug` at `Π^tp_Ÿ̲`, pointwise. -/
lemma kumAug_pt (N : ℕ+) (a : (Kv D v)ˣ) (γ : piYddTemp hv) :
    KummerTheory.muMap (N : ℕ) (KummerTheory.Curve.kbar (Kv D v) (OmV D v)) (OmV D v)
      (kummerFun (rootV D v N a) (smul_pow_of_pow_eq (rootV_pow N a))
        (CoordChange.augP (E := (Xv D v).E) (ℓ := (Xv D v).level) (M := (Xv D v).M)
          (canonicalValuationSubring (Kv D v)) (Vv_comap D v) (piYddTemp hv) γ)) =
      kummerCocycleK (N : ℕ) a (rootV D v N a) (rootV_pow N a)
        (augT (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v)
          (γ : TempPiv D v)) :=
  (congrArg (fun σ => KummerTheory.muMap (N : ℕ) (KummerTheory.Curve.kbar (Kv D v) (OmV D v))
    (OmV D v) (kummerFun (rootV D v N a) (smul_pow_of_pow_eq (rootV_pow N a)) σ))
      (augP_eq hv γ)).trans (kummerCocycleK_rootV N a _).symm

set_option maxHeartbeats 1000000 in
-- as for `thetaClassV`
/-- **`clsV` of the pulled-back Galois Kummer class is `kumV`** (**proved**,
`CoordChange.cohomologous_repCocycle_kumAug` with the chosen roots `rootV`). -/
theorem clsV_kumAug (N : ℕ+) (a : (Kv D v)ˣ) :
    clsV hv N (CoordChange.kumAug (E := (Xv D v).E) (ℓ := (Xv D v).level) (M := (Xv D v).M)
      (canonicalValuationSubring (Kv D v)) (Vv_comap D v) (piYddTemp hv) (N : ℕ) a) =
      kumV hv a N := by
  have h1 := CoordChange.cohomologous_repCocycle_kumAug
    (E := (Xv D v).E) (ℓ := (Xv D v).level) (M := (Xv D v).M) (canonicalValuationSubring (Kv D v))
    (Vv_comap D v) (piYddTemp hv) (N : ℕ) (actDD (augTemp D v) (psiMu (N : ℕ)) (piYddTemp hv))
    (actDD_augTemp_smul hv N) a (rootV D v N a) (rootV_pow N a)
  have h3 := pullEtaT_comp_aug (pivEquivTemp D v hv)
      (augT (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v))
      (piYddTemp hv) (kummerCocycleK (N : ℕ) a (rootV D v N a) (rootV_pow N a))
  have h5 := congrArg (fun f => (QuotientGroup.mk (pullEtaT (pivEquivTemp D v hv) f) :
    ClsV hv N)) (funext (kumAug_pt hv N a))
  refine Eq.trans (clsVFun_eq_of_cohomologous hv N _ _ h1) (Eq.trans h5 ?_)
  exact (congrArg QuotientGroup.mk h3).trans (kumV_apply hv a N).symm

/-! ### The Frobenius-like container, `Θ_F` and `Ψ_F` at `v` -/

/-- **The Frobenius-like container at `v`** (`CoordChange.FrobCont` at `K_v`, `q_v`, `s_v`): the
families `(f_N)_{N ≥ 1}` of units of the coordinate rings of the levels `L (N-1)` of the chosen
theta system of `E_{q_v} ∖ {O}`. -/
abbrev FrobContV : Type :=
  CoordChange.FrobCont (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff

/-- The constants `K_v^× → FrobContV`. -/
abbrev constFV : (Kv D v)ˣ →* FrobContV hv :=
  CoordChange.constF (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff

/-- **`Θ_F` at `v`**: MR14's theta level units `(η_{N-1})_N` of the chosen system. -/
abbrev thetaFV : FrobContV hv :=
  CoordChange.thetaF (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff

/-- **The Frobenius-like theta monoid `Ψ_F = O^×_{K_v} · Θ_F^ℕ`** at `v ∈ V^bad` (the analogue of
`Ψ_{F^Θ_v,id}` of IUT II, Ex. 3.2 (i); see the module docstring for the deviations). -/
def psiFrobV : Submonoid (FrobContV hv) :=
  envOf ((unitsKv D v).map (constFV hv)) (thetaFV hv)

/-! ### The Kummer map -/

/-- **The Kummer map of the Frobenius-like container** at `v`: `kumFrob` at every level (tempered
Kummer classes pulled back along `ι`), followed by `clsV`. Under the flagged
`ThetaYddCompatV hv`. -/
abbrev kumFrobV (h : ThetaYddCompatV hv) : FrobContV hv →* ∀ N : ℕ+, ClsV hv N :=
  CoordChange.kumFrobComp (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
    hgp_Xv_le (tateS hv).hC (Vv_comap D v) (piYddTemp hv) h (clsV hv)

-- `with_reducible`: at default transparency the elaborator unfolds the `FunLike` coercions of
-- both sides at the genuine objects (minutes); the two sides agree up to reducible unfolding
/-- **`kumFrobV Θ_F = ∞θ_env`**. **By definition** (`kumFrob_thetaFrob`, `infTheta`); not a proof
of IUT II, Prop. 3.3. -/
theorem kumFrobV_thetaFV (h : ThetaYddCompatV hv) : kumFrobV hv h (thetaFV hv) = infTheta hv h := by
  have e0 := CoordChange.kumFrobComp_thetaF (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) (piYddTemp hv) h (clsV hv)
  have e1 : kumFrobV hv h (thetaFV hv) = fun N => clsV hv N (CoordChange.thetaClassPull
      (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff hgp_Xv_le (tateS hv).hC
      (Vv_comap D v) (piYddTemp hv) h (N : ℕ)) := by
    with_reducible exact e0
  exact e1.trans (funext fun N => clsV_thetaClassV hv h N)

-- `with_reducible` as in `kumFrobV_thetaFV`
/-- **On the constants, `kumFrobV` is the Kummer map `kumV` of `K_v` through the augmentation**
(**proved**, `CoordChange.kumFrobComp_constF` and `clsV_kumAug`). -/
theorem kumFrobV_constFV (h : ThetaYddCompatV hv) (a : (Kv D v)ˣ) :
    kumFrobV hv h (constFV hv a) = kumV hv a := by
  have e0 := CoordChange.kumFrobComp_constF (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
    mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) (piYddTemp hv) h (clsV hv) a
  have e1 : kumFrobV hv h (constFV hv a) = fun N => clsV hv N (CoordChange.kumAug
      (E := (Xv D v).E) (ℓ := (Xv D v).level) (M := (Xv D v).M)
      (canonicalValuationSubring (Kv D v)) (Vv_comap D v) (piYddTemp hv) (N : ℕ) a) := by
    with_reducible exact e0
  exact e1.trans (funext fun N => clsV_kumAug hv N a)

/-- **The Kummer image of the constants `O^×_{K_v}` is `M^×_TM`** (**proved**). -/
theorem map_unitsF (h : ThetaYddCompatV hv) :
    ((unitsKv D v).map (constFV hv)).map (kumFrobV hv h) = infUnitKum hv := by
  rw [Subgroup.map_map]
  exact congrArg (fun f => (unitsKv D v).map f) (MonoidHom.ext (kumFrobV_constFV hv h))

/-- The target of the Kummer map of `Ψ_F` is `∞Ψ_env` (**proved**, `map_unitsF`). -/
theorem envOf_kum_eq (h : ThetaYddCompatV hv) :
    envOf (((unitsKv D v).map (constFV hv)).map (kumFrobV hv h)) (kumFrobV hv h (thetaFV hv)) =
      infPsiEnv hv h := by
  rw [map_unitsF, kumFrobV_thetaFV]
  rfl

/-- **`kumFrobV(Ψ_F) = ∞Ψ_env`** (**proved**). -/
theorem map_psiFrobV (h : ThetaYddCompatV hv) :
    (psiFrobV hv).map (kumFrobV hv h) = infPsiEnv hv h :=
  (map_envOf _ _ _).trans (envOf_kum_eq hv h)

/-- **The Kummer map `Ψ_F → ∞Ψ_env`** (with the target written as `κ(O^×) · κ(Θ_F)^ℕ`, equal to
`infPsiEnv` by `envOf_kum_eq`). -/
def kumPsiV (h : ThetaYddCompatV hv) :
    psiFrobV hv →* envOf (((unitsKv D v).map (constFV hv)).map (kumFrobV hv h))
      (kumFrobV hv h (thetaFV hv)) :=
  envKum (kumFrobV hv h) _ _

/-- **`Ψ_F → ∞Ψ_env` is surjective** (**proved**). -/
theorem kumPsiV_surjective (h : ThetaYddCompatV hv) : Function.Surjective (kumPsiV hv h) :=
  envKum_surjective _ _ _

/-- No positive power of `∞θ_env` is the Kummer class of an element of `O^×_{K_v}` (WP-F2). -/
lemma kum_theta_pow_notMem (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : ∀ k : ℕ, 0 < k → kumFrobV hv h (thetaFV hv) ^ k ∉
      ((unitsKv D v).map (constFV hv)).map (kumFrobV hv h) := by
  rw [map_unitsF, kumFrobV_thetaFV]
  exact infTheta_pow_notMem hv h (thetaGeomNontriv hv h hc hs)

/-- **`Θ_F` is not a unit of `Ψ_F`** (**proved**: its Kummer image `∞θ_env` is not a unit). -/
theorem thetaFV_notMem_units (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : thetaFV hv ∉ unitsOf (psiFrobV hv) := by
  rw [psiFrobV, theta_mem_unitsOf_envOf_iff]
  rintro ⟨k, hk, hmem⟩
  exact kum_theta_pow_notMem hv h hc hs k hk (by rw [← map_pow]; exact ⟨_, hmem, rfl⟩)

set_option maxHeartbeats 1000000 in
-- the Kummer maps are unfolded at the genuine objects
/-- **`Ψ_F → ∞Ψ_env` is injective iff `kumV` is injective on `O^×_{K_v}`** (**proved**; under
`PivCountable D v`, `PivGalSurj D v` through WP-F2). The right-hand side is **not proved**. -/
theorem kumPsiV_injective_iff (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) :
    Function.Injective (kumPsiV hv h) ↔
      Function.Injective ((kumV hv).comp (unitsKv D v).subtype) := by
  refine (envKum_injective_iff _ _ _ (kum_theta_pow_notMem hv h hc hs)).trans ⟨fun H a b hab => ?_,
    fun H x y hxy => ?_⟩
  · have e := @H ⟨constFV hv a, a, a.2, rfl⟩ ⟨constFV hv b, b, b.2, rfl⟩ (by
      exact (kumFrobV_constFV hv h a).trans (hab.trans (kumFrobV_constFV hv h b).symm))
    exact Subtype.ext (CoordChange.constF_injective _ _ _ _ (congrArg Subtype.val e))
  · obtain ⟨_, a, ha, rfl⟩ := x
    obtain ⟨_, b, hb, rfl⟩ := y
    have e : kumV hv a = kumV hv b :=
      (kumFrobV_constFV hv h a).symm.trans (hxy.trans (kumFrobV_constFV hv h b))
    have hab : a = b := congrArg Subtype.val (@H ⟨a, ha⟩ ⟨b, hb⟩ e)
    subst hab
    rfl

/-! ### Injectivity (WP-KUMINJ): the Kummer isomorphism `Ψ_F ≅ ∞Ψ_env` -/

/-- **`aug(Π^tp_Ÿ̲)` has finite index in `G_{K_v}`** (**proved** from the debts `PivCountable D v`,
`PivGalSurj D v`): `Π^tp_Y̲ = Ker χ_v ↠ G_{K_v}` (`hsurj_of_piv`, WP-CYC2) and
`Π^tp_Ÿ̲ = Ker(χ_v, ε_v)` with `ε_v` valued in `ℤ/2` (`finiteIndex_map_ker_prod`); so the index
is at most `2`. -/
theorem finiteIndex_map_piYddTemp (hc : PivCountable D v) (hs : PivGalSurj D v) :
    ((piYddTemp hv).map (augTemp D v)).FiniteIndex :=
  finiteIndex_map_ker_prod (augTemp D v) (chiTemp hv) (epsTemp hv) (hsurj_of_piv hc hs)

/-- The same for `Π_Ÿ̲ ⊆ Π_v` and `augV` (transport along `pivEquivTemp`). -/
theorem finiteIndex_map_piYddV (hc : PivCountable D v) (hs : PivGalSurj D v) :
    ((piYddV hv).map (augV hv)).FiniteIndex := by
  haveI := finiteIndex_map_piYddTemp hv hc hs
  refine Subgroup.finiteIndex_of_le (H := (piYddTemp hv).map (augTemp D v)) ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨(pivEquivTemp D v hv).symm g, ?_, ?_⟩
  · change (pivEquivTemp D v hv) ((pivEquivTemp D v hv).symm g) ∈ piYddTemp hv
    rwa [ContinuousMulEquiv.apply_symm_apply]
  · change augTemp D v ((pivEquivTemp D v hv) ((pivEquivTemp D v hv).symm g)) = augTemp D v g
    rw [ContinuousMulEquiv.apply_symm_apply]

/-- **The Kummer map `kumV : K_v^× → ∏_N ClsV N` is injective** (**proved**, from the debts
`PivCountable D v`, `PivGalSurj D v` only): `MonoTheta.kumHom_injective` with `K_v` finite over
`ℚ_{p_v}` (`LocalConstruct.finite_padicAlgebra`) and `aug(Π_Ÿ̲)` of finite index
(`finiteIndex_map_piYddV`). The proof uses `⋂_N (L^×)^N = 1` for the finite extension
`L = K̄_v^{aug(Π_Ÿ̲)}` of `K_v` (`Iut.Util.eq_one_of_forall_pow_eq_of_padic`). -/
theorem kumV_injective (hc : PivCountable D v) (hs : PivGalSurj D v) :
    Function.Injective (kumV hv) := by
  letI := padicAlg D v
  haveI : FiniteDimensional ℚ_[pv D v] (Kv D v) :=
    LocalConstruct.finite_padicAlgebra (p := pv D v) rfl
  haveI := finiteIndex_map_piYddV hv hc hs
  exact kumHom_injective (augV hv) (piYddV hv) (rootV D v) rootV_pow (pv D v)

/-- **`Ψ_F → ∞Ψ_env` is injective** (**proved**; `kumPsiV_injective_iff` and `kumV_injective`;
under `ThetaYddCompatV hv`, `PivCountable D v`, `PivGalSurj D v`). -/
theorem kumPsiV_injective (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : Function.Injective (kumPsiV hv h) :=
  (kumPsiV_injective_iff hv h hc hs).2 (by
    rw [MonoidHom.coe_comp]
    exact (kumV_injective hv hc hs).comp Subtype.val_injective)

/-- **The Kummer isomorphism `Ψ_F ≅ ∞Ψ_env`** at `v ∈ V^bad` (the analogue, for the
Frobenius-like monoid `Ψ_F` of this file, of IUT II, Prop. 3.3 (i): "`∞Ψ_{†F^Θ_v,α} ⥲
∞Ψ^ι_env(M^Θ_∗)`"): `kumPsiV` (**proved** bijective: `kumPsiV_surjective`, `kumPsiV_injective`)
followed by `envOf_kum_eq` (target `= infPsiEnv`). Not the paper's statement: see the module
docstring for the deviations (MR14's level units instead of the Frobenioid-theoretic `Θ_v`,
`ℕ`-exponents, no `Π_v`-conjugates, no equivariance). -/
def kumPsiVEquiv (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    psiFrobV hv ≃* infPsiEnv hv h :=
  (MulEquiv.ofBijective (kumPsiV hv h)
    ⟨kumPsiV_injective hv h hc hs, kumPsiV_surjective hv h⟩).trans
    (MulEquiv.submonoidCongr (envOf_kum_eq hv h))

/-- `kumPsiVEquiv` is the Kummer map `kumFrobV` on elements (**by definition**). -/
lemma kumPsiVEquiv_apply (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v)
    (x : psiFrobV hv) : (kumPsiVEquiv hv h hc hs x : ∀ N, ClsV hv N) = kumFrobV hv h x :=
  rfl

/-! ### Compatibility with the splittings up to torsion -/

/-- `kumFrobV` maps `Ψ_F^⊥ = ⟨Θ_F, Ψ_F^μ⟩` into `∞Ψ⊥_env` (**proved**). -/
theorem kumFrobV_mem_perp (h : ThetaYddCompatV hv) {c : FrobContV hv}
    (hc : c ∈ perpOf (psiFrobV hv) (thetaFV hv)) : kumFrobV hv h c ∈ infPsiPerp hv h := by
  have := map_mem_perpOf (kumFrobV hv h) _ _ hc
  rw [envOf_kum_eq, kumFrobV_thetaFV] at this
  exact this

/-- `kumFrobV` maps the units of `Ψ_F` into `∞Ψ^×_env` (**proved**). -/
theorem kumFrobV_mem_units (h : ThetaYddCompatV hv) {c : FrobContV hv}
    (hc : c ∈ unitsOf (psiFrobV hv)) : kumFrobV hv h c ∈ infPsiUnits hv h := by
  have := map_mem_unitsOf (kumFrobV hv h) _ _ hc
  rwa [envOf_kum_eq] at this

/-- `kumFrobV` maps the torsion of `Ψ_F` into `∞Ψ^μ_env` (**proved**). -/
theorem kumFrobV_mem_tors (h : ThetaYddCompatV hv) {c : FrobContV hv}
    (hc : c ∈ torsionOf (psiFrobV hv)) : kumFrobV hv h c ∈ infPsiTors hv h := by
  have := map_mem_torsionOf (kumFrobV hv h) _ _ hc
  rwa [envOf_kum_eq] at this

/-! ### The Frobenius-like row of IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad` -/

/-- **The Frobenius-like row of IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`** (IUT III, Prop. 2.1
(ii), (iii); IUT II, Prop. 3.3 (i), 3.4 (i)), for `Ψ_F = O^×_{K_v} · Θ_F^ℕ` (MR14's level units, not
the Hodge theater's tempered Frobenioid; module docstring) and WP-iii3's `∞Ψ_env`, under the
flagged `h : ThetaYddCompatV hv`. Conjuncts, and how each holds:

1. `κ(Θ_F) = ∞θ_env` — **by definition**;
2. `κ(a) = kumV a` for `a ∈ K_v^×` (Kummer classes of constants through the augmentation) —
   **proved**;
3. `κ(Ψ_F) = ∞Ψ_env` (so `Ψ_F ↠ ∞Ψ_env`) — **proved** from 1, 2;
4. `Θ_F` is not a unit of `Ψ_F` — **proved** (WP-F2, debts `PivCountable`, `PivGalSurj`);
5. `κ` maps `Ψ_F^⊥`, `Ψ_F^×`, `Ψ_F^μ` into `∞Ψ⊥_env`, `∞Ψ^×_env`, `∞Ψ^μ_env` — **proved**;
6. `kumV : K_v^× → ∏_N ClsV N` is injective, and hence `Ψ_F → ∞Ψ_env` is injective — **proved**
   (WP-KUMINJ; same debts as 4). With 3 this is the Kummer isomorphism `Ψ_F ≅ ∞Ψ_env`
   (`kumPsiVEquiv`). -/
def FrobRowV (h : ThetaYddCompatV hv) : Prop :=
  kumFrobV hv h (thetaFV hv) = infTheta hv h ∧
    (∀ a : (Kv D v)ˣ, kumFrobV hv h (constFV hv a) = kumV hv a) ∧
    (psiFrobV hv).map (kumFrobV hv h) = infPsiEnv hv h ∧
    thetaFV hv ∉ unitsOf (psiFrobV hv) ∧
    ((∀ c ∈ perpOf (psiFrobV hv) (thetaFV hv), kumFrobV hv h c ∈ infPsiPerp hv h) ∧
      (∀ c ∈ unitsOf (psiFrobV hv), kumFrobV hv h c ∈ infPsiUnits hv h) ∧
      (∀ c ∈ torsionOf (psiFrobV hv), kumFrobV hv h c ∈ infPsiTors hv h)) ∧
    (Function.Injective (kumV hv) ∧ Function.Injective (kumPsiV hv h))

/-- **`FrobRowV`** from the flagged `ThetaYddCompatV hv` and the debts `PivCountable D v`,
`PivGalSurj D v` (conjuncts of `Phase1StripHyp`). Not a proof of IUT II, Prop. 3.3 (see
`FrobRowV`). -/
theorem frobRowV (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    FrobRowV hv h :=
  ⟨kumFrobV_thetaFV hv h, kumFrobV_constFV hv h, map_psiFrobV hv h,
    thetaFV_notMem_units hv h hc hs,
    ⟨fun _ hc => kumFrobV_mem_perp hv h hc, fun _ hc => kumFrobV_mem_units hv h hc,
      fun _ hc => kumFrobV_mem_tors hv h hc⟩,
    ⟨kumV_injective hv hc hs, kumPsiV_injective hv h hc hs⟩⟩

end Iut.Multiradial.Kummer

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
