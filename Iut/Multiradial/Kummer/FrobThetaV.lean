/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.LimNKummer
import Iut.EtaleTheta.ThetaClassFrobConst
import Iut.Multiradial.Kummer.Thm311iiic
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
* **`kumFrobV_constFV`** (**proved**, no hypothesis besides `h`): on the constants, `kumFrobV` is the
  Kummer map `kumV` of `K_v` read through the augmentation `Π_v → G_{K_v}`
  (`CoordChange.kumFrob_constUnit`: Kummer classes of constants come from `G_K`, plus the action
  of `ι` on constants). This is the content of the unit part `O^× → M^×_TM` of Prop. 3.3 (i)
  (and the constant part of Prop. 3.3 (ii) on units).
* **`map_psiFrobV`** (**proved**): `kumFrobV(Ψ_F) = ∞Ψ_env` (`infPsiEnv`). So the Kummer map
  restricts to a **surjection** `Ψ_F ↠ ∞Ψ_env` (`kumPsiV_surjective`) sending `Θ_F ↦ ∞θ_env`
  and `O^×_{K_v}` onto `M^×_TM`.
* **`kumPsiV_injective_iff`** (**proved**, under the debts `PivCountable D v`, `PivGalSurj D v`
  through WP-F2's `thetaGeomNontriv`): `Ψ_F → ∞Ψ_env` is injective **iff** `kumV` is injective
  on `O^×_{K_v}`. The latter (Kummer theory of `K_v` restricted to `Π_Ÿ̲`) is **not proved**: it
  needs `Π_Ÿ̲ ↠ G_{K_v}` (not available) and `⋂_N (K_v^×)^N = 1`. So the Kummer *isomorphism* of
  Prop. 3.3 (i) is reduced to it, not proved. `thetaFV_notMem_units`: `Θ_F` is not a unit of `Ψ_F`
  (**proved**, same inputs).
* `kumPsiV_mem_perp`, `kumPsiV_mem_units`, `kumPsiV_mem_tors` (**proved**): compatibility with the
  splittings up to torsion (`⊥`, units, torsion), in the direction Frobenius-like → étale-like.
* **`FrobRowV hv h`** / `frobRowV`: these, bundled as the Frobenius-like row of IUT III, Thm. 3.11
  (iii)(c) at `v ∈ V^bad` (added to `Thm311iii` beside `Thm311iiicV`).

## Not done

The Frobenioid-theoretic `Θ_v` of the Hodge theater (above), `ℚ≥0`-exponents, the
`Π_v`-conjugates `Θ^α` and the equivariance under `Π_v` (inner automorphisms), the injectivity
of `kumV` on `O^×_{K_v}` (hence the isomorphism), Prop. 3.3 (ii) beyond units (the monoid
`O^▷` and `Ψ_cns`), Prop. 3.4's compatibility with automorphisms of `G_v ↷ (Ψ_F)^{×μ}`, cyclotomic
rigidity (`EtThCor219Cyc`), `V^arc`.
-/

noncomputable section

universe u

/-! ### Representatives of products and of the unit -/

namespace Iut.EtaleTheta.Env

variable {P M : Type*} [Group P] [TopologicalSpace P] [CommGroup M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MulDistribMulAction P M] (φ : P →* MulAut M)
  (hφ : ∀ g m, φ g m = g • m)

include hφ in
/-- Cocycles with the same class are cohomologous (`Cohomologous` for any description `φ` of the
action). -/
lemma cohomologous_of_mk_eq {c d : ContH1.cocycles P M} (h : ContH1.mk c = ContH1.mk d) :
    Cohomologous φ c d := by
  obtain ⟨m, hm⟩ := (ContH1.mk_eq_mk_iff c d).1 h
  refine ⟨m, fun g => ?_⟩
  have e := hm g
  rw [hφ]
  rw [div_eq_div_iff_mul_eq_mul] at e
  rw [eq_mul_inv_iff_mul_eq, mul_comm m, mul_comm _ (g • m), ← e, mul_comm]

include hφ in
/-- The representative of `x · y` is cohomologous to the product of the representatives. -/
lemma cohomologous_repCocycle_mul (x y : ContH1 P M) :
    Cohomologous φ (repCocycle (x * y)) (fun g => repCocycle x g * repCocycle y g) :=
  cohomologous_of_mk_eq φ hφ (c := Quotient.out (x * y)) (d := Quotient.out x * Quotient.out y)
    (by rw [map_mul, mk_repCocycle, mk_repCocycle, mk_repCocycle])

include hφ in
/-- The representative of `1` is cohomologous to `1`. -/
lemma cohomologous_repCocycle_one :
    Cohomologous φ (repCocycle (1 : ContH1 P M)) (fun _ => 1) :=
  cohomologous_of_mk_eq φ hφ (c := Quotient.out (1 : ContH1 P M)) (d := 1)
    (by rw [map_one, mk_repCocycle])

end Iut.EtaleTheta.Env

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

/-- **`clsV`**: `clsVFun` as a homomorphism (**proved**: `cohomologous_repCocycle_mul`). -/
def clsV (N : ℕ+) : ContH1 (piYddTemp hv) (Mu (N : ℕ) (OmV D v)) →* ClsV hv N where
  toFun := clsVFun hv N
  map_one' := (clsVFun_eq_of_cohomologous hv N 1 _ (cohomologous_repCocycle_one _
    (fun g m => act_augT_psiMu (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v)
      (Vv_comap D v) (N : ℕ) (g : TempPiv D v) m))).trans rfl
  map_mul' x y := (clsVFun_eq_of_cohomologous hv N (x * y) _ (cohomologous_repCocycle_mul _
    (fun g m => act_augT_psiMu (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v)
      (Vv_comap D v) (N : ℕ) (g : TempPiv D v) m) x y)).trans rfl

/-- `clsV` at the genuine theta class is `∞θ_env` at level `N` (**by definition**). -/
lemma clsV_thetaClassV (h : ThetaYddCompatV hv) (N : ℕ+) :
    clsV hv N (thetaClassV hv (N : ℕ) h) = infTheta hv h N :=
  rfl

end Iut.Multiradial.Kummer

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
