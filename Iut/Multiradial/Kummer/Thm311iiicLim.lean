/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.Thm311iiicTors
import Iut.Multiradial.MonoTheta.KummerLevel
import Iut.Util.SkipPremiseIndex

/-!
# IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`: the direct limit over `J` and (bv) (WP-GAPJ)

IUT III, Thm. 3.11 (iii)(c) (`references/iut3.txt`, l.9220–9240) compares the data `n,◦R` of
Cor. 2.3 with the data "that arises from the projective system of mono-theta environments […] via
the Kummer isomorphisms and poly-isomorphisms of projective systems of mono-theta environments
discussed in Proposition 2.1, (ii), (iii)"; at `v ∈ V^bad` these are the data (av)–(dv) of
Thm. 2.2 (ii) (IUT III Cor. 2.3, l.4077), among them (l.3746–3750)

  "(bv) `Πμ(M^Θ_∗(†D>,v)) ⊗ Q/Z` [cf. the discussion of Proposition 2.1, (iii)], relative to the
  natural isomorphism `Πμ(M^Θ_∗(†D>,v)) ⊗ Q/Z ⥲ ∞Ψ_env(†D>)^μ_v` of [IUTchII], Remark 1.5.2
  [cf. (av)]".

The monoid `∞Ψ_env(†D>)_v` is formed (IUT II, Prop. 3.1 and the discussion before it) over the
open subgroups `J ⊆ Π_v`, i.e. with the Kummer theory of all finite extensions of `K_v`. WP-iii3
(`Kummer/ThetaLink3.lean`) formed it only at `J = Π_v`; WP-GAP2 (`Kummer/Thm311iiicTors.lean`)
computed its torsion there, `∞Ψ^μ_env = kumV(μ(K_v))`. This file forms the **system over the
open subgroups `J_L = aug⁻¹(G_L) ⊆ Π_v`**, `L` running through the finite extensions of `K_v` in
`Ω`, with WP-iii3's construction at each level, and its **direct limit** on torsion.

## The construction, and which inputs it uses (honesty requirement (1))

Generic part: `MonoTheta/KummerLevel.lean`. At the genuine objects (`k = K_v`, `Ω = OmV D v`,
`Π_X = Π_v`, `aug = augV hv`, `Π_Ÿ = piYddV hv`, `O = O_{K_v}`, `θ = infTheta hv h`):

* `G_L ⊆ G_{K_v}` the automorphisms of `k̄` fixing `L`, identified with `Gal(k̄/L)`;
* `J_L = aug⁻¹(G_L) ⊆ Π_v`, the augmentation `J_L → G_L`, `Π_Ÿ̲ ∩ J_L`;
* classes `Π_Ÿ̲ ∩ J_L → μ_N` modulo coboundaries, the Kummer map `kum_L : L^× → ∏_N Cls_L N` of
  `L` (chosen roots; classes independent of them);
* `M^×_TM(J_L) = kum_L(O^×_L)`, `O^×_L` the units of `L` integral, with their inverses, over
  `O_{K_v}`;
* `∞θ(J_L)` = the restriction of WP-iii3's `∞θ_env` to `Π_Ÿ̲ ∩ J_L`;
* `∞Ψ_env(J_L) = M^×_TM(J_L) · ∞θ(J_L)^ℕ` (`envL`), the transition maps `J_L ⊇ J_{L'}` by
  restriction, and the direct limit `lim_L ∞Ψ^μ_env(J_L)` (Mathlib's `DirectLimit`).

So the system depends on `D` and `v` only through the inputs of WP-iii3's `infPsiEnv` (`Π_v` with
its Galois presentation, `Π_Ÿ̲`, `K_v ⊆ Ω`, MR14's chosen theta system pulled back along `ι`),
plus chosen roots at each level (classes independent of them). Proofs use, besides
`h : ThetaYddCompatV hv` (proved, `thetaYddCompatV`), the debts `PivCountable D v`,
`PivGalSurj D v` (through WP-F2's `thetaGeomNontriv` and WP-KUMINJ's `finiteIndex_map_piYddV`),
available under `Phase1Hyp`; no new debt, `Phase1Hyp` unchanged.

## Results, and how they hold (honesty requirement (2))

* **`torsionOf_envL`** at every level (**proved**): `∞Ψ^μ_env(J_L) = kum_L(μ(L))`. The proof
  restricts the two `J = Π_v` arguments: geometric elements lie in every `J_L`, so WP-F2's
  geometric nontriviality of `θ` holds at `J_L` and `θ|_{J_L}` adds no torsion; WP-KUMINJ's
  `kumHom_injective` applies to `L` since `aug(Π_Ÿ̲ ∩ J_L) = aug(Π_Ÿ̲) ∩ G_L` has finite index in
  `G_L`. **`kumL_injective`** (**proved**).
* The transitions (**proved**, `resLL_kumL`, `resL_kumHom`): restriction from `J_L` to `J_{L'}`
  (from `Π_v` to `J_L`) sends the Kummer class of `a ∈ L^×` (`a ∈ K_v^×`) to the Kummer class of
  `a ∈ L'^×` (`a ∈ L^×`); they map `∞Ψ_env` into `∞Ψ_env` and torsion into torsion (in particular
  WP-GAP2's `∞Ψ^μ_env` at `J = Π_v` into every level). That the restriction of `θ` is the theta
  class at `J_L` holds **by construction** (it is defined so).
* **(bv) for the direct limit** (`limMuEquiv`, **proved**): `lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)`, the
  group of **all** roots of unity of `Ω` (equivalently of `k̄`), the class of `kum_L(ζ)` going to
  `ζ`. Content: the level-wise torsion computation, the compatibility of the Kummer isomorphisms
  with the transitions, and that every root of unity lies in a finite extension `K_v(ζ)`.
* **`Thm311iiicLimV`** / `thm311iiicLimV`: these, bundled as a conjunct of `Thm311iii`.

## What this is not (precisely)

* **Not all open `J`.** The index set is the `J_L = aug⁻¹(G_L)` (those open subgroups containing
  the geometric part `ker aug`), not all open subgroups of `Π_v`. For torsion and units only the
  field `K_J = k̄^{aug(J)}` matters, and `J ⊆ J_{K_J}`; the comparison of the level `J` with the
  level `J_{K_J}` (restriction is injective on the torsion) is **not** formalised. That `J_L` is
  open in `Π_v`, and that `K_{J_L} = L`, are not formalised either (not needed for the
  statements).
* **`μ(Ω)` in place of `Πμ ⊗ Q/Z`.** The paper's source is the exterior cyclotome `Πμ` of the
  mono-theta environments tensored with `Q/Z`; here the limit is identified with the roots of
  unity `μ(Ω)` of the base field through the Kummer maps (field side). The isomorphism
  `Πμ ⊗ Q/Z ≅ μ_∞` (cyclotomic rigidity for the environments, IUT II Rem. 1.5.2, debt
  `EtThCor219Cyc`) is **not** used or formalised.
* **Only the torsion is passed to the limit.** The direct limit of the whole monoids
  `∞Ψ_env(J_L)` and of their `×μ`-parts, and the extension of WP-GAP3's `κ` to an isomorphism
  onto all of `O^{×μ}(G_v)` (the comparison of the `O^×_L/μ(L)` with the lattices of the open
  subgroups of `G_v`, through `ι` extended to `k̄ → \bar{ℚ}_p`), are **not** done.
* Cyclotomic rigidity, (dv), the Frobenius-like row over `J`, `V^arc`: as in
  `Kummer/Thm311iiicTors.lean`.
-/

noncomputable section

namespace Iut.Multiradial.Kummer

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN Iut.Multiradial.PrimeStrip
  Iut.Multiradial.MonoTheta NumberField KummerTheory
open TemperedFundamentalGroups (canonicalValuationSubring)

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-- WP-F2's `ThetaGeomNontriv` is the generic `GeomNontriv` for `∞θ_env` (the evaluation of a
class at a geometric element is the value of its representative, by definition). -/
lemma geomNontriv_infTheta (h : ThetaYddCompatV hv) (hθ : ThetaGeomNontriv hv h) :
    GeomNontriv (augV hv) (piYddV hv) (infTheta hv h) :=
  geomNontriv_mk (augV hv) (piYddV hv)
    (fun N => thetaCocV hv (N : ℕ) (thetaClassV hv (N : ℕ) h)) hθ

variable (D v) in
/-- The finite extensions `L/K_v` in `Ω` (the index set of the levels `J_L`). -/
abbrev FinExtV : Type := FinExt (Kv D v) (OmV D v)

/-- **`∞Ψ_env(J_L)`** at the genuine objects. -/
abbrev envLV (h : ThetaYddCompatV hv) (L : FinExtV D v) :
    Submonoid (∀ N, ClsL (augV hv) (piYddV hv) L.1 N) :=
  envL (augV hv) (piYddV hv) (canonicalValuationSubring (Kv D v)) (infTheta hv h) L.1

/-- **`lim_L ∞Ψ^μ_env(J_L)`** at the genuine objects. -/
abbrev torsLimV (h : ThetaYddCompatV hv) : Type :=
  TorsLim (augV hv) (piYddV hv) (canonicalValuationSubring (Kv D v)) (infTheta hv h)

/-- **IUT III, Thm. 3.11 (iii)(c) at `v ∈ V^bad`, the direct limit over `J` on torsion**
(WP-GAPJ; for WP-iii3's construction at the levels `J_L = aug⁻¹(G_L)`, under
`h : ThetaYddCompatV hv`). Conjuncts, and how each holds:

1. for every finite `L/K_v` in `Ω`: `∞Ψ^μ_env(J_L) = kum_L(μ(L))` (**proved**,
   `torsionOf_envL`), and
2. `kum_L` is injective (**proved**, `kumL_injective`);
3. restriction `Π_v ⊇ J_L` sends `kumV a` to `kum_L a` (`a ∈ K_v^×`, **proved**) and maps
   WP-GAP2's `∞Ψ^μ_env` into `∞Ψ^μ_env(J_L)` (**proved**);
4. restriction `J_L ⊇ J_{L'}` sends `kum_L a` to `kum_{L'} a` (**proved**);
5. **(bv) for the limit**: there is an isomorphism `lim_L ∞Ψ^μ_env(J_L) ≃* μ(Ω)` (all roots of
   unity) sending the class of `x ∈ ∞Ψ^μ_env(J_L)` with `x = kum_L ζ` to `ζ` (**proved**,
   `limMuEquiv`; the map is determined by this property).

What this is **not** (module docstring): not all open `J` (only the `J_L`); `μ(Ω)` in place of
`Πμ ⊗ Q/Z` (no cyclotomic rigidity); only the torsion is passed to the limit (not the whole
`∞Ψ_env`, not the `×μ`-part, not the extension of WP-GAP3's `κ` onto `O^{×μ}(G_v)`). -/
def Thm311iiicLimV (h : ThetaYddCompatV hv) : Prop :=
  (∀ L : FinExtV D v, torsionOf (envLV hv h L) =
      (CommGroup.torsion L.1ˣ).map (kumL (augV hv) (piYddV hv) L.1)) ∧
    (∀ L : FinExtV D v, Function.Injective (kumL (augV hv) (piYddV hv) L.1)) ∧
    (∀ (L : FinExtV D v) (a : (Kv D v)ˣ), resL (augV hv) (piYddV hv) L.1 (kumV hv a) =
      kumL (augV hv) (piYddV hv) L.1 (Units.map (algebraMap (Kv D v) L.1 : Kv D v →* L.1) a)) ∧
    (∀ (L : FinExtV D v) (c : ∀ N, ClsV hv N), c ∈ infPsiTors hv h →
      resL (augV hv) (piYddV hv) L.1 c ∈ torsionOf (envLV hv h L)) ∧
    (∀ (L L' : FinExtV D v) (hLL : L ≤ L') (a : L.1ˣ),
      resLL (augV hv) (piYddV hv) (L := L.1) (L' := L'.1) hLL
          (kumL (augV hv) (piYddV hv) L.1 a) =
        kumL (augV hv) (piYddV hv) L'.1
          (Units.map (IntermediateField.inclusion (E := L.1) (F := L'.1) hLL : L.1 →* L'.1) a)) ∧
    ∃ e : torsLimV hv h ≃* CommGroup.torsion (OmV D v)ˣ,
      ∀ (L : FinExtV D v)
        (x : TorsL (augV hv) (piYddV hv) (canonicalValuationSubring (Kv D v)) (infTheta hv h) L)
        (ζ : CommGroup.torsion L.1ˣ),
        (x : ∀ N, ClsL (augV hv) (piYddV hv) L.1 N) = kumL (augV hv) (piYddV hv) L.1 ζ →
          e ⟦⟨L, x⟩⟧ = muIncl L.1 ζ

/-- **`Thm311iiicLimV`** from `ThetaYddCompatV hv` and the debts `PivCountable D v`,
`PivGalSurj D v` (WP-F2's `thetaGeomNontriv`, WP-KUMINJ's `finiteIndex_map_piYddV`,
`LocalConstruct.finite_padicAlgebra`). -/
theorem thm311iiicLimV (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    Thm311iiicLimV hv h := by
  letI := padicAlg D v
  haveI : FiniteDimensional ℚ_[pv D v] (Kv D v) :=
    LocalConstruct.finite_padicAlgebra (p := pv D v) rfl
  haveI := finiteIndex_map_piYddV hv hc hs
  have hθ := geomNontriv_infTheta hv h (thetaGeomNontriv hv h hc hs)
  refine ⟨fun L => torsionOf_envL _ _ _ _ L.1 hθ (pv D v),
    fun L => kumL_injective _ _ L.1 (pv D v),
    fun L a => resL_kumHom _ _ L.1 (rootV D v) rootV_pow a,
    fun L c hc' => ⟨resL_mem_envL _ _ _ _ L.1 (rootV D v) rootV_pow hc'.1,
      MonoidHom.isOfFinOrder _ hc'.2⟩,
    fun L L' hLL a => resLL_kumL _ _ hLL a,
    limMuEquiv _ _ _ _ hθ (pv D v), fun L x ζ hx => limMuEquiv_mk _ _ _ _ hθ (pv D v) L x ζ hx⟩

end Iut.Multiradial.Kummer

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
