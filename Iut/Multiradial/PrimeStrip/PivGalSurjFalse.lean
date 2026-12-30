/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Input
import Iut.Multiradial.PrimeStrip.GalFibreCounter
import Pi1.Orbifold.Smooth

/-!
# `PivGalSurjO D v` is false given two inputs at `X̲_v` (WP-GFS2)

`PivGalSurjO D v` (`PrimeStrip/PivBadH3.lean`) is `GalFibreSurj` (tfg's class `galO`) for the
Galois data `DGv D v` of the local model `X̲_v` at `v ∈ V^bad`. Until WP-GALOI it was the
conjunct `PivGalSurj D v` of `Phase1StripHyp D` (the hypothesis of the Phase I theorem); since
WP-GALOI `PivGalSurj D v` is `GalFibreSurjOI` for tfg's open-immersion class `galOI`
(`PrimeStrip/GalOI.lean`), to which the refutation below does **not** apply (its object is not in
`galOI`: `not_galOI_coverTateObj`, `PrimeStrip/GalOICounter.lean`).
`PrimeStrip/GalFibreCounter.lean` proves that `GalFibreSurj` fails as soon
as the base carries Tate data whose Tate level satisfies the side conditions of `galClassO` and a
topological double cover with a `4`-gon input. This file instantiates it at `DGv D v`:

* `TateLevelGalV hv := TateLevelGal (tateDataV hv)`: the side conditions of `galClassO` for the
  Tate level of `X̲_v` (iut's Tate data `tateDataV hv`, the Tate model of `E_v` with
  `π = s_v = q_v^{1/2}`). A **named hypothesis**, expected true (see `TateLevelGal`), **not
  proved**.
* `FourGonCoverV hv`: a finite étale domain `R'` over the coordinate ring `R` of `X̲_v` with a
  `FourGon.Input` for `tateDataV hv` (the `4`-gon model of `E_{q_v²}` over the Tate model of
  `E_v`, Vélu's formulas) and the deck involution `σ`. A **named hypothesis**, expected true:
  `R'` is the coordinate ring of the pullback of the `2`-isogeny `E_{q²} → E_q`, `u ↦ u`
  (topological on the dual graphs) along `X̲_v → E_v`; it is connected because the graph
  covering `X̲_v → X_v` has odd degree `ℓ`. The same data **are constructed** in iut for the
  Tate curve `E_q ∖ {O}` of MR14 (`Iut.EtaleTheta.exists_fourGonInput`, at the Galois data
  `DX t`); the transport to `X̲_v` (pullback along `X̲_v → X_v`, and the comparison of the
  Galois data of `X_v` with `DX t`) is **not done**.

**`not_pivGalSurjO`**: `TateLevelGalV hv → FourGonCoverV hv → ¬ PivGalSurjO D v`. So, unless
one of the two inputs fails, the **former** (pre-WP-GALOI) hypothesis of the Phase I theorem, with
`PivGalSurjO` in place of `PivGalSurj`, was false and the theorem was vacuous (WP-GFS2's
`not_phase1StripHyp`, removed by WP-GALOI together with that form of the hypothesis). The current
`Phase1StripHyp D` is **not** known to be false: no refutation of `PivGalSurj` is known. The
result depends on `D` only through `v ∈ V^bad`, the Galois data `DGv D v`, the Tate data
`tateDataV hv`, the base point `Vv D v` and the two inputs.
-/

open TemperedFundamentalGroups Pi1.Orbifold NumberField

namespace Iut.Multiradial.PrimeStrip

noncomputable section

open Iut.Anabelian

attribute [local instance low] Classical.propDecidable

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

instance smooth_DGv_R : Algebra.Smooth (Kv D v) (DGv D v).R := GaloisData.smooth_R _

instance isDomain_DGv_R : IsDomain (DGv D v).R :=
  inferInstanceAs (IsDomain (Genuine.galoisData _ _ _ false).R)

/-- **The side conditions of `galClassO` for the Tate level of `X̲_v`** (named hypothesis,
expected true, not proved): `TateLevelGal` for iut's Tate data `tateDataV hv`. -/
def TateLevelGalV : Prop := TateLevelGal (tateDataV hv)

/-- **A topological double cover of `X̲_v` with a `4`-gon input** (named hypothesis, expected
true, not proved; constructed in iut only for the Tate curve `E_q ∖ {O}`,
`Iut.EtaleTheta.exists_fourGonInput`): a finite étale domain `R'` over the coordinate ring of
`X̲_v`, injective structure map, with `FourGon.Input` for `tateDataV hv` and an `R`-involution `σ`
swapping `(x₁, y₁) ↔ (x₂, y₂)` such that every geometric point `R' → Ω` is `t` or `t ∘ σ` and
`x₁ ≠ x₂` at the base point `R' → Ω`. -/
def FourGonCoverV : Prop :=
  ∃ (R' : Type) (_ : CommRing R') (_ : Algebra (Kv D v) R') (_ : Algebra (DGv D v).R R')
    (_ : IsScalarTower (Kv D v) (DGv D v).R R') (_ : Algebra.Etale (DGv D v).R R')
    (_ : Module.Finite (DGv D v).R R') (_ : IsDomain R') (_ : Algebra R' (Genuine.Ω (Xv D v).E))
    (_ : IsScalarTower (Kv D v) R' (Genuine.Ω (Xv D v).E))
    (_ : IsScalarTower (DGv D v).R R' (Genuine.Ω (Xv D v).E))
    (I : TemperedFundamentalGroups.FourGon.Input (canonicalValuationSubring (Kv D v)) R'
      (tateDataV hv))
    (σ : R' ≃ₐ[(DGv D v).R] R'),
    Function.Injective (algebraMap (DGv D v).R R') ∧
      σ I.x₁ = I.x₂ ∧ σ I.y₁ = I.y₂ ∧ σ I.x₂ = I.x₁ ∧ σ I.y₂ = I.y₁ ∧
      (∀ t t' : R' →ₐ[(DGv D v).R] Genuine.Ω (Xv D v).E, t' = t ∨ t' = t.comp σ.toAlgHom) ∧
      algebraMap R' (Genuine.Ω (Xv D v).E) I.x₁ ≠ algebraMap R' (Genuine.Ω (Xv D v).E) I.x₂

/-- **`PivGalSurjO D v` is false** (the `galO` form, before WP-GALOI the conjunct `PivGalSurj`
of `Phase1StripHyp`), given the two inputs `TateLevelGalV hv` and `FourGonCoverV hv`
(`not_galFibreSurj_of_fourGon` at `DGv D v`, base point `Vv D v`). -/
theorem not_pivGalSurjO (hT : TateLevelGalV hv) (h4 : FourGonCoverV hv) :
    ¬ PivGalSurjO D v := by
  obtain ⟨R', _, _, _, _, _, _, _, _, _, _, I, σ, hinjR, h1, h2, h3, h4', hσ, hsep⟩ := h4
  have hp := AdicCompletion.exists_prime_canonical (D.V.sectFin v).maximalIdeal
  exact not_galFibreSurj_of_fourGon (Vv D v) (Vv_comap D v)
    ⟨hp.choose, hp.choose_spec.1, hp.choose_spec.2⟩ (GaloisData.ringKrullDim_R _) (tateDataV hv)
    hT R' I hinjR σ h1 h2 h3 h4' hσ hsep

end

end Iut.Multiradial.PrimeStrip
