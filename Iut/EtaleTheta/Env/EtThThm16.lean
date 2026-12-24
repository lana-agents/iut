/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.Genuine
import Iut.EtaleTheta.TempSlimPiX

/-!
# [EtTh] Thm. 1.6 for the étale theta class `thetaClassTemp` as a named debt (MR30 WP-B1, #14)

[EtTh] = S. Mochizuki, *The étale theta function and its Frobenioid-theoretic manifestations*,
Publ. RIMS 45 (2009). Theorem 1.6 ("Tempered Anabelian Rigidity of the Étale Theta Function",
`references/etth.txt`, pp. 22–23) says, for smooth log curves `X_α`, `X_β` of type `(1, 1)` over
finite extensions of `ℚ_p` with split multiplicative reduction and an isomorphism
`γ : Π^tp_{X_α} ≅ Π^tp_{X_β}` of topological groups:

* "(i) We have: `γ(Π^tp_{Ÿ_α}) = Π^tp_{Ÿ_β}`."
* "(ii) `γ` induces an isomorphism `(Δ_Θ)_α ≅ (Δ_Θ)_β` that is compatible with the surjections
  `H¹(G_K̈, Δ_Θ) ≅ H¹(G_K̈, Ẑ(1)) ≅ (K̈^×)^∧ ↠ Ẑ` determined by the valuations…"
* "(iii) The isomorphism of cohomology groups induced by `γ` maps the classes
  `O^×_{K̈_α} · η̈^Θ_α ∈ H¹(Π^tp_{Ÿ_α}, (Δ_Θ)_α)` of Proposition 1.3 for `X_α` to some
  `Π^tp_{X_β}/Π^tp_{Y_β} ≅ ℤ`-conjugate of the corresponding classes
  `O^×_{K̈_β} · η̈^Θ_β ∈ H¹(Π^tp_{Ÿ_β}, (Δ_Θ)_β)` of Proposition 1.3 for `X_β`."

This file states it (for `α = β`, mod `n`) as the named debt **`EtThThm16`** about MR14's
étale theta class `thetaClassTemp η hC1 n ∈ H¹(Π^tp_Ÿ, μ_n)` (`ThetaTemperedClass.lean`), in the
class-level form `ThetaAutLift` of PR #40 (`Env/Genuine.lean`), and proves:

* **`tempThetaAutLift_of_etThThm16`**: `EtThThm16` together with `TempSlim Π^tp_Y` implies the
  existing MR15 debt `TempThetaAutLift` (the lifting of automorphisms of `Π^tp_X` to the model
  environment `thetaEnv` of the theta class, [EtTh] Cor. 2.18(iv)). It is
  `autLiftsToEnv_of_thetaAutLift` applied to this class; it does not remove `TempThetaAutLift`,
  but reduces it to `EtThThm16` plus `TempSlim Π^tp_Y`. `EtThThm16` is an adapted **(verify)**
  form of Thm. 1.6, not the published statement itself (see below).
* **`tempThetaAutLift_of_etThThm16_of_tempSlimPiX`**: the same with `TempSlim Π^tp_Y` replaced by
  the published `TempSlimPiX` ([SemiAnbd] Ex. 3.10), via `tempSlim_piY_of_tempSlimPiX`
  (`Π^tp_Y` is open in `Π^tp_X`). (Until P-PiYFIOpen this reduction used the unpublished
  finite-index form `FISlim`, which needed the possibly false `PiYFIOpen`; both are deleted.)

## What the debt asserts beyond Thm. 1.6 (i), (iii)

`EtThThm16` is [EtTh] Thm. 1.6 (i)–(iii) in encoded form. Besides (i) and (iii) it also asserts
two things:

* **`Π^tp_Y` is preserved.** This goes beyond the statement of 1.6(i), which is only about
  `Π^tp_Ÿ`. It comes from the proof of 1.6 or from [EtTh] Cor. 2.18(i).
* **`u` is compatible with the cyclotomic character.** This comes from 1.6(ii) /
  [AbsAnab] Lemma 1.3.8.

## How `ThetaAutLift` encodes Thm. 1.6, and the deviations (verify)

`ThetaAutLift … (repCocycle x)` asks: for every automorphism `α` of the topological group `Π^tp_X`
there are automorphisms `σ` of `G_k` and `u` of `μ_n` compatible with `α` and with the Galois
action, such that `α` preserves `Π^tp_Y` and `Π^tp_Ÿ` (Thm. 1.6(i); `Π^tp_Y` by the same
argument), the Kummer cocycles are mapped to Kummer cocycles, and the class `x` pulled back along
`(α, u)` is `x · κ · δ⁻¹` with `κ` a Kummer cocycle of `G_k` and `δ` the restriction of a cocycle
`δ_Y` on `Π^tp_Y` whose `Π^tp_X`-conjugates differ from it by Kummer cocycles and coboundaries
(`ShiftConj`). Compared with Thm. 1.6 this is **weaker** in three places, so it is implied by
Thm. 1.6 if the encoding is right. (Here `K̈ = K(q^{1/2}) = K`, because `s² = q` in MR14, so the
constants of Thm. 1.6 are `O^×_{K̈} = O^×` and the weakening to `K^×` is as stated.)

* the constants are all Kummer cocycles of `G_k` (`K^×`), not only those of `O^×_K̈`
  (`K̈ = K` since `s² = q`);
* the `ℤ`-conjugate is encoded by the shift `δ_Y` (by [EtTh] Prop. 1.5(iii) conjugation by
  `a ∈ ℤ` changes `η̈^Θ` by `−2a·log(Ü) − (a²/2)·log(q_X)` up to `O^×`; `2·log(Ü) = log(U)` is a
  Kummer class on `Π^tp_Y`, and the `ℤ`-translates of `U` are `K^×`-multiples of `U`, which is
  `ShiftConj`);
* the automorphism `u` of the cyclotome is only asserted to exist (Thm. 1.6(ii) pins it down as
  the one induced on `Δ_Θ ⊗ ℤ/n ≅ μ_n`, [EtTh] Prop. 1.3); but see above: the debt does assert its
  compatibility with the cyclotomic character.

**(verify)** Points not checked in Lean and to be checked against the text:
* [EtTh] Thm. 1.6 is for `K` a **finite extension of `ℚ_p`**. MR14's setting (`k`, `O`) is more
  general. The debt is claimed only when `k` is such a field and `O` is its ring of integers. It is
  **possibly false** otherwise, and it is never instantiated here.
* The class must be **the** étale theta class: `η` must be the theta system of
  `exists_etaleThetaSystem` / `exists_thetaClassTemp`. For an arbitrary system `η` of level units
  the debt is expected **false**, and theorems conditional on it are then vacuous.
* `thetaClassTemp` is MR14's class with `μ_n`-coefficients on `Π^tp_Ÿ ⊆ Π^tp_X`, for `X` itself
  (type `(1, 1)`, no `l`), which is the setting of Thm. 1.6. Its identification with `η̈^Θ mod n`
  of [EtTh] Prop. 1.3 is MR14's (the Kummer classes of the level units are those of `Θ̈`,
  [EtTh] Prop. 1.4(iii)).
-/

open CategoryTheory AlgebraicGeometry Polynomial Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TateParameter WeierstrassCurve.Affine
open TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

universe u

namespace Iut.EtaleTheta.Env

section Thm16

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω} {ht : Transcendental k t}
  [IsGalois (K₀ k t) Ω] [CharZero k] [IsAlgClosed Ω]
  {LX : IntermediateField (K₀ k t) Ω} {hLX : IsOpen (LX.fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω))}
  {O : ValuationSubring k} {V : ValuationSubring Ω} {hV : V.comap (algebraMap k Ω) = O}
  {T : TemperedFundamentalGroups.TateObject.Data O (fieldData ht LX hLX).R}
  {L : ℕ → IntermediateField (K₀ k t) Ω}
  {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ω ≃ₐ[K₀ k t] Ω))}
  [hX : ∀ j, Fact (LX ≤ L j)]
  [het : ∀ j, Algebra.Etale (fieldData ht LX hLX).R (fieldData ht (L j) (hL j)).R]

local notation "DXg" => fieldData ht LX hLX
local notation "augg" => augT (fieldData ht LX hLX) O V hV
set_option quotPrecheck false in
local notation "PYg" => Iut.EtaleTheta.TateObject.piY
  (A := (fieldData ht LX hLX).A) T V hV

variable (η : ∀ j, units (fieldData ht (L j) (hL j))) (hC1 : LevelsDominated V hV T hL)
  (n : ℕ) [NeZero n]

/-- **Named debt (Phase I, plan §3.1 #14): [EtTh] Thm. 1.6(i), (iii) for the étale theta class
mod `n`** (with `α = β`), in the class-level form `ThetaAutLift`: every automorphism of the
topological group `Π^tp_X` preserves `Π^tp_Y`, `Π^tp_Ÿ` and the Kummer cocycles, and maps the
class `thetaClassTemp η hC1 n` to itself times a Kummer class of `G_k` and an admissible
`ℤ`-shift (see the module docstring for the encoding).

**Scope (verify).** It is claimed only for `k` a finite extension of `ℚ_p` with ring of integers
`O`, and for `η` the étale theta system of `exists_etaleThetaSystem`. For other `k` it is possibly
false. For an arbitrary system `η` it is expected false. -/
def EtThThm16 : Prop :=
  ThetaAutLift augg (psiMu n) (contCocycles (psiMu n)) (piYddotX_le_piY T hL)
    (repCocycle (thetaClassTemp η hC1 n))

variable {η hC1 n}

/-- **`EtThThm16` and `TempSlim Π^tp_Y` give `TempThetaAutLift`** for the theta class: every
automorphism of `Π^tp_X` lifts to the model environment `thetaEnv` of `thetaClassTemp η hC1 n`
([EtTh] Cor. 2.18(iv)). This is `autLiftsToEnv_of_thetaAutLift`. -/
theorem tempThetaAutLift_of_etThThm16 (hPY : Iut.EtaleTheta.TempSlim PYg)
    (h : EtThThm16 η hC1 n) : TempThetaAutLift T hL n (thetaClassTemp η hC1 n) :=
  autLiftsToEnv_of_thetaAutLift hPY
    (fun _ hκ => hκ.2.comp (continuous_augT DXg O V hV)) h

/-- `tempThetaAutLift_of_etThThm16` with `TempSlim Π^tp_Y` replaced by the published
`TempSlimPiX` ([SemiAnbd] Ex. 3.10), via `tempSlim_piY_of_tempSlimPiX`. `EtThThm16` is still
an undischarged (verify) debt. -/
theorem tempThetaAutLift_of_etThThm16_of_tempSlimPiX
    (hPX : Iut.EtaleTheta.TateObject.TempSlimPiX (R := (DXg).R) (A := (DXg).A) V hV)
    (h : EtThThm16 η hC1 n) : TempThetaAutLift T hL n (thetaClassTemp η hC1 n) :=
  tempThetaAutLift_of_etThThm16 (Iut.EtaleTheta.TateObject.tempSlim_piY_of_tempSlimPiX T V hV hPX) h

end Thm16

end Iut.EtaleTheta.Env
