/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.Genuine
import Iut.EtaleTheta.Env.ThetaSystem
import Iut.Multiradial.MonoTheta.Env
import Iut.Multiradial.PrimeStrip.PivTate

/-!
# The genuine theta setting of `Π_v` at `v ∈ V^bad` and `envD D v` (MR30 Phase I, WP-B0a)

IUT II, Prop. 1.1 attaches to `v ∈ V^bad` the étale-like mono-theta environment `M^Θ_N(Π_v)` of
the tempered fundamental group `Π_v = Π^tp_{X̲_v}` ([EtTh], Def. 2.13(ii), Cor. 2.18(ii)). In
`MonoTheta/Env.lean` the environment `envD G aug ψ Kum … η` takes the whole theta setting as
parameters, and PR #40 (`EtaleTheta/Env/Genuine.lean`, `monoThetaEnvTemp`) transports the model of
the abstract Tate curve along a *chosen* isomorphism. This file builds the theta setting **from the
genuine `Π_v` of the initial Θ-data `D`** (`PrimeStrip.Piv D v`), with no parameter except the
level `N` and the theta class (see "What is still an input" below):

* `Π^tp_X̲ ↠ G_K`: `augV hv : Π_v →* G_{K_v}`, from `PrimeStrip.pivEquivTemp` (the canonical
  identification of `Π_v` with its Galois presentation `TempPiv D v`) and tfg's
  `Π^tp → Π → G_k` (`augT`);
* `μ_N` with its `G_K`-action: `Mu N Ω`, `psiMu N` (the roots of unity of `Ω ⊇ K_v`, the
  cyclotomic character);
* the Kummer cocycles of `K^×`: `contCocycles (psiMu N)`, all continuous cocycles (these are the
  Kummer cocycles, `Env/ThetaSystem.lean`);
* `Π^tp_Y̲ ⊆ Π^tp_X̲`: `piYV hv = Ker χ_v`, `χ_v` the graph character of the Tate model of `X̲_v`
  (`PrimeStrip.chiTemp`);
* `Π^tp_Ÿ̲ ⊆ Π^tp_Y̲`: `piYddV hv = Ker (χ_v, ε_v)`, `ε_v` the character of the double cover
  `√(x − e)` (`PrimeStrip.epsTemp`).

All of these are computed from `D` and `v` alone (through `D.localData.tateX v hv` and the choices
made once and for all in `PrimeStrip/PivTate.lean`). The side conditions of the model environment
(open kernel of the action, the cocycle conditions) are proved here, without hypotheses.

## What is still an input: the theta class

The theta section of the environment is the class of the étale theta function mod `N`
([EtTh] Prop. 1.3, 1.4(iii); see the model caveat below). Its construction for the genuine `Π_v`
needs the comparison of `X_v`, `X̲_v` (in the coordinates of `Genuine.galoisData`) with the Tate
curve `E_{q_v} ∖ {O}` of MR14 (`ThetaTemperedClass.lean`). That comparison is **WP-B0b** (see
`Plans/MR30Phase1.md`). Here the class is the **explicit argument** `x : H¹(Π^tp_Ÿ̲, μ_N)` of
`envDTemp`, `envD`; everything else is determined by `D`. The rigidity properties of the
environment ([EtTh] Cor. 2.18, 2.19) and the named debt `EtThCor219Cyc` (Cor. 2.19(i)) are in
`MonoTheta/GenuineRigidity.lean`; like `TempThetaAutLift` (PR #40) the debt is stated for a class
`x` and intended (expected true) **only** for `x` the theta class mod `N`. The class-level form of
Cor. 2.19(iii) is derived at the theta class from `EtThThm16` ([EtTh] Thm. 1.6) and [EtTh]
Prop. 2.4 in `MonoTheta/ThetaClassVAutLift.lean` (WP-B0d).

**Model caveat (WP-B0b).** `Π_v` is the tempered group of the record model `X̲_v` of type
`(1, ℤ/ℓℤ)` (`IsThetaRootModel`, a weakened definition, debts.txt), not of the curve `X̿_v` of
type `(1, (ℤ/ℓℤ)^Θ)` of IUT I, Def. 3.1(e). The `ℤ`-covering `Y → X_v` of the once-punctured
curve factors through `X̲_v`, so `Π^tp_Y̲ = Ker χ_v` and `Π^tp_Ÿ̲ = Ker (χ_v, ε_v)` below are
[EtTh]'s `Π^tp_Y`, `Π^tp_Ÿ` of `X_v` (the names `Y̲`, `Ÿ̲` follow the plan), and the class to be
inserted is the theta class `η̈^Θ` mod `N` itself, not its `ℓ`-th root. The ambient group is
still `Π^tp_X̲`, so the cyclotome seen by the cyclotomic rigidity algorithm is `l·Δ_Θ` ([EtTh]
Prop. 2.12(i) for `X̿ ⊆ X̲` and Rem. 2.12.1: `Ker(Δ^Θ ↠ Δ^ell) = Δ_Θ` on `X̲` by cusp inertia),
not `Δ_Θ` (the case `l = 1` holds only on `Π_X`), and `η̈^Θ` itself gives a
pairing `l·Δ_Θ ⊗ ℤ/N → μ_N` that is `l` times an isomorphism (degenerate for `ℓ ∣ N`); IUT I
inserts the `ℓ`-th root instead (`MonoTheta/GenuineRigidity.lean`).

## Main definitions

* `augV`, `piYV`, `piYddV`, `isOpen_ker_actV`: the genuine theta setting on `Π_v`.
* `envDTemp hv N x`: the model environment `Π^tp_Y̲[μ_N]` in the Galois presentation `TempPiv D v`;
  it **is** `MonoTheta/Env.lean`'s `envD` at the genuine setting (`envDTemp_eq_envD`, `rfl`): the
  parameters `G`, `aug`, `ψ`, `Kum`, `PY`, `PYdd` of `envD` (and `T`, `Θ`, which only concern the
  Frobenius-like `envF`) are removed at the genuine instance.
* **`envD hv N x`**: the environment of `Π_v` itself (`envOf` along `pivEquivTemp`, i.e. along the
  canonical identification `Π_v ≅ TempPiv D v`, *not* along a chosen isomorphism),
  `envDIso : envD ≅ envDTemp`.
* `isCharacteristicT_transportSub`: characteristic subgroups along an isomorphism.

The named debt `EtThCor219Cyc` ([EtTh] Cor. 2.19(i)), the consequences of the class-level
`ThetaAutLift` (Cor. 2.18(i), (iv), functoriality of `envD`) and the inputs `thetaLV`, `thetaKV`
of the cyclotomic rigidity algorithm are in `MonoTheta/GenuineRigidity.lean` (WP-B0b, WP-B0d).
-/

open scoped commutatorElement

open CategoryTheory TemperedFundamentalGroups Pi1.Orbifold KummerTheory KummerTheory.Curve

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

variable (D v) in
/-- The algebraically closed field `Ω` of the Galois presentation of `Π_v`. -/
abbrev OmV : Type := Iut.Anabelian.Genuine.Ω (Xv D v).E

variable (D v) in
/-- `G_{K_v}` in the Galois presentation of `Π_v` (`Gal(k̄/K_v)`, `k̄ ⊆ Ω`). -/
abbrev GKV : Type := Gk (Kv D v) (OmV D v)

variable (D v) in
/-- **The augmentation `Π_v → G_{K_v}`** (Galois presentation, tfg's `Π^tp → Π → G_k`). -/
abbrev augTemp : TempPiv D v →* GKV D v :=
  augT (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v)

/-! ### The genuine theta setting -/

section Setting

variable (hv : v ∈ D.VBad)

/-- **`Π^tp_Y̲ ⊆ Π_v`** (Galois presentation): the kernel of the graph character `χ_v` of the Tate
model of `X̲_v` (the `ℤ`-covering `Y̲ → X̲` given by the dual graph of the special fibre). -/
abbrev piYTemp : Subgroup (TempPiv D v) := (chiTemp hv).ker

/-- **`Π^tp_Ÿ̲ ⊆ Π^tp_Y̲`** (Galois presentation): the kernel of `(χ_v, ε_v)`, `ε_v` the character
of the double cover `√(x − e)` (`Ÿ̲ → Y̲`). -/
abbrev piYddTemp : Subgroup (TempPiv D v) := ((chiTemp hv).prod (epsTemp hv)).ker

lemma piYddTemp_le : piYddTemp hv ≤ piYTemp hv := fun g hg => by
  have h : ((chiTemp hv).prod (epsTemp hv)) g = 1 := hg
  rw [MonoidHom.prod_apply, Prod.mk_eq_one] at h
  exact h.1

/-- **The augmentation `Π_v → G_{K_v}`** on the genuine `Π_v`. -/
def augV : (Piv D v).carrier →* GKV D v :=
  (augTemp D v).comp (pivEquivTemp D v hv).toMulEquiv.toMonoidHom

/-- **`Π^tp_Y̲ ⊆ Π_v`** on the genuine `Π_v`. -/
abbrev piYV : Subgroup (Piv D v).carrier := pullSub (pivEquivTemp D v hv) (piYTemp hv)

/-- **`Π^tp_Ÿ̲ ⊆ Π_v`** on the genuine `Π_v`: the kernel of `ψ_v = (χ_v, ε_v)`
(`PrimeStrip.psiV`). -/
abbrev piYddV : Subgroup (Piv D v).carrier := pullSub (pivEquivTemp D v hv) (piYddTemp hv)

lemma piYddV_eq_ker_psiV : piYddV hv = (psiV hv).ker := rfl

variable (N : ℕ) [NeZero N]

lemma isOpen_ker_actTemp :
    IsOpen ((act (augTemp D v) (psiMu (k := Kv D v) (Ω := (OmV D v)) N)).ker :
      Set (TempPiv D v)) :=
  isOpen_ker_act_augT (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v) N

/-- The action of `Π_v` on `μ_N` through `augV` has open kernel. -/
lemma isOpen_ker_actV :
    IsOpen ((act (augV hv) (psiMu (k := Kv D v) (Ω := (OmV D v)) N)).ker : Set (Piv D v).carrier) :=
  isOpen_ker_pull (augTemp D v) (psiMu N) (isOpen_ker_actTemp N) (pivEquivTemp D v hv)

/-- A representative cocycle of a class on `Π^tp_Ÿ̲` is a cocycle for the action through the
augmentation. -/
lemma isCocycle_repV (x : ContH1 (piYddTemp hv) (Mu N (OmV D v))) :
    IsCocycle (actDD (augTemp D v) (psiMu N) (piYddTemp hv)) (repCocycle x) :=
  isCocycle_repCocycle (actDD (augTemp D v) (psiMu N) (piYddTemp hv))
    (fun g m => act_augT_psiMu (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v)
      (Vv_comap D v) N (g : TempPiv D v) m) x

end Setting

/-! ### The étale-like mono-theta environment of `Π_v` -/

section Env

variable (hv : v ∈ D.VBad) (N : ℕ) [NeZero N]

/-- **The model mono-theta environment of `Π_v` in its Galois presentation** ([EtTh],
Def. 2.13(ii); IUT II, Prop. 1.1): `Π^tp_Y̲[μ_N]`, the subgroup `D_Y̲` generated by
`Π_v`-conjugation and the Kummer twists of all continuous cocycles of `G_{K_v}`, and the
`μ_N`-conjugacy class of the theta section `s^alg − x`, for the genuine theta setting of `Π_v`.
The class `x ∈ H¹(Π^tp_Ÿ̲, μ_N)` is the only input (intended: the theta class mod `N`; WP-B0b). -/
def envDTemp (x : ContH1 (piYddTemp hv) (Mu N (OmV D v))) : MonoThetaEnv.{0} :=
  modelEnv (augTemp D v) (psiMu N) (contCocycles (psiMu N)) (piYddTemp_le hv) (isOpen_ker_actTemp N)
    (isCocycle_of_mem_contCocycles _) (isCocycle_repV hv N x)

/-- **`envDTemp` is `MonoTheta/Env.lean`'s `envD` at the genuine setting**: the parameters `G`,
`aug`, `ψ`, `Kum`, `PY`, `PYdd` of `envD` are determined by `D` and `v`. Holds by definition
(`rfl`): `envDTemp` is defined as this instance. -/
theorem envDTemp_eq_envD (x : ContH1 (piYddTemp hv) (Mu N (OmV D v))) :
    envDTemp hv N x = Frobenioid.TemperedFrobenioidData.envD (TempPiv D v) (augTemp D v) (psiMu N)
      (contCocycles (psiMu N)) (isOpen_ker_actTemp N) (isCocycle_of_mem_contCocycles _)
      (piYddTemp_le hv) (isCocycle_repV hv N x) :=
  rfl

/-- **The étale-like mono-theta environment `M^Θ_N(Π_v)` of the genuine `Π_v`** at `v ∈ V^bad`
(IUT II, Prop. 1.1; [EtTh], Cor. 2.18(ii)): the model environment of the genuine theta setting,
transported to `Π_v = PrimeStrip.Piv D v` along the canonical identification
`pivEquivTemp : Π_v ≃ₜ* TempPiv D v` (`Orbicurve.temperedPi1EquivGalois`). Unlike
`monoThetaEnvTemp` (PR #40), no isomorphism is *chosen*: the augmentation, `Π^tp_Y̲`, `Π^tp_Ÿ̲`, the
cyclotome and the Kummer cocycles are those of `Π_v` (`augV`, `piYV`, `piYddV`).

**Still an input:** the class `x` (intended: the theta class mod `N`, constructed in WP-B0b). -/
def envD (x : ContH1 (piYddTemp hv) (Mu N (OmV D v))) : MonoThetaEnv.{0} :=
  envOf (augTemp D v) (psiMu N) (contCocycles (psiMu N)) (piYddTemp_le hv) (isOpen_ker_actTemp N)
    (isCocycle_of_mem_contCocycles _) (isCocycle_repV hv N x) (pivEquivTemp D v hv)

/-- `envD ≅ envDTemp`, along `pivEquivTemp`: an isomorphism by construction (`envOfIso`, since
`envD` is defined as the transport of `envDTemp`). -/
def envDIso (x : ContH1 (piYddTemp hv) (Mu N (OmV D v))) :
    MonoThetaEnv.Iso (envD hv N x) (envDTemp hv N x) :=
  envOfIso (augTemp D v) (psiMu N) (contCocycles (psiMu N)) (piYddTemp_le hv) (isOpen_ker_actTemp N)
    (isCocycle_of_mem_contCocycles _) (isCocycle_repV hv N x) (pivEquivTemp D v hv)

/-- The augmentation of `envD` is `augV`. -/
lemma pullAug_eq_augV : pullAug (augTemp D v) (pivEquivTemp D v hv) = augV hv := rfl

end Env

/-! ### Characteristic subgroups along an isomorphism -/

section Transport

variable {P P₀ : Type*} [Group P] [Group P₀] [TopologicalSpace P] [TopologicalSpace P₀]
  [IsTopologicalGroup P] [IsTopologicalGroup P₀]

omit [IsTopologicalGroup P] [IsTopologicalGroup P₀] in
/-- A characteristic subgroup stays characteristic when transported along an isomorphism. -/
theorem isCharacteristicT_transportSub {S₀ : Subgroup P₀} (hS : IsCharacteristicT S₀)
    (e : P ≃ₜ* P₀) : IsCharacteristicT (transportSub S₀ e) := fun α =>
  transportSub_map_of_char hS α e e

end Transport

end Iut.Multiradial.MonoTheta
