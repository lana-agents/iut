/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.Genuine
import Iut.EtaleTheta.Env.ThetaSystem
import Iut.EtaleTheta.TempSlimPiX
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

The theta section of the environment is the class of an `l`-th root of the étale theta function,
`η̈^{Θ,l·ℤ×μ₂} ∈ H¹(Π^tp_Ÿ̲, l·Δ_Θ)`, reduced mod `N` ([EtTh], Cor. 2.18, preamble). It is the
Kummer class of `Θ̈^{1/l}` ([EtTh], Prop. 1.4(iii)), and its construction for the genuine `Π_v`
needs the comparison of `X̲_v` (in the coordinates of `Genuine.galoisData`) with the Tate curve
`E_{q_v} ∖ {O}` of MR14 (`ThetaTemperedClass.lean`, `Env/ThetaLTors.lean`, which construct the
class and its `l`-th root for the abstract Tate curve). That comparison is **WP-B0b** (see
`Plans/MR30Phase1.md`). Here the class is the **explicit argument** `x : H¹(Π^tp_Ÿ̲, μ_N)` of
`envDTemp`, `envD`; everything else is determined by `D`. The named debts `EtThCor218`,
`EtThCor219` below are stated for a class `x`; like `TempThetaAutLift` (PR #40) they are intended
(expected true) **only** for `x` the theta class mod `N`, and are expected false for a general `x`.

## Main definitions

* `augV`, `piYV`, `piYddV`, `isOpen_ker_actV`: the genuine theta setting on `Π_v`.
* `envDTemp hv N x`: the model environment `Π^tp_Y̲[μ_N]` in the Galois presentation `TempPiv D v`;
  it **is** `MonoTheta/Env.lean`'s `envD` at the genuine setting (`envDTemp_eq_envD`, `rfl`): the
  parameters `G`, `aug`, `ψ`, `Kum`, `PY`, `PYdd` of `envD` (and `T`, `Θ`, which only concern the
  Frobenius-like `envF`) are removed at the genuine instance.
* **`envD hv N x`**: the environment of `Π_v` itself (`envOf` along `pivEquivTemp`, i.e. along the
  canonical identification `Π_v ≅ TempPiv D v`, *not* along a chosen isomorphism),
  `envDIso : envD ≅ envDTemp`.
* **Named debts** (Phase I, plan §3.1 #13):
  - `EtThCor218i hv` ([EtTh] Cor. 2.18(i)): `Π^tp_Y̲` and `Π^tp_Ÿ̲` are preserved by every
    automorphism of the topological group `Π_v` (no class involved);
  - `EtThCor218 hv N x` ([EtTh] Cor. 2.18(iv), surjectivity): every automorphism of `Π_v` lifts to
    an automorphism of `envD hv N x` over it;
  - `EtThCor219 hv N x` ([EtTh] Cor. 2.19(i), (iii)): cyclotomic rigidity of `envD hv N x` with the
    intrinsic inputs `thetaLV`, `thetaKV`, and the rigidity of multiples by constants (class level:
    `ThetaAutLift`, automorphisms of `Π_v` map the class to itself up to a Kummer class and an
    admissible shift).
* Consequences: `exists_iso_envD` (functoriality of `envD` in automorphisms of `Π_v`, from
  `EtThCor218`; a restatement of the debt), `isCharacteristicT_piYV_of_etThCor218` (only the
  `Π_Y̲`-half of `EtThCor218i`), `etThCor218_of_etThCor219` (the class-level rigidity gives the
  lifting, under `TempSlim Π^tp_Y̲`), `cyclotomicRigidity_envD` (a restatement of the cyclotomic
  conjunct of the debt `EtThCor219`), and `etThCor219Cyc_of` (a *reduction*: `EtThCor219Cyc` follows
  from the hypotheses of MR15's `cyclotomicRigidity_env`, which are listed there and **not
  discharged here**; `hx13` is WP-B0b, MR14 Prop. 1.3).

Cor. 2.19(ii) (discrete rigidity of the projective system over `N`) needs the compatible system of
classes `(x_N)_N` of WP-B0b and is stated there.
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

/-! ### Named debts: [EtTh] Cor. 2.18, 2.19 for the genuine `Π_v` (Phase I, plan §3.1 #13) -/

section Debts

variable (hv : v ∈ D.VBad)

/-- **The input `Π|_{l·Δ_Θ}` of the cyclotomic rigidity algorithm** (Galois presentation):
`Π^tp_Ÿ̲ ∩ (preimage of Δ_Θ ⊆ Δ^Θ_{X̲_v})`, computed from `Π_v` (`thetaSubTemp` of the Galois data
of `X̲_v`). [EtTh] Cor. 2.18(i) calls it the preimage of `(l·Δ_Θ)`: for `X̲` the `Δ_Θ` of the
curve `X̲_v` itself is `l·Δ_Θ` of `X_v` **(verify)**; this is an open item of WP-B0b (plan §4),
since `EtThCor219` and `EtThCor219Cyc` are stated in terms of `thetaLV`. -/
abbrev thetaLV : Subgroup (TempPiv D v) :=
  piYddTemp hv ⊓ thetaSubTemp (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v)

/-- **The input `Ker(Π_Y̲ ↠ (Π_Y̲)^Θ)`** (Galois presentation): `Π^tp_Ÿ̲ ∩ Kθ`, `Kθ` the preimage
of the theta kernel of `Δ_{X̲_v}` (`thetaKernelTemp`). -/
abbrev thetaKV : Subgroup (TempPiv D v) :=
  piYddTemp hv ⊓
    thetaKernelTemp (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v)

lemma thetaKV_le_thetaLV : thetaKV hv ≤ thetaLV hv :=
  fun _ h => ⟨h.1, thetaKernelTemp_le_thetaSubTemp h.2⟩

/-- **Named debt (Phase I, plan §3.1 #13): [EtTh] Cor. 2.18(i) for the genuine `Π_v`**
(also [EtTh] Thm. 1.6(i), Prop. 1.8, 2.4): the subgroups `Π^tp_Y̲` and `Π^tp_Ÿ̲` of `Π_v` (the
kernels of the graph character `χ_v` and of `(χ_v, ε_v)`) are preserved by every automorphism of
the topological group `Π_v`, i.e. they are reconstructed from `Π_v` by a functorial group-theoretic
algorithm. The part `Π_v ↠ G_{K_v}` of Cor. 2.18(i) is the existing debt `DeltaCharacteristic`
([AbsAnab] Lemma 1.3.8) and is not repeated here. No class is involved. -/
def EtThCor218i : Prop :=
  IsCharacteristicT (piYV hv) ∧ IsCharacteristicT (piYddV hv)

variable (N : ℕ) [NeZero N]

/-- **Named debt (Phase I, plan §3.1 #13): [EtTh] Cor. 2.18(iv), surjectivity, for the genuine
`Π_v`**: every automorphism of the topological group `Π_v` (in its Galois presentation
`TempPiv D v`, i.e. along the canonical `pivEquivTemp`) lifts to an automorphism of the
environment `envDTemp hv N x` lying over it. By `autLiftsToEnv_iff_functorial` this is the
functoriality ([EtTh] Cor. 2.18(ii)) of `envD`, see `exists_iso_envD`.

**Scope.** A statement about a given class `x`, intended (expected true) only for `x` = the theta
class `η̈^{Θ,l·ℤ×μ₂}` mod `N` (to be constructed in WP-B0b); expected false for a general `x`. -/
def EtThCor218 (x : ContH1 (piYddTemp hv) (Mu N (OmV D v))) : Prop :=
  AutLiftsToEnv (augTemp D v) (psiMu N) (contCocycles (psiMu N)) (piYddTemp_le hv)
    (isOpen_ker_actTemp N) (isCocycle_of_mem_contCocycles _) (isCocycle_repV hv N x)

/-- The cyclotomic part of `EtThCor219` (a per-class statement; **scope:** intended, expected true,
only for `x` = the theta class mod `N` of WP-B0b, not for a general `x`: its only justification,
`etThCor219Cyc_of`, needs the vanishing `hx13` of the class on `thetaKV`, [EtTh] Prop. 1.3, which
holds only for the theta class): for every mono-theta environment `M` with an isomorphism
`f : M ≅ envD hv N x` and input subgroups of `M` corresponding to the intrinsic inputs `thetaLV`,
`thetaKV`, `Δ_Y̲` of `Π_v`, the algorithmic isomorphism of cyclotomes of `M`
(`MonoThetaEnv.IsCyc`, [EtTh] Cor. 2.19(i)) is carried to `s^alg(l) ↦ x(l)⁻¹`. -/
def EtThCor219Cyc (x : ContH1 (piYddTemp hv) (Mu N (OmV D v))) : Prop :=
  ∀ (M : MonoThetaEnv.{0}) (f : MonoThetaEnv.Iso M (envD hv N x)) (Lsub Ksub Dsub : Subgroup M.G),
    Lsub.map (f.trans (envDIso hv N x)).hom =
        rightSub (augTemp D v) (psiMu N) (piYTemp hv) (thetaLV hv) →
    Ksub.map (f.trans (envDIso hv N x)).hom =
        rightSub (augTemp D v) (psiMu N) (piYTemp hv) (thetaKV hv) →
    Dsub.map (f.trans (envDIso hv N x)).hom = geomSub (augTemp D v) (psiMu N) (piYTemp hv) →
    ∀ t m : M.G, M.IsCyc Lsub Ksub Dsub t m ↔ ∃ l : piYddTemp hv, (l : TempPiv D v) ∈ thetaLV hv ∧
      (f.trans (envDIso hv N x)).e t = algSection (augTemp D v) (psiMu N) (piYddTemp_le hv) l ∧
      (f.trans (envDIso hv N x)).e m = inlY (augTemp D v) (psiMu N) (piYTemp hv) (repCocycle x l)⁻¹

/-- **Named debt (Phase I, plan §3.1 #13): [EtTh] Cor. 2.19(i), (iii) for the genuine `Π_v`**:

* (i) cyclotomic rigidity of `envD hv N x` (`EtThCor219Cyc`);
* (iii) rigidity of multiples by constants, in the class-level form `ThetaAutLift` (PR #40): every
  automorphism of `Π_v`, with compatible automorphisms of `G_{K_v}` and `μ_N`, preserves
  `Π^tp_Y̲`, `Π^tp_Ÿ̲` and the Kummer cocycles, and maps the class `x` to `x` times a Kummer class
  and an admissible shift ([EtTh] Cor. 2.19(iii), resting on Thm. 1.6; the `μ_l`-indeterminacy
  of 2.19(iii) is absorbed by the Kummer classes of the constants).

Cor. 2.19(ii) (discrete rigidity) is about the projective system over `N` and needs the compatible
classes of WP-B0b. `ThetaAutLift` bundles Cor. 2.18(i) + `DeltaCharacteristic` + Cor. 2.19(iii)
(assumes the class is of standard type, Def. 1.9(ii), 2.7; for the theta class essentially
[EtTh] Thm. 1.6(iii), the planned debt #14 `EtThThm16`). **Scope** as for `EtThCor218`: intended
only for the theta class mod `N`. -/
def EtThCor219 (x : ContH1 (piYddTemp hv) (Mu N (OmV D v))) : Prop :=
  EtThCor219Cyc hv N x ∧
    ThetaAutLift (augTemp D v) (psiMu N) (contCocycles (psiMu N)) (piYddTemp_le hv) (repCocycle x)

/-! ### Consequences of the debts -/

variable {hv N}

/-- **`EtThCor218` contains the `Π^tp_Y̲`-part of `EtThCor218i`.** -/
theorem isCharacteristicT_piYV_of_etThCor218 {x : ContH1 (piYddTemp hv) (Mu N (OmV D v))}
    (h : EtThCor218 hv N x) : IsCharacteristicT (piYV hv) :=
  isCharacteristicT_transportSub (isCharacteristicT_of_autLiftsToEnv h) _

/-- **Functoriality of `envD`** ([EtTh] Cor. 2.18(ii), (iv)) under `EtThCor218`. Its content is
the debt `EtThCor218` transported along the canonical identification `pivEquivTemp`
(`exists_iso_envOf`); not an independent result. Every
automorphism `α` of the topological group `Π_v` lifts to an automorphism of `envD hv N x` lying
over `α` (on `Π_Y̲[μ_N] ↠ Π_Y̲ ⊆ Π_v`). -/
theorem exists_iso_envD {x : ContH1 (piYddTemp hv) (Mu N (OmV D v))} (h : EtThCor218 hv N x)
    (α : (Piv D v).carrier ≃ₜ* (Piv D v).carrier) :
    ∃ i : MonoThetaEnv.Iso (envD hv N x) (envD hv N x),
      ∀ z, (rightPY (pullAug (augTemp D v) (pivEquivTemp D v hv)) (psiMu N)
        (pullSub (pivEquivTemp D v hv) (piYTemp hv))
        (envOfE (augTemp D v) (psiMu N) (contCocycles (psiMu N)) (piYddTemp_le hv)
          (isOpen_ker_actTemp N) (isCocycle_of_mem_contCocycles _) (isCocycle_repV hv N x)
          (pivEquivTemp D v hv) i z) : (Piv D v).carrier) =
        α (rightPY (pullAug (augTemp D v) (pivEquivTemp D v hv)) (psiMu N)
          (pullSub (pivEquivTemp D v hv) (piYTemp hv)) z : (Piv D v).carrier) :=
  exists_iso_envOf h α _ _

/-- **Cyclotomic rigidity of `envD`** ([EtTh] Cor. 2.19(i)) under `EtThCor219`: a restatement of
the cyclotomic conjunct of the debt (`h.1`). -/
theorem cyclotomicRigidity_envD {x : ContH1 (piYddTemp hv) (Mu N (OmV D v))} (h : EtThCor219 hv N x)
    {M : MonoThetaEnv.{0}} (f : MonoThetaEnv.Iso M (envD hv N x)) {Lsub Ksub Dsub : Subgroup M.G}
    (hLs : Lsub.map (f.trans (envDIso hv N x)).hom =
      rightSub (augTemp D v) (psiMu N) (piYTemp hv) (thetaLV hv))
    (hKs : Ksub.map (f.trans (envDIso hv N x)).hom =
      rightSub (augTemp D v) (psiMu N) (piYTemp hv) (thetaKV hv))
    (hDs : Dsub.map (f.trans (envDIso hv N x)).hom = geomSub (augTemp D v) (psiMu N) (piYTemp hv))
    (t m : M.G) :
    M.IsCyc Lsub Ksub Dsub t m ↔ ∃ l : piYddTemp hv, (l : TempPiv D v) ∈ thetaLV hv ∧
      (f.trans (envDIso hv N x)).e t = algSection (augTemp D v) (psiMu N) (piYddTemp_le hv) l ∧
      (f.trans (envDIso hv N x)).e m =
        inlY (augTemp D v) (psiMu N) (piYTemp hv) (repCocycle x l)⁻¹ :=
  h.1 M f Lsub Ksub Dsub hLs hKs hDs t m

/-- **`TempSlim Π^tp_Y̲` for the genuine `Π_v`**, from `TempSlimPiX` at `X̲_v` ([SemiAnbd] Ex. 3.10,
published; debt `TempSlimPiX`, here instantiated at the Galois data `DGv D v` of `X̲_v`, a
hyperbolic curve over `K_v`, `[K_v : ℚ_p] < ∞`). `TempPiv D v` is by definition tfg's
`temperedPi1` of `DGv D v`, and `piYTemp hv` is by definition the kernel of the graph character of
`tateDataV hv`, i.e. `piY (tateDataV hv)`. The proof is `tempSlim_piY_of_tempSlimPiX`
(`Π^tp_Y̲` is open, temp-slimness passes to open subgroups); no other input. -/
theorem tempSlim_piYTemp (hv : v ∈ D.VBad)
    (h : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v)) :
    Iut.EtaleTheta.TempSlim (piYTemp hv) :=
  TateObject.tempSlim_piY_of_tempSlimPiX (tateDataV hv) (Vv D v) (Vv_comap D v) h

/-- **`EtThCor219Cyc` reduces to the (undischarged) hypotheses of `cyclotomicRigidity_env`** (MR15)
for the genuine setting: `TempSlim Π^tp_Y̲` (follows from the published `TempSlimPiX` at `X̲_v` by
`tempSlim_piYTemp`), `G_{K_v}` center-free,
`Π^tp_Y̲ ↠ G_{K_v}`, the generation `hLgen` of `thetaLV` ([EtTh] Prop. 2.12(i)-type) and the
vanishing `hx13` of the class on `thetaKV` ([EtTh] Prop. 1.3; true only for the theta class,
WP-B0b via MR14 Prop. 1.3). None of these is discharged here; this does not show the debt is
satisfiable. -/
theorem etThCor219Cyc_of {x : ContH1 (piYddTemp hv) (Mu N (OmV D v))}
    (hPY : Iut.EtaleTheta.TempSlim (piYTemp hv))
    (hG : ∀ τ : GKV D v, (∀ σ, τ * σ = σ * τ) → τ = 1)
    (hsurj : ∀ σ : GKV D v, ∃ h ∈ piYTemp hv, (augTemp D v) h = σ)
    (hLgen : Subgroup.closure {c | c ∈ thetaLV hv ∧ ∃ a b, augTemp D v a = 1 ∧
      b ∈ piYTemp hv ∧ augTemp D v b = 1 ∧ c = ⁅a, b⁆} ⊔ thetaKV hv = thetaLV hv)
    (hx13 : ∀ k (hk : k ∈ piYddTemp hv), k ∈ thetaKV hv → repCocycle x ⟨k, hk⟩ = 1) :
    EtThCor219Cyc hv N x := fun _ f _ _ _ hLs hKs hDs t m =>
  cyclotomicRigidity_env (augTemp D v) (psiMu N) (contCocycles (psiMu N)) (piYddTemp_le hv)
    (isOpen_ker_actTemp N) (isCocycle_of_mem_contCocycles _) (isCocycle_repV hv N x) hPY hG hsurj
    (thetaLV hv) (thetaKV hv) (thetaKV_le_thetaLV hv) inf_le_left
    (fun _ hl => augT_eq_one_of_mem_thetaSubTemp hl.2) hx13 hLgen (f.trans (envDIso hv N x))
    hLs hKs hDs t m

/-- `etThCor219Cyc_of` with `TempSlim Π^tp_Y̲` replaced by the published `TempSlimPiX` at `X̲_v`
([SemiAnbd] Ex. 3.10), via `tempSlim_piYTemp`. The other hypotheses are not discharged. -/
theorem etThCor219Cyc_of_tempSlimPiX {x : ContH1 (piYddTemp hv) (Mu N (OmV D v))}
    (hPX : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v))
    (hG : ∀ τ : GKV D v, (∀ σ, τ * σ = σ * τ) → τ = 1)
    (hsurj : ∀ σ : GKV D v, ∃ h ∈ piYTemp hv, (augTemp D v) h = σ)
    (hLgen : Subgroup.closure {c | c ∈ thetaLV hv ∧ ∃ a b, augTemp D v a = 1 ∧
      b ∈ piYTemp hv ∧ augTemp D v b = 1 ∧ c = ⁅a, b⁆} ⊔ thetaKV hv = thetaLV hv)
    (hx13 : ∀ k (hk : k ∈ piYddTemp hv), k ∈ thetaKV hv → repCocycle x ⟨k, hk⟩ = 1) :
    EtThCor219Cyc hv N x :=
  etThCor219Cyc_of (tempSlim_piYTemp hv hPX) hG hsurj hLgen hx13

/-- **Constant multiple rigidity gives the lifting**: `EtThCor219` implies `EtThCor218` under
`TempSlim Π^tp_Y̲` (via `autLiftsToEnv_of_thetaAutLift`, MR15's `exists_aut_autPY_eq`). -/
theorem etThCor218_of_etThCor219 {x : ContH1 (piYddTemp hv) (Mu N (OmV D v))}
    (hPY : Iut.EtaleTheta.TempSlim (piYTemp hv)) (h : EtThCor219 hv N x) : EtThCor218 hv N x :=
  autLiftsToEnv_of_thetaAutLift hPY
    (fun _ hκ => hκ.2.comp (continuous_augT (DGv D v) (canonicalValuationSubring (Kv D v))
      (Vv D v) (Vv_comap D v))) h.2

/-- `etThCor218_of_etThCor219` with `TempSlim Π^tp_Y̲` replaced by the published `TempSlimPiX` at
`X̲_v` ([SemiAnbd] Ex. 3.10), via `tempSlim_piYTemp`. `EtThCor219` itself is not discharged. -/
theorem etThCor218_of_etThCor219_of_tempSlimPiX {x : ContH1 (piYddTemp hv) (Mu N (OmV D v))}
    (hPX : TateObject.TempSlimPiX (R := (DGv D v).R) (A := (DGv D v).A) (Vv D v) (Vv_comap D v))
    (h : EtThCor219 hv N x) : EtThCor218 hv N x :=
  etThCor218_of_etThCor219 (tempSlim_piYTemp hv hPX) h

end Debts

end Iut.Multiradial.MonoTheta
