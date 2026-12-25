/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.ThetaCover
import Iut.EtaleTheta.TempSlimPiX
import Iut.Multiradial.MonoTheta.Genuine

/-!
# [EtTh] Cor. 2.18, 2.19 for the genuine `Π_v`: the inputs `Π|_{(l·Δ_Θ)}`, `Kθ`, named debts
(MR30 Phase I, WP-B0a/WP-B0b)

`MonoTheta/Genuine.lean` builds the étale-like mono-theta environment `envD hv N x` of the
genuine `Π_v` (`v ∈ V^bad`) up to the theta class `x`. This file states the rigidity properties
of [EtTh] Cor. 2.18, 2.19 for it as named Phase I debts (plan §3.1 #13), with the **intrinsic
inputs of the cyclotomic rigidity algorithm computed as in [EtTh]**.

## The inputs of the cyclotomic rigidity algorithm (the "(verify)" of WP-B0a, settled)

[EtTh] Cor. 2.18(i), 2.19(i) use the subgroups `Π|_{(l·Δ_Θ)}` and `Ker(Π_Y̲ ↠ (Π_Y̲)^Θ)`. In
[EtTh] the superscript `Θ` is the quotient by `Ker(Δ_X ↠ Δ_X^Θ)` for the **once-punctured curve
`X = X_v = E_v ∖ {O}`** (l.2318–2335), and `l·Δ_Θ ⊆ Δ_Θ ⊆ Δ_X^Θ` is the commutator subgroup of the
image of the fundamental group of the cover (Prop. 2.12(i) for `X̿ ⊆ X̲` gives `l·Δ_Θ ⊆` the
commutator subgroup; the reverse inclusion is the theta-group / Weil pairing structure; see below).
WP-B0a used the theta quotient of
`Δ_X̲` itself instead. That is a different object (`X̲_v` has `ℓ` cusps, so
`[Δ_X̲, Δ_X̲]/[Δ_X̲, [Δ_X̲, Δ_X̲]] ≅ ∧² Ẑ^{ℓ+1}` is not a cyclotome;
`EtaleTheta/Env/ThetaCover.lean`).

**Model caveat.** `Π_v` is the tempered group of the record model `X̲_v` of type `(1, ℤ/ℓℤ)` (the
theta-root-model condition of the Θ-data is a weakened definition, debts.txt), not of the curve
`X̿_v` of type `(1, (ℤ/ℓℤ)^Θ)` of IUT I, Def. 3.1(e). Since the quotient defining `X̲_v → X_v`
factors through the graph character ([EtTh] Def. 2.5(i)), the `ℤ`-covering `Y → X_v` factors through
`X̲_v`, so `Π^tp_Y̲ = Ker χ_v` and `Π^tp_Ÿ̲ = Ker (χ_v, ε_v)` of `MonoTheta/Genuine.lean` are
[EtTh]'s `Π^tp_Y`, `Π^tp_Ÿ` of `X_v`. The class to be inserted is then the theta class `η̈^Θ` mod
`N` itself (not its `ℓ`-th root). Its cyclotome is **not** `Δ_Θ`, however: the ambient group is
`Π_v = Π^tp_X̲`, not `Π_X`, and the cyclotome visible to the algorithm (the commutators
`[a, β]`, `a ∈ Δ_X̲`, `β ∈ Δ_Y`, of MR15's `taut`, `Env/CycRigidity.lean`) is
`[Δ_X̲^Θ, Δ_X̲^Θ] = l·Δ_Θ`: [EtTh] Prop. 2.12(i) (stated for `X̿`) gives `l·Δ_Θ ⊆ [Δ, Δ]` for
`X̿ ⊆ X̲`, the reverse inclusion comes from the theta-group / Weil pairing structure, and
[EtTh] Rem. 2.12.1 says the inclusion of Prop. 2.12(i) fails for `X̲` itself: there
`Ker(Δ^Θ ↠ Δ^ell) = Δ_Θ` because of cusp inertia, which is why `thetaLV` must use `l·Δ_Θ`.
The case `l = 1` of [EtTh] §2 (cyclotome
`Δ_Θ`, MR15's `Env/ThetaSystem.lean`) holds only for the ambient group `Π_X`. So the input is
`Π|_{(l·Δ_Θ)}` as in [EtTh], and the isomorphism of cyclotomes obtained from `η̈^Θ` itself is
`η̈^Θ|_{l·Δ_Θ}`, i.e. `l` times an isomorphism `l·Δ_Θ ⊗ ℤ/N ≅ μ_N` (degenerate for `ℓ ∣ N`).
**Deviation from IUT I Def. 3.1(e)**: there `Π_v = Π^tp_{X̿_v}` and the inserted class is the
`ℓ`-th root of `η̈^Θ` (`Env/ThetaLTors.lean`), whose restriction to `l·Δ_Θ` is an isomorphism;
inserting `η̈^Θ` itself, as here, gives a pairing that is `l` times an isomorphism.

The inputs are therefore:

* `DGXv D v`: the Galois data of `X_v = E_v ∖ {O}` (`Orbicurve.oncePunctured`), in the same `Ω`
  and over the same `x`-line as `X̲_v`; `DGv_H_le`, `DGv_HL_le`: the cover `X̲_v → X_v`;
* **`thetaLV hv`** `= Π^tp_Ÿ̲ ∩ (preimage of l·Δ_Θ ⊆ Δ_X^Θ)` (`Π|_{(l·Δ_Θ)}`) and **`thetaKV hv`**
  `= Π^tp_Ÿ̲ ∩ (preimage of Ker(Δ_X ↠ Δ_X^Θ))` (`coverThetaSubTemp`, `coverThetaKernelTemp`);
* `intrinsicThetaLV_le_thetaLV`, `intrinsicThetaKV_le_thetaKV`: the subgroups of WP-B0a are
  contained in these.

## Named debts (Phase I, plan §3.1 #13), consolidated

* **`EtThCor219 hv N x`** ([EtTh] Cor. 2.19(i), (iii)): `EtThCor219Cyc hv N x` (cyclotomic
  rigidity of `envD hv N x` with the inputs `thetaLV`, `thetaKV`) and the class-level
  rigidity of multiples by constants `ThetaAutLift` (PR #40). **The only debt of this file**, with
  the helper `EtThCor219Cyc` (its first conjunct). Per class: intended (expected true) only for the
  theta class `η̈^Θ` mod `N` (see the model caveat), which is still an input.

The other statements of WP-B0a are **no longer debts**; they are conclusions:

* `EtThCor218i hv` ([EtTh] Cor. 2.18(i), `Π_Y̲`, `Π_Ÿ̲` characteristic in `Π_v`) follows from
  the class-level conjunct of `EtThCor219` (`etThCor218i_of_etThCor219`, true by construction: a
  projection of the `ThetaAutLift` conjunct, which includes the preservation of `Π_Y̲`, `Π_Ÿ̲`);
* `EtThCor218 hv N x` ([EtTh] Cor. 2.18(iv)) follows from `EtThCor219` and `TempSlim Π^tp_Y̲`
  (`etThCor218_of_etThCor219`, MR15's `autLiftsToEnv_of_thetaAutLift`; `TempSlim Π^tp_Y̲` follows
  from the published `TempSlimPiX` at `X̲_v`, `tempSlim_piYTemp`,
  `etThCor218_of_etThCor219_of_tempSlimPiX`); its consumer `exists_iso_envD` takes these.

Overlap with the planned debt #14 `EtThThm16` (WP-B1): [EtTh] Thm. 1.6(iii) is the rigidity of
the theta class of the curve `X_v` of type `(1, 1)`; the class-level conjunct of `EtThCor219`
is its form for the cover `X̲_v` and the class mod `N` ([EtTh] Cor. 2.19(iii), via Prop. 2.4,
2.6). WP-B1 must derive this conjunct from `EtThThm16` (and [EtTh] Prop. 2.6) rather
than add a parallel debt. Cor. 2.19(ii) (discrete rigidity) is about the system of classes over
`N` and is not stated here (the classes are not constructed yet).

## Consequences

`exists_iso_envD` (functoriality of `envD`; its content is `EtThCor218`, transported along the
canonical `pivEquivTemp`) and `etThCor219Cyc_of` (a *reduction*: `EtThCor219Cyc` follows from the
hypotheses of MR15's `cyclotomicRigidity_env`, which are listed there and **not discharged here**;
among them `hx13`, the vanishing of the class on `thetaKV`, [EtTh] Prop. 1.3, which holds only for
the theta class). Cyclotomic rigidity of `envD` itself is the first conjunct `h.1` of the debt
(WP-B0a's restatement `cyclotomicRigidity_envD` was dropped: building its statement into an
`.olean` took about 20 minutes).
-/

open scoped commutatorElement

open CategoryTheory TemperedFundamentalGroups Pi1.Orbifold KummerTheory KummerTheory.Curve

noncomputable section

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.Multiradial.PrimeStrip NumberField

attribute [local instance low] Classical.propDecidable

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-! ### The once-punctured curve `X_v` under `X̲_v` -/

section Cover

variable (D v) in
/-- **The Galois data of `X_v = E_v ∖ {O}`** (`Orbicurve.oncePunctured (Xv D v).E`, the curve of
type `(1, 1)` under `X̲_v`), in the same `Ω` and over the same `x`-line as the Galois data `DGv`
of `X̲_v`. -/
noncomputable abbrev DGXv : GaloisData (Kv D v) (Anabelian.Genuine.xG (Xv D v).E) :=
  Anabelian.Genuine.galoisData (Xv D v).E 1 ⊥ false

/-- `0 < ℓ` for the level of `X̲_v`. -/
lemma level_pos_Xv : 0 < (Xv D v).level := by
  obtain ⟨hℓ, hlev, -⟩ := D.orb.XKu_type
  change 0 < D.orb.XKu.level
  rw [hlev]
  exact hℓ.pos

/-- `[ℓ] M = 0` for the subgroup `M ⊆ E_v[ℓ]` of `X̲_v`. -/
lemma nsmul_M_Xv :
    ∀ P ∈ (Xv D v).M, (Xv D v).level • P ∈ (⊥ : AddSubgroup (Xv D v).E.toAffine.Point) := by
  obtain ⟨-, -, -, hM, -⟩ := D.orb.XKu_type
  rintro _ ⟨P, hP, rfl⟩
  exact (AddSubgroup.mem_bot).2 (AddSubgroup.torsionBy.nsmul_iff.1
    (Anabelian.Orbicurve.pointMap_mem_torsion _ D.orb.XKu (hM hP)))

/-- **The cover `X̲_v → X_v`** (induced by `[ℓ]`): `Aut(Ω / L_X̲) ⊆ Aut(Ω / L_X)`. -/
lemma hgp_Xv_le : Anabelian.Genuine.Hgp (Xv D v).E (Xv D v).level (Xv D v).M false ≤
    Anabelian.Genuine.Hgp (Xv D v).E 1 ⊥ false :=
  Anabelian.Genuine.Hgp_le (Xv D v).E (Anabelian.Genuine.compatible_divSys_of_charZero _)
    level_pos_Xv (mul_one _) nsmul_M_Xv id

lemma DGv_H_le : (DGv D v).H ≤ (DGXv D v).H := Subgroup.comap_mono hgp_Xv_le

lemma DGv_HL_le : (DGv D v).HL ≤ (DGXv D v).HL := Subgroup.comap_mono hgp_Xv_le

end Cover

/-! ### The inputs `Π|_{(l·Δ_Θ)}` and `Ker(Π_Y̲ ↠ (Π_Y̲)^Θ)` -/

section Inputs

variable (hv : v ∈ D.VBad)

/-- **The input `Π|_{(l·Δ_Θ)}` of the cyclotomic rigidity algorithm** ([EtTh] Cor. 2.18(i),
2.19(i); Galois presentation): `Π^tp_Ÿ̲ ∩ (preimage of l·Δ_Θ)`, `l·Δ_Θ = [Δ_X̲^Θ, Δ_X̲^Θ] ⊆ Δ_Θ ⊆
Δ_X^Θ` ([EtTh] Prop. 2.12(i) for `X̿ ⊆ X̲`, Rem. 2.12.1), `X = X_v` the once-punctured curve
under `X̲_v`
(`coverThetaSubTemp`). Not the preimage of `Δ_Θ`: with the ambient group `Π_v = Π^tp_X̲`, the
algorithm only sees commutators of `Δ_X̲`, which map into `l·Δ_Θ`, while the cusp-inertia
generator lies in the preimage of `Δ_Θ` and maps to a generator of `Δ_Θ` (module doc, model
caveat). -/
noncomputable abbrev thetaLV : Subgroup (TempPiv D v) :=
  piYddTemp hv ⊓ coverThetaSubTemp (DGv_H_le (D := D) (v := v)) DGv_HL_le
    (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v)

/-- **The input `Ker(Π_Y̲ ↠ (Π_Y̲)^Θ)`** ([EtTh] Cor. 2.19(i); Galois presentation):
`Π^tp_Ÿ̲ ∩ (preimage of Ker(Δ_X ↠ Δ_X^Θ))`, the kernel taken in `Δ_X` of the once-punctured curve
`X = X_v` ([EtTh] l.2318–2335; `coverThetaKernelTemp`). -/
noncomputable abbrev thetaKV : Subgroup (TempPiv D v) :=
  piYddTemp hv ⊓ coverThetaKernelTemp (DGv_H_le (D := D) (v := v)) DGv_HL_le
    (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v)

lemma thetaKV_le_thetaLV : thetaKV hv ≤ thetaLV hv :=
  fun _ h => ⟨h.1, coverThetaKernelTemp_le_coverThetaSubTemp h.2⟩

/-- The subgroup used in WP-B0a (`Π^tp_Ÿ̲` ∩ the preimage of the commutator subgroup of `Δ_X̲`
itself) is contained in `thetaLV`. -/
lemma intrinsicThetaLV_le_thetaLV :
    piYddTemp hv ⊓ thetaSubTemp (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v)
      (Vv_comap D v) ≤ thetaLV hv :=
  inf_le_inf_left _ thetaSubTemp_le_coverThetaSubTemp

/-- The subgroup used in WP-B0a (`Π^tp_Ÿ̲` ∩ the preimage of `[Δ_X̲, [Δ_X̲, Δ_X̲]]`) is contained
in `thetaKV`. -/
lemma intrinsicThetaKV_le_thetaKV :
    piYddTemp hv ⊓ thetaKernelTemp (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v)
      (Vv_comap D v) ≤ thetaKV hv :=
  inf_le_inf_left _ thetaKernelTemp_le_coverThetaKernelTemp

lemma augTemp_eq_one_of_mem_thetaLV {l : TempPiv D v} (hl : l ∈ thetaLV hv) :
    augTemp D v l = 1 :=
  augT_eq_one_of_mem_coverThetaSubTemp hl.2

end Inputs

/-! ### Named debts: [EtTh] Cor. 2.19 for the genuine `Π_v` (Phase I, plan §3.1 #13) -/

section Debts

variable (hv : v ∈ D.VBad) (N : ℕ) [NeZero N]

/-- The cyclotomic part of `EtThCor219` (a per-class statement; **scope:** intended, expected true,
only for `x` = the theta class mod `N`, not for a general `x`: its only justification,
`etThCor219Cyc_of`, needs the vanishing `hx13` of the class on `thetaKV`, [EtTh] Prop. 1.3, which
holds only for the theta class): for every mono-theta environment `M` with an isomorphism
`f : M ≅ envD hv N x` and input subgroups of `M` corresponding to the intrinsic inputs `thetaLV`
(`Π|_{(l·Δ_Θ)}`), `thetaKV`, `Δ_Y̲` of `Π_v`, the algorithmic isomorphism of cyclotomes of `M`
(`MonoThetaEnv.IsCyc`, [EtTh] Cor. 2.19(i)) is carried to `s^alg(l) ↦ x(l)⁻¹`.

**Why it is expected true for the theta class** (an argument, not a proof). By functoriality
(`MonoThetaEnv.Iso.isCyc_iff`) it suffices to take `M = envD hv N x`, `f = refl`; then it is the
conclusion of `etThCor219Cyc_of`, whose hypotheses are: `TempSlim Π^tp_Y̲` (from the published
`TempSlimPiX` at `X̲_v`, `tempSlim_piYTemp`);
`G_{K_v}` center-free and `Π^tp_Y̲ ↠ G_{K_v}` (standard for a `p`-adic field and a geometrically
connected `Y̲`); `hx13` (the theta class vanishes on `thetaKV`, [EtTh] Prop. 1.3); and `hLgen`:
`thetaLV` is generated by `thetaKV` and the commutators `[a, b]` (`a ∈ Δ_X̲`, `b ∈ Δ_Y̲`) lying in
`thetaLV`. For `hLgen`: `Δ_X^Θ` is a central extension of `Δ_E^{ab}` by `Δ_Θ` whose commutator
pairing is the (perfect) Weil pairing; the images of `Δ_X̲`, `Δ_Y̲` in `Δ_E^{ab}` are the
index-`ℓ` lattice `Ẑ(1) ⊕ ℓ·ℤ` (tempered) and its `Ẑ(1)` part, so the commutators `[a, b]` map
onto `ℓ·Δ_Θ` ([EtTh] Prop. 2.12(i) for `X̿ ⊆ X̲`, Weil pairing; Rem. 2.12.1); they lie in `Π^tp_Ÿ̲`
since `Π_v / Π^tp_Ÿ̲` is abelian; and
an element of `thetaLV` is such a commutator times an element of `thetaKV`. Its truth does
**not** depend on the choice between `l·Δ_Θ` and `η̈^Θ`'s `ℓ`-th root: the right-hand side is
explicit in `x`. For `x = η̈^Θ` it is `l` times an isomorphism `l·Δ_Θ ⊗ ℤ/N ≅ μ_N` (module doc,
model caveat). With the earlier input `Π^tp_Ÿ̲ ∩ (preimage of Δ_Θ)` the statement was false
(`M = envD`, `f = refl`, `t = s^alg(l)` with `l` a cusp-inertia generator: `t ∉ taut`), and
`hLgen` could not be satisfied. -/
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

* (i) cyclotomic rigidity of `envD hv N x` (`EtThCor219Cyc`, with the inputs `thetaLV`,
  `thetaKV` computed as in [EtTh], through the once-punctured curve `X_v`);
* (iii) rigidity of multiples by constants, in the class-level form `ThetaAutLift` (PR #40): every
  automorphism of `Π_v` (Galois presentation), with compatible automorphisms of `G_{K_v}` and
  `μ_N`, preserves `Π^tp_Y̲`, `Π^tp_Ÿ̲` and the Kummer cocycles, and maps the class `x` to `x` times
  a Kummer class and an admissible shift ([EtTh] Cor. 2.19(iii), resting on Thm. 1.6 and
  Prop. 2.4, 2.6; the `μ_l`-indeterminacy of 2.19(iii) is absorbed by the Kummer classes of the
  constants). `ThetaAutLift` thus bundles Cor. 2.18(i) (`etThCor218i_of_etThCor219`),
  `DeltaCharacteristic` and Cor. 2.19(iii).

Cor. 2.18(i), (iv) are consequences (`etThCor218i_of_etThCor219`, `etThCor218_of_etThCor219`),
not separate debts. Cor. 2.19(ii) (discrete rigidity) is about the system of classes over `N`
and is not included. **Scope:** a statement about a given class `x`, intended (expected true)
only for `x` = the theta class mod `N` (of standard type, [EtTh] Def. 1.9(ii), 2.7; for the model
`X̲_v` of `Π_v` this is `η̈^Θ` mod `N` itself, module doc), which is still an input of `envD`
(WP-B0b); expected false for a general `x`. For the theta
class, the second conjunct is to be derived from the planned debt #14 `EtThThm16` (WP-B1), not
counted twice. -/
def EtThCor219 (x : ContH1 (piYddTemp hv) (Mu N (OmV D v))) : Prop :=
  EtThCor219Cyc hv N x ∧
    ThetaAutLift (augTemp D v) (psiMu N) (contCocycles (psiMu N)) (piYddTemp_le hv) (repCocycle x)

end Debts

/-! ### Consequences: [EtTh] Cor. 2.18 -/

section Cor218

variable (hv : v ∈ D.VBad)

/-- **[EtTh] Cor. 2.18(i) for the genuine `Π_v`** (also Thm. 1.6(i), Prop. 1.8, 2.4): the
subgroups `Π^tp_Y̲` and `Π^tp_Ÿ̲` of `Π_v` are preserved by every automorphism of the topological
group `Π_v`. Not a debt: a conclusion of `EtThCor219` (`etThCor218i_of_etThCor219`). The part
`Π_v ↠ G_{K_v}` of Cor. 2.18(i) is `DeltaCharacteristic` and is not repeated. -/
def EtThCor218i : Prop :=
  IsCharacteristicT (piYV hv) ∧ IsCharacteristicT (piYddV hv)

variable (N : ℕ) [NeZero N]

/-- **[EtTh] Cor. 2.18(iv), surjectivity, for the genuine `Π_v`**: every automorphism of the
topological group `Π_v` (in its Galois presentation `TempPiv D v`) lifts to an automorphism of the
environment `envDTemp hv N x` lying over it. By `autLiftsToEnv_iff_functorial` this is the
functoriality ([EtTh] Cor. 2.18(ii)) of `envD`, see `exists_iso_envD`. Not a debt: a conclusion
of `EtThCor219` and temp-slimness of `Π^tp_Y̲` (`etThCor218_of_etThCor219`). Per class; intended
for the theta class mod `N`. -/
def EtThCor218 (x : ContH1 (piYddTemp hv) (Mu N (OmV D v))) : Prop :=
  AutLiftsToEnv (augTemp D v) (psiMu N) (contCocycles (psiMu N)) (piYddTemp_le hv)
    (isOpen_ker_actTemp N) (isCocycle_of_mem_contCocycles _) (isCocycle_repV hv N x)

variable {hv N}

/-- A subgroup with `α x ∈ S ↔ x ∈ S` for every automorphism `α` is characteristic. -/
lemma isCharacteristicT_of_forall_iff {P : Type*} [Group P] [TopologicalSpace P] {S : Subgroup P}
    (h : ∀ α : P ≃ₜ* P, ∀ y, α y ∈ S ↔ y ∈ S) : IsCharacteristicT S := fun α => by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (h α z).2 hz
  · intro hy
    refine ⟨α.symm y, (h α _).1 ?_, α.apply_symm_apply y⟩
    rwa [α.apply_symm_apply]

/-- **`EtThCor219` gives [EtTh] Cor. 2.18(i)**: the class-level conjunct includes the
preservation of `Π^tp_Y̲`, `Π^tp_Ÿ̲` by every automorphism of `TempPiv D v`; transport along the
canonical `pivEquivTemp`. **True by construction**: a projection of the `ThetaAutLift` conjunct of
`EtThCor219`, which contains this preservation as part of its statement; no mathematical
content is derived. -/
theorem etThCor218i_of_etThCor219 {x : ContH1 (piYddTemp hv) (Mu N (OmV D v))}
    (h : EtThCor219 hv N x) : EtThCor218i hv := by
  -- `Exists.elim` instead of `obtain`: destructuring the instantiated existential with `rcases`
  -- times out at this concrete instance.
  have h1 : IsCharacteristicT (piYTemp hv) := isCharacteristicT_of_forall_iff fun α y =>
    (h.2 α).elim fun _ h0 => h0.elim fun _ h0 => h0.elim fun _ h0 => h0.elim fun _ h0 =>
      h0.elim fun _ h0 => h0.1 y
  have h2 : IsCharacteristicT (piYddTemp hv) := isCharacteristicT_of_forall_iff fun α y =>
    (h.2 α).elim fun _ h0 => h0.elim fun _ h0 => h0.elim fun _ h0 => h0.elim fun _ h0 =>
      h0.elim fun hPYdd _ => hPYdd y
  exact ⟨isCharacteristicT_transportSub h1 (pivEquivTemp D v hv),
    isCharacteristicT_transportSub h2 (pivEquivTemp D v hv)⟩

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

/-- **Functoriality of `envD`** ([EtTh] Cor. 2.18(ii), (iv)) under `EtThCor219` and
`TempSlim Π^tp_Y̲`. Its content is `EtThCor218` (`etThCor218_of_etThCor219`) transported along the
canonical identification `pivEquivTemp` (`exists_iso_envOf`); not an independent result. Every
automorphism `α` of the topological group `Π_v` lifts to an automorphism of `envD hv N x` lying
over `α` (on `Π_Y̲[μ_N] ↠ Π_Y̲ ⊆ Π_v`). -/
theorem exists_iso_envD {x : ContH1 (piYddTemp hv) (Mu N (OmV D v))}
    (hPY : Iut.EtaleTheta.TempSlim (piYTemp hv)) (h : EtThCor219 hv N x)
    (α : (Piv D v).carrier ≃ₜ* (Piv D v).carrier) :
    ∃ i : MonoThetaEnv.Iso (envD hv N x) (envD hv N x),
      ∀ z, (rightPY (pullAug (augTemp D v) (pivEquivTemp D v hv)) (psiMu N)
        (pullSub (pivEquivTemp D v hv) (piYTemp hv))
        (envOfE (augTemp D v) (psiMu N) (contCocycles (psiMu N)) (piYddTemp_le hv)
          (isOpen_ker_actTemp N) (isCocycle_of_mem_contCocycles _) (isCocycle_repV hv N x)
          (pivEquivTemp D v hv) i z) : (Piv D v).carrier) =
        α (rightPY (pullAug (augTemp D v) (pivEquivTemp D v hv)) (psiMu N)
          (pullSub (pivEquivTemp D v hv) (piYTemp hv)) z : (Piv D v).carrier) :=
  exists_iso_envOf (etThCor218_of_etThCor219 hPY h) α _ _

end Cor218

/-! ### Consequences: [EtTh] Cor. 2.19(i) -/

section Cor219

variable {hv : v ∈ D.VBad} {N : ℕ} [NeZero N]

/-- **`EtThCor219Cyc` reduces to the (undischarged) hypotheses of `cyclotomicRigidity_env`** (MR15)
for the genuine setting: `TempSlim Π^tp_Y̲` (follows from the published `TempSlimPiX` at `X̲_v` by
`tempSlim_piYTemp`), `G_{K_v}` center-free,
`Π^tp_Y̲ ↠ G_{K_v}`, the generation `hLgen` of `thetaLV` by `thetaKV` and the commutators
`[a, b]`, `a ∈ Δ_X̲`, `b ∈ Δ_Y̲` (expected true, see `EtThCor219Cyc`: it uses that the image of
`Δ_X̲` in `Δ_X^Θ` has commutator subgroup `l·Δ_Θ`: [EtTh] Prop. 2.12(i) for `X̿ ⊆ X̲` gives `⊇`,
the Weil pairing `⊆`, Rem. 2.12.1 is why it is `l·Δ_Θ` and not `Δ_Θ`; already attained by
commutators with `Δ_Y̲`, and that `Π_v / Π^tp_Ÿ̲` is abelian) and the vanishing `hx13` of the class
on `thetaKV` ([EtTh] Prop. 1.3; true only for the theta class). None of these is discharged here;
this does not show the debt is satisfiable. -/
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
    (fun _ hl => augTemp_eq_one_of_mem_thetaLV hv hl) hx13 hLgen (f.trans (envDIso hv N x))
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

end Cor219

end Iut.Multiradial.MonoTheta
