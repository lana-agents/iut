/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Theater.CuspSep
import Iut.Multiradial.Theater.LocalToGlobal
import Iut.Multiradial.Theater.PlusAut
import Iut.Multiradial.PrimeStrip.XvTorsion

/-!
# `±`-labels of the local cusps of `Π_v` and `Aut_+(D_v)` (MR30 Phase I, WP-H2e)

IUT I, Definition 6.1 (iii) (`references/iut1.txt` l.9534–9590), at the genuine `Π_v` of initial
Θ-data `D`, `v ∈ V^non`: the instance of the generic construction of `Theater/PlusAut.lean`.

## The data

For a model orbicurve `X = (E, ℓ, M, false)` over a field of characteristic `0`
(`Anabelian/Model.lean`), in the Galois model `π₁(X) = Aut(Ω / F_X) ⧸ ⟨⟨inertia⟩⟩`
(`Genuine.pi1Of`):

* the **cuspidal places** are `CuspPlace X` (places `W` of `Ω` over the cusp of a torsion point `T`,
  `Theater/CuspPlaces.lean`); the **label** of `c` is the class `cuspQ c ∈ Q = E(k)[ℓ]/M` of `T`
  (the cusps of `X`, since `X.pm = false`, `cuspOf_injective`);
* the **decomposition groups** are `cuspDecomp X c ⊆ π₁(X)` (images of the decomposition groups of
  the places).

At `Π_v` (`PrimeStrip/Local.lean`) with `X = X̲_v`, the decomposition groups are the preimages under
`piToXvEt D v : Π_v → π₁(X̲_v)` of the decomposition groups `decEt` of `π₁(X̲_v) = pi1C`
(transported from `pi1Of` along `pi1EquivC`): at `v ∈ V^good` this is the identity; at
`v ∈ V^bad` it is the tempered-to-étale comparison `Π_v = Π^tp(X̲_v) → π₁(X̲_v)`
(`Orbicurve.tempToEtale`).

## What is proved

For `X` as above with `ℓ` an odd prime and `|E(k)[ℓ]| = ℓ²` (`hcard`):

* `decConj_cuspDecomp`: conjugates of cuspidal decomposition groups are cuspidal decomposition
  groups over the same label (`galDecomp_smul`, `CuspPlace.cusp_eq_of_smul`);
* `sep_cuspDecomp`: **[AbsTopI] Lemma 4.5 (v)** for `X` (conjugate decomposition groups lie over
  the same label; from `CuspPlace.cusp_eq_of_cuspDecomp_le`, `Theater/CuspSep.lean`);
* `cuspQ_surjective`: every label is the label of a place (`exists_isCuspPlace`).

At `Π_v`, for `v ∈ V^non` (`hcard` for `X̲_v` is `card_torsion_Xv`, `PrimeStrip/XvTorsion.lean`):

* **`autPlusV D v`** `= Aut_+(Π_v)`: the automorphisms of `Π_v` acting on the labels by
  translations (`PlusAut.autPlus`; a subgroup, no hypothesis needed). **`conj_mem_autPlusV`**:
  inner automorphisms are positive (`DecConj` pulled back along `piToXvEt`, valid at all `v`).
* `sepV_of_good`: `Sep` at `v ∈ V^good` (pull-back along a surjection), hence **`signV`**:
  `Aut_±(Π_v) →* {±1}` with kernel `Aut_+(Π_v)` (`ker_signV`); the input `∃ z ∈ Q, 2 z ≠ 0` of
  `PlusAut.sign` is proved (`exists_two_smul_ne_zero_Xv`: `|Q| = ℓ` is odd).
* `sepV_of_dense`: `Sep` at `v ∈ V^bad` **under the hypothesis** that every cuspidal decomposition
  group of `π₁(X̲_v)` is the closure of its intersection with the image of the tempered group. This
  hypothesis is **not proved** (it is a statement about tempered fundamental groups; in the
  literature it follows from the comparison of tempered and profinite cuspidal decomposition
  groups, e.g. [SemiAnbd] §6 — not checked, not recorded as a debt since nothing consumes it).

## Deviations from IUT I (what this is *not*)

* IUT I defines `LabCusp^±(†D_v)` for an *abstract* `D`-prime-strip, group-theoretically from
  `π₁(†D_v)`, and asserts that *every* automorphism of `†D_v` acts on it through `±1`. Here the
  labels are defined for the *model* `Π_v` from its construction as a Galois group (places of `Ω`),
  not group-theoretically; that every automorphism of `Π_v` lies in `Aut_±(Π_v)` is **not** proved
  (see the module docstring of `Theater/PlusAut.lean`).
* At `V^bad`, IUT's `Π_v` is the tempered fundamental group of the cover `X̲̲_v` of `X̲_v` and the
  labels live in `|F_ℓ|` (IUT I, Example 4.4 (i)); here `Π_v` is the tempered group of `X̲_v`
  itself (as everywhere in the repository, `PrimeStrip/Local.lean`) and the decomposition groups
  are preimages of the profinite ones, not the tempered decomposition groups.
* The model `X̲_v` has automorphisms translating the cusps, so `Aut_+` here is the group of
  automorphisms acting by translations, not by the identity (see `Theater/PlusAut.lean`).
* This also concerns `V^good`: there IUT's `Π_v` is `π₁(X→_v)` of the cover `X→_v` of `X̲_v`,
  whereas the repository's `Π_v` is `π₁(X̲_v)` (`PrimeStrip/Local.lean`; debt H7 of `MR22-plan.md`,
  as in `Theater/LocalToGlobal.lean`). The translations of the labels come from this deviation.
-/

noncomputable section

namespace Iut.Multiradial.Theater

open WeierstrassCurve Iut.Anabelian Iut.Anabelian.Genuine Iut.HodgeTheater PrimeStrip
  NumberField

attribute [local instance low] Classical.propDecidable

/-! ### Labels and decomposition groups of the model orbicurves -/

section Orbicurve

variable {k : Type} [Field k] [CharZero k] {X : Orbicurve k}

/-- **The `±`-label of a cuspidal place**: the class of its torsion point in `Q = E(k)[ℓ]/M`. -/
def cuspQ (c : CuspPlace X) : X.Q := X.toQ c.T

omit [CharZero k] in
/-- Without the `±`-flag, the cusps of `X` are the elements of `Q`. -/
lemma cuspOf_injective (hpm : X.pm = false) : Function.Injective X.cuspOf := by
  intro a b h
  have h' := Quot.eqvGen_exact h
  clear h
  induction h' with
  | rel x y hxy =>
    rcases hxy with e | ⟨e, -⟩
    · exact e
    · simp [hpm] at e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

omit [CharZero k] in
lemma cuspQ_eq_iff (hpm : X.pm = false) {c c' : CuspPlace X} :
    cuspQ c = cuspQ c' ↔ c.cusp = c'.cusp :=
  ⟨congrArg X.cuspOf, fun h => cuspOf_injective hpm h⟩

/-- **Every label is the label of a cuspidal place.** -/
theorem cuspQ_surjective (hℓ : X.level ≠ 0) : Function.Surjective (cuspQ (X := X)) := by
  intro q
  obtain ⟨T, rfl⟩ := QuotientAddGroup.mk_surjective q
  have hT : X.level • (T : X.E.toAffine.Point) = 0 :=
    (AddSubgroup.torsionBy.nsmul_iff (A := X.E.toAffine.Point)).1 T.2
  obtain ⟨W, hW⟩ := exists_isCuspPlace hℓ hT
  exact ⟨⟨(W, T), hW⟩, rfl⟩

omit [CharZero k] in
open scoped Classical in
/-- **`Q` has an element `z` with `2 z ≠ 0`**: `|Q| = ℓ` (`LabCuspModel.card_Q_eq`) is odd and
`> 1`. -/
theorem exists_two_smul_ne_zero (hM : X.M ≤ X.torsion) (hMc : Nat.card X.M = X.level)
    (hcard : Nat.card X.torsion = X.level ^ 2) (hodd : Odd X.level) (h1 : 1 < X.level) :
    ∃ z : X.Q, (2 : ℤ) • z ≠ 0 := by
  have hc := LabCuspModel.card_Q_eq X hM hMc hcard (by omega)
  haveI : Finite X.Q := Nat.finite_of_card_ne_zero (by omega)
  haveI : Nontrivial X.Q := by rw [← Finite.one_lt_card_iff_nontrivial]; omega
  obtain ⟨z, hz⟩ := exists_ne (0 : X.Q)
  refine ⟨z, fun h => hz ?_⟩
  have h2 : addOrderOf z ∣ 2 :=
    addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; rwa [two_zsmul] at h)
  have hl : addOrderOf z ∣ X.level := hc ▸ addOrderOf_dvd_natCard z
  have hg := Nat.dvd_gcd h2 hl
  rw [Nat.coprime_two_left.2 hodd] at hg
  exact AddMonoid.addOrderOf_eq_one_iff.1 (Nat.dvd_one.1 hg)

variable [OddPrime X.level]

open CurvesJacobian.Cusp Iut.Reconstruction.HemiCusp in
/-- **Conjugates of cuspidal decomposition groups are cuspidal decomposition groups over the same
label** (in `π₁(X)`; the place `ρ(W)` lies over the same cusp as `W`, `CuspPlace.cusp_eq_of_smul`,
and its decomposition group is the conjugate, `galDecomp_smul`). -/
theorem decConj_cuspDecomp (hpm : X.pm = false) (hcard : Nat.card X.torsion = X.level ^ 2) :
    PlusAut.DecConj cuspQ (cuspDecomp X) := by
  intro c γ
  have hℓ : X.level ≠ 0 := ell_ne_zero
  obtain ⟨ρ, rfl⟩ := galProj_surjective _ _ (isClosed_Hgp X.E X.level X.M X.pm) γ
  have hT : X.level • (c.T : X.E.toAffine.Point) = 0 :=
    (AddSubgroup.torsionBy.nsmul_iff (A := X.E.toAffine.Point)).1 c.T.2
  obtain ⟨ε, hε, S, hS, hρQ⟩ := act_Qpt_eq X.E hℓ hcard (ρ : Gal X.E)
  have hcus := isCuspPlace_smul hε hρQ c.isCusp
  have hmem : ε • ((c.T : X.E.toAffine.Point) - S) ∈ X.torsion :=
    (AddSubgroup.torsionBy.nsmul_iff (A := X.E.toAffine.Point)).2 (by
      rw [smul_comm, nsmul_sub, hT, hS, sub_zero, zsmul_zero])
  let c'' : CuspPlace X := ⟨(placeSmul X.E ρ c.W, ⟨_, hmem⟩), hcus⟩
  have hc'' : c''.cusp = c.cusp := CuspPlace.cusp_eq_of_smul hℓ ρ.2 rfl
  have hD : cuspDecomp X c'' = (cuspDecomp X c).map
      (MulAut.conj (galProj _ _ (isClosed_Hgp X.E X.level X.M X.pm) ρ)).toMonoidHom :=
    galDecomp_smul ρ c.W
  exact ⟨c'', (cuspQ_eq_iff hpm).2 hc'', hD.symm⟩

/-- **[AbsTopI] Lemma 4.5 (v) for `X`**: conjugate cuspidal decomposition groups lie over the same
label (`CuspPlace.cusp_eq_of_cuspDecomp_le`). -/
theorem sep_cuspDecomp (hpm : X.pm = false) (hcard : Nat.card X.torsion = X.level ^ 2) :
    PlusAut.Sep cuspQ (cuspDecomp X) := by
  rintro c c' ⟨γ, e⟩
  exact (cuspQ_eq_iff hpm).2 (CuspPlace.cusp_eq_of_cuspDecomp_le hcard γ e.le)

/-- **The cuspidal decomposition groups in `X.genuinePi1`** (`= pi1C`, identified with the Galois
model `pi1Of` by `pi1EquivC` in characteristic `0`). -/
def decEt (c : CuspPlace X) : Subgroup X.genuinePi1 :=
  (cuspDecomp X c).comap (pi1EquivC X.E X.level X.M X.pm).symm.toMulEquiv.toMonoidHom

theorem decConj_decEt (hpm : X.pm = false) (hcard : Nat.card X.torsion = X.level ^ 2) :
    PlusAut.DecConj cuspQ (decEt (X := X)) :=
  (decConj_cuspDecomp hpm hcard).comap _

theorem sep_decEt (hpm : X.pm = false) (hcard : Nat.card X.torsion = X.level ^ 2) :
    PlusAut.Sep cuspQ (decEt (X := X)) :=
  (sep_cuspDecomp hpm hcard).comap_of_surjective _
    (pi1EquivC X.E X.level X.M X.pm).symm.surjective

end Orbicurve

/-! ### The instance at `Π_v` -/

section Theta

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

/-- `Π_v → π₁(X̲_v)` together with its continuity: the tempered-to-étale comparison at `V^bad`,
the identity at `V^good`. -/
def piToXvEtData : {f : (Piv D v).carrier →* (Xv D v).genuinePi1 // Continuous f} :=
  if hv : v ∈ D.VBad then
    (piv_of_bad D v hv).symm ▸ ⟨(Xv D v).tempToEtale, (Xv D v).continuous_tempToEtale⟩
  else (piv_of_good D v hv).symm ▸ ⟨MonoidHom.id _, continuous_id⟩

/-- **`Π_v → π₁(X̲_v)`** (tempered-to-étale at `V^bad`, the identity at `V^good`). -/
def piToXvEt : (Piv D v).carrier →* (Xv D v).genuinePi1 := (piToXvEtData D v).1

lemma continuous_piToXvEt : Continuous (piToXvEt D v) := (piToXvEtData D v).2

lemma surjective_cast_id {X : Orbicurve (Kv D v)} :
    ∀ (G : TopGrp) (h : (⟨X.genuinePi1⟩ : TopGrp) = G),
      Function.Surjective (h ▸ (⟨MonoidHom.id _, continuous_id⟩ :
        {f : (⟨X.genuinePi1⟩ : TopGrp).carrier →* X.genuinePi1 // Continuous f}) :
          {f : G.carrier →* X.genuinePi1 // Continuous f}).1 := by
  rintro G rfl
  exact Function.surjective_id

/-- At `v ∈ V^good`, `Π_v → π₁(X̲_v)` is surjective (it is the identity). -/
theorem piToXvEt_surjective_of_good (hv : v ∉ D.VBad) : Function.Surjective (piToXvEt D v) := by
  unfold piToXvEt piToXvEtData
  rw [dif_neg hv]
  exact surjective_cast_id D v _ _

/-- **The cuspidal decomposition groups of `Π_v`**: preimages of those of `π₁(X̲_v)`. -/
def decV (c : CuspPlace (Xv D v)) : Subgroup (Piv D v).carrier :=
  (decEt c).comap (piToXvEt D v)

/-- **`Aut_+(Π_v)`** (IUT I, Definition 6.1 (iii), in the form of `Theater/PlusAut.lean`): the
automorphisms of `Π_v` acting on the `±`-labels of the cusps of `X̲_v` by translations. -/
def autPlusV : Subgroup (MulAut (Piv D v).carrier) := PlusAut.autPlus cuspQ (decV D v)

/-- **`Aut_±(Π_v)`**: the automorphisms acting on the labels by `z ↦ ±z + b`. -/
def autPmV : Subgroup (MulAut (Piv D v).carrier) := PlusAut.autPm cuspQ (decV D v)

lemma autPlusV_le_autPmV : autPlusV D v ≤ autPmV D v := PlusAut.autPlus_le_autPm _ _

/-- `X̲_v` has no `±`-flag (as `PrimeStrip.Xv_pm`). -/
lemma Xv_pm' : (Xv D v).pm = false := D.orb.XKu_type.2.2.1

/-- The level of `X̲_v` is the odd prime `ℓ` of `D`. -/
instance oddPrime_Xv_level : OddPrime (Xv D v).level := by
  rw [Xv_level]
  exact ⟨D.prime.ℓ_prime, by have := D.prime.five_le; change 2 < D.prime.ℓ; omega⟩

/-- Conjugates of the decomposition groups of `Π_v` are decomposition groups over the same label
(all `v ∈ V^non`). -/
theorem decConj_decV : PlusAut.DecConj cuspQ (decV D v) :=
  (decConj_decEt (Xv_pm' D v) (card_torsion_Xv D v)).comap (piToXvEt D v)

/-- **Inner automorphisms of `Π_v` are positive** (all `v ∈ V^non`). -/
theorem conj_mem_autPlusV (g : (Piv D v).carrier) : MulAut.conj g ∈ autPlusV D v :=
  PlusAut.conj_mem_autPlus (decConj_decV D v) g

/-- **[AbsTopI] Lemma 4.5 (v) at `Π_v`, `v ∈ V^good`.** -/
theorem sepV_of_good (hv : v ∉ D.VBad) : PlusAut.Sep cuspQ (decV D v) :=
  (sep_decEt (Xv_pm' D v) (card_torsion_Xv D v)).comap_of_surjective _
    (piToXvEt_surjective_of_good D v hv)

/-- **Separation at `Π_v`, `v ∈ V^bad`, under the density hypothesis `hdense`** (not proved; see
the module docstring). -/
theorem sepV_of_dense (hdense : ∀ c, closure
      (((decEt c).comap (piToXvEt D v)).map (piToXvEt D v) : Set (Xv D v).genuinePi1) =
        decEt c) :
    PlusAut.Sep cuspQ (decV D v) :=
  (sep_decEt (Xv_pm' D v) (card_torsion_Xv D v)).comap_of_dense _ hdense

/-- **`Q_v` has an element `z` with `2 z ≠ 0`** (`|Q_v| = ℓ` is odd). -/
theorem exists_two_smul_ne_zero_Xv : ∃ z : (Xv D v).Q, (2 : ℤ) • z ≠ 0 :=
  exists_two_smul_ne_zero (M_le_torsion_Xv D v) (card_M_Xv D v) (card_torsion_Xv D v)
    (by
      rw [Xv_level]
      exact D.prime.ℓ_prime.odd_of_ne_two (by have := D.prime.five_le; change D.prime.ℓ ≠ 2; omega))
    (by rw [Xv_level]; have := D.prime.five_le; change 1 < D.prime.ℓ; omega)

/-- **The sign `Aut_±(Π_v) →* {±1}`** (IUT I, Definition 6.1 (iii)), at every `v` where `Sep`
holds (proved at `V^good`, `sepV_of_good`). -/
def signV (hs : PlusAut.Sep cuspQ (decV D v)) : autPmV D v →* ℤˣ :=
  PlusAut.sign hs (cuspQ_surjective ell_ne_zero) (exists_two_smul_ne_zero_Xv D v)

/-- **`Aut_+(Π_v)` is the kernel of the sign** (IUT I, Definition 6.1 (iii)). -/
theorem ker_signV (hs : PlusAut.Sep cuspQ (decV D v)) :
    (signV D v hs).ker = (autPlusV D v).subgroupOf (autPmV D v) :=
  PlusAut.ker_sign hs _ _

end Theta

end Iut.Multiradial.Theater
