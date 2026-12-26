/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.ArcVdash
import Iut.Multiradial.PrimeStrip.Full
import Iut.Multiradial.PrimeStrip.MonoAn

/-!
# The mono-analyticisation `†D ↦ †D^⊢` at `v ∈ V^arc`, at the level of objects (WP-H2c part 2)

IUT I, Definition 4.1 (iv) (`references/iut1.txt`): "to any D-prime-strip `†D`, one may associate,
in a natural way, a `D^⊢`-prime-strip `†D^⊢` […] by considering appropriate subcategories at the
nonarchimedean primes […], or by applying the construction of Example 3.4, (ii), at the
archimedean primes." Example 3.4 (ii): "`D^⊢_v` [is] the object of `TM^⊢` determined by
`A_{D_v}`", where `A_{D_v}` is the complex archimedean topological field (CAF) constructed from
the Aut-holomorphic space `D_v` ([AbsTopIII], Definition 4.1 (i)).

`PrimeStrip/MonoAn.lean` has the non-archimedean part (`DStripNon.toVdash`). This file adds the
archimedean part and the full operation on `D`-prime-strips.

## Contents

* **`TMVdash.ofEllSp S p`**: for an Aut-holomorphic space `S` isomorphic to a once-punctured
  complex torus (`EllSp`) and a point `p`, the object of `TM^⊢` determined by the CAF
  `A_{S,p} = Ell.EllField S.A p` (MR10, `AutHolomorphic/Elliptic/EllField.lean`): the topological
  monoid `O^▷(A_{S,p}) = {x ≠ 0, |x| ≤ 1}` with the ray `(0, 1]`. The absolute value and the ray are
  read through the chosen identification `A_{S,p} ≅ ℂ` (`Ell.chosenIso_spec`); they **do not depend
  on that choice** (`mem_cafOrhdSub_iff`, `mem_cafRaySub_iff`: any two identifications differ by the
  identity or complex conjugation, `Ell.ellEquiv_trans_eq`, which preserve `|·|` and `(0, 1]`).
* **`TMVdash.ofEllSpIso`**: it is isomorphic in `TM^⊢` to the model `(O^▷_ℂ, (0, 1])`.
* **`DArcComp.toVdash`**: `†D_v ↦ †D^⊢_v` at `v ∈ V^arc`; the point `p` is chosen
  (`DArcComp.pt`, the image of a point of the model). The sets `A_{S,p} ∪ {0}` for different `p`
  coincide inside `End_ℝ(Lie(OnePoint S))` (`Ell.fieldSet_eq`); an isomorphism in `TM^⊢` between
  the objects for two points is not constructed here.
* **`DStrip.toVdash D P h h3`**: the mono-analyticisation of a `D`-prime-strip (IUT I,
  Definition 4.1 (iv)): `DStripNon.toVdash` at `V^non` (inputs `VdashInputs`, `PiToGQuotient`,
  as there) and `DArcComp.toVdash` at `V^arc`.

## Not done

* The action on isomorphisms at `V^arc` (an isomorphism `†D_v ≅ ‡D_v` of Aut-holomorphic spaces
  induces `†D^⊢_v ≅ ‡D^⊢_v`): not constructed at object level here (for the model it is
  `FArcData.Iso.vdashTM`, `PrimeStrip/ArcVdash.lean`).
* `D_v` at `V^arc` is `E_Λ` up to isomorphism (`Λ = Λ_v = lamV D v` for the strips of the
  Θ-data, WP-ARC), not the orbispace of `E_v` (caveat H5 of `Plans/MR30Phase1.md` §2, partly
  lifted).
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open CategoryTheory Iut.Frobenioid Iut.AutHol Angular

variable {Λ : PeriodPair}

section OfEllSp

variable (S : EllSp) (p : S.X)

/-- **The identification `A_{S,p} ≅ ℂ`** through the chosen isomorphism `S ≅ E_Λ`
(`Ell.chosenIso_spec`); any other choice differs by the identity or complex conjugation. -/
def cafEquiv : Ell.EllField S.A p ≃+* ℂ := Ell.ellEquiv (Ell.chosenIso_spec (A := S.A)) p

lemma continuous_cafEquiv : Continuous (cafEquiv S p) :=
  Ell.continuous_ellEquiv _ p

lemma continuous_cafEquiv_symm : Continuous (cafEquiv S p).symm :=
  Ell.continuous_ellEquiv_symm _ p

/-- **`O^▷(A_{S,p})`**: the nonzero elements of absolute value `≤ 1`. -/
def cafOrhdSub : Submonoid (Ell.EllField S.A p) :=
  orhdC.comap (cafEquiv S p).toMonoidHom

/-- Membership in `O^▷(A_{S,p})` does not depend on the identification `A_{S,p} ≅ ℂ`. -/
theorem mem_cafOrhdSub_iff {L : PeriodPair} {ψ : S.X ≃ₜ Ell.punct L}
    (hψ : AutHol.IsIso S.A (Ell.ellStr L) ψ) (x : Ell.EllField S.A p) :
    x ∈ cafOrhdSub S p ↔ Ell.ellEquiv hψ p x ∈ orhdC := by
  have hc := Ell.ellEquiv_trans_eq (Ell.chosenIso_spec (A := S.A)) p hψ
  set c : ℂ →+* ℂ := (((Ell.ellEquiv (Ell.chosenIso_spec (A := S.A)) p).symm.trans
    (Ell.ellEquiv hψ p)) : ℂ →+* ℂ) with hcdef
  have hx : Ell.ellEquiv hψ p (x : Ell.EllField S.A p) = c (cafEquiv S p x) := by
    simp [hcdef, cafEquiv]
  change cafEquiv S p x ∈ orhdC ↔ _
  rw [hx, mem_orhdC, mem_orhdC, norm_id_or_conj hc]
  refine and_congr ⟨fun h h0 => h ?_, fun h h0 => h (by rw [h0, map_zero])⟩ Iff.rfl
  rw [← invol_id_or_conj hc (cafEquiv S p x), h0, map_zero]

lemma cafEquiv_symm_mem (z : orhdC) : (cafEquiv S p).symm (z : ℂ) ∈ cafOrhdSub S p := by
  change cafEquiv S p ((cafEquiv S p).symm (z : ℂ)) ∈ orhdC
  rw [RingEquiv.apply_symm_apply]
  exact z.2

/-- **`O^▷(A_{S,p}) ≅ O^▷_ℂ`** as topological monoids, through the chosen identification. -/
def cafOrhdEquiv : cafOrhdSub S p ≃ₜ* orhdC where
  toFun x := ⟨cafEquiv S p x, x.2⟩
  invFun z := ⟨(cafEquiv S p).symm z, cafEquiv_symm_mem S p z⟩
  left_inv x := Subtype.ext ((cafEquiv S p).symm_apply_apply (x : Ell.EllField S.A p))
  right_inv z := Subtype.ext ((cafEquiv S p).apply_symm_apply (z : ℂ))
  map_mul' x y := Subtype.ext (map_mul (cafEquiv S p) (x : Ell.EllField S.A p) y)
  continuous_toFun := by
    exact Continuous.subtype_mk ((continuous_cafEquiv S p).comp continuous_subtype_val)
      (fun x : cafOrhdSub S p => x.2)
  continuous_invFun := by
    exact Continuous.subtype_mk ((continuous_cafEquiv_symm S p).comp continuous_subtype_val)
      (cafEquiv_symm_mem S p)

@[simp] lemma cafOrhdEquiv_apply (x : cafOrhdSub S p) :
    ((cafOrhdEquiv S p x : orhdC) : ℂ) = cafEquiv S p x := rfl

/-- **The ray `(0, 1] ⊆ O^▷(A_{S,p})`**. -/
def cafRaySub : Submonoid (cafOrhdSub S p) :=
  rayC.comap (cafOrhdEquiv S p).toMulEquiv.toMonoidHom

/-- The ray does not depend on the identification `A_{S,p} ≅ ℂ`. -/
theorem mem_cafRaySub_iff {L : PeriodPair} {ψ : S.X ≃ₜ Ell.punct L}
    (hψ : AutHol.IsIso S.A (Ell.ellStr L) ψ) (x : cafOrhdSub S p) :
    x ∈ cafRaySub S p ↔ 0 < (Ell.ellEquiv hψ p x).re ∧ (Ell.ellEquiv hψ p x).im = 0 := by
  have hc := Ell.ellEquiv_trans_eq (Ell.chosenIso_spec (A := S.A)) p hψ
  set c : ℂ →+* ℂ := (((Ell.ellEquiv (Ell.chosenIso_spec (A := S.A)) p).symm.trans
    (Ell.ellEquiv hψ p)) : ℂ →+* ℂ) with hcdef
  have hx : Ell.ellEquiv hψ p (x : Ell.EllField S.A p) = c (cafEquiv S p x) := by
    simp [hcdef, cafEquiv]
  rw [cafRaySub, Submonoid.mem_comap]
  change 0 < (cafEquiv S p (x : Ell.EllField S.A p)).re ∧
    (cafEquiv S p (x : Ell.EllField S.A p)).im = 0 ↔ _
  rw [hx]
  rcases hc with h | h <;> rw [h]
  · rfl
  · simp only [Complex.conj_re, Complex.conj_im, neg_eq_zero]

/-- `O^▷(A_{S,p})^× × (0, 1] ≅ O^▷(A_{S,p})`, transported from `split_orhdC`. -/
theorem split_cafOrhdSub :
    Function.Bijective
      (fun x : (cafOrhdSub S p)ˣ × cafRaySub S p => (x.1 : cafOrhdSub S p) * x.2) := by
  let e := cafOrhdEquiv S p
  have he : ∀ (u : (cafOrhdSub S p)ˣ) (r : cafRaySub S p),
      e ((u : cafOrhdSub S p) * r) =
        ((Units.map e.toMulEquiv.toMonoidHom u : (orhdC)ˣ) : orhdC) *
          ((⟨e r, r.2⟩ : rayC) : orhdC) := fun u r => map_mul e _ _
  constructor
  · rintro ⟨u, r⟩ ⟨u', r'⟩ h
    have h' := congrArg e h
    simp only [he] at h'
    have := split_orhdC.1 (a₁ := (Units.map e.toMulEquiv.toMonoidHom u, ⟨e r, r.2⟩))
      (a₂ := (Units.map e.toMulEquiv.toMonoidHom u', ⟨e r', r'.2⟩)) h'
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1, h2⟩ := this
    refine Prod.ext (Units.ext ?_) (Subtype.ext ?_)
    · have := congrArg (fun w : (orhdC)ˣ => e.symm (w : orhdC)) h1
      simpa using this
    · have := congrArg (fun w : rayC => e.symm (w : orhdC)) h2
      simpa using this
  · intro m
    obtain ⟨⟨u', r'⟩, h⟩ := split_orhdC.2 (e m)
    have h' : (u' : orhdC) * (r' : orhdC) = e m := h
    refine ⟨⟨Units.map e.symm.toMulEquiv.toMonoidHom u', ⟨e.symm r', by
      change e (e.symm r') ∈ rayC
      rw [ContinuousMulEquiv.apply_symm_apply]
      exact r'.2⟩⟩, ?_⟩
    apply e.injective
    rw [he, ← h']
    congr 1
    · change e (e.symm (u' : orhdC)) = u'
      exact e.apply_symm_apply _
    · change e (e.symm (r' : orhdC)) = r'
      exact e.apply_symm_apply _

/-- **The object of `TM^⊢` determined by the CAF `A_{S,p}`** (IUT I, Example 3.4 (ii);
[AbsTopIII], Definition 5.6 (i)): `(O^▷(A_{S,p}), (0, 1])`. A construction from `S` and `p`
(the identification with `ℂ` used to read `|·|` and `(0, 1]` does not matter,
`mem_cafOrhdSub_iff`, `mem_cafRaySub_iff`). -/
def TMVdash.ofEllSp : TMVdash where
  M := cafOrhdSub S p
  ray := cafRaySub S p
  iso_orhd := ⟨cafOrhdEquiv S p⟩
  split := split_cafOrhdSub S p

/-- **`(O^▷(A_{S,p}), (0, 1])` is isomorphic in `TM^⊢` to the model `(O^▷_ℂ, (0, 1])`.** -/
def TMVdash.ofEllSpIso : (TMVdash.ofEllSp S p).Iso tmModel :=
  ⟨cafOrhdEquiv S p, fun _ => Iff.rfl⟩

end OfEllSp

/-! ### Constituents and prime-strips -/

/-- **A point of `†D_v`**, the image of a point of the model `E_Λ` under a chosen isomorphism. -/
def DArcComp.pt (X : DArcComp Λ) : X.S.X := (Classical.choice X.equiv_model).symm.e ptE

/-- **The mono-analyticisation `†D_v ↦ †D^⊢_v` at `v ∈ V^arc`** (IUT I, Definition 4.1 (iv),
Example 3.4 (ii)): the object of `TM^⊢` determined by the CAF `A_{†D_v}` at the point
`DArcComp.pt`; a `D^⊢`-constituent by `TMVdash.ofEllSpIso`. -/
def DArcComp.toVdash (X : DArcComp Λ) : DVdashArcComp :=
  ⟨TMVdash.ofEllSp X.S X.pt, ⟨TMVdash.ofEllSpIso X.S X.pt⟩⟩

variable (D : InitialThetaData.{0})

/-- **The mono-analyticisation `†D ↦ †D^⊢` of `D`-prime-strips** (IUT I, Definition 4.1 (iv)):
`DStripNon.toVdash` at `V^non` (named inputs `VdashInputs`, `PiToGQuotient`, as there) and
`DArcComp.toVdash` at `V^arc`. -/
def DStrip.toVdash (P : DStrip D) (h : ∀ v, VdashInputs D v) (h3 : ∀ v, PiToGQuotient D v) :
    DVdashStrip D :=
  ⟨DStripNon.toVdash D P.non h h3, fun v => (P.arc v).toVdash⟩

end PrimeStrip

end Multiradial

end Iut
