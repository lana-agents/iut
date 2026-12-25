/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.AutHolomorphic.Elliptic.EllNat
import Iut.Multiradial.PrimeStrip.Full

/-!
# The archimedean constituent `log(†F_v)` of the log-link (WP-L)

IUT III, Definition 1.1 (ii). At `v ∈ V^arc` the constituent `†F_v = (†C_v, †D_v, †κ_v)` of an
`F`-prime-strip determines the topological field `A_{†D_v}` of the Aut-holomorphic space `†D_v`
([AbsTopIII], Corollary 2.7; `Ell.EllField`, MR10). The logarithm on the universal covering of
the units of this field gives a new topological field, identified with `A_{†D_v}` itself, and
`log(†F_v)` is the triple

  `(C_v, †D_v, κ_log)`:

* the Frobenioid is the archimedean Frobenioid `C_v` of the new field (the Frobenioid of angular
  regions, `Angular.Obj`; it is the same Frobenioid for every field isomorphic to `ℂ`);
* the Aut-holomorphic space is `†D_v`, unchanged (IUT III, Proposition 1.2 (i));
* the Kummer structure `κ_log : O^▷(C_v) → A_{†D_v}` maps `O^▷(C_v) ≅ O^▷_ℂ` into the field
  `A_{†D_v}` through an isomorphism `T : †D_v ≅ E_Λ` of Aut-holomorphic spaces
  (`Angular.kummerEll`). `T` is chosen (`kummerIdArc`; `†κ_v` is not used); a different `T`
  changes `κ_log` only by complex conjugation (`logArcKappa_indet`). This ambiguity comes from the
  choice of `T`; it is *not* the indeterminacy of IUT III, Proposition 1.2 (vii), which
  concerns the mono-analytic `k∼ ⊂ (†G_v)` and `{±1}`-poly-isomorphisms.

## Main definitions and results

* `ellEquiv_congr`: `A_p ≅ ℂ` depends on `ψ : (E, A) ≅ E_Λ` only through `ψ`;
* `ellTransport_ellEquiv_symm`, `ellTransport_symm_ellEquiv_symm`: transport of `A_p` along an
  isomorphism with the model, read in `ℂ`;
* `logArcData S T`: the triple `(C_v, S, κ_log)` for an `EllSp` `S` and `T : S ≅ E_Λ`;
* **`logArcIso S T : logArcData S T ≅ F_v`** (an isomorphism of the data `(C, D, κ)`, over `T`):
  so `logArcData S T` is a constituent of an `F`-prime-strip at `v ∈ V^arc` (`logArcComp`);
* `logArcKappa_indet`: read through any `ψ : S ≅ E_Λ`, the Kummer structure `κ_log` is the
  identification `O^▷(C_v) ≅ O^▷_ℂ` or its complex conjugate.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace LogLink

open Iut.Frobenioid Iut.AutHol Iut.Multiradial.PrimeStrip

variable {Λ : PeriodPair}

/-! ### `A_p ≅ ℂ` along isomorphisms with the model -/

section EllField

variable {X : Type} [TopologicalSpace X] {A : AutHolStr X} [Fact (Ell.IsEllModel A)]

/-- `A_p ≅ ℂ` depends on the isomorphism `ψ` with `E_Λ` only through `ψ`. -/
theorem ellEquiv_congr {L : PeriodPair} {ψ ψ' : X ≃ₜ Ell.punct L} (h : ψ = ψ')
    (hψ : IsIso A (Ell.ellStr L) ψ) (hψ' : IsIso A (Ell.ellStr L) ψ') (p : X) :
    Ell.ellEquiv hψ p = Ell.ellEquiv hψ' p := by
  subst h
  rfl

/-- **Transport of `A_p` to the model, read in `ℂ`**: for `S : (X, A) ≅ E_Λ`, the transport
along `S` of the element read as `z` through `S` is the element of the model read as `z`. -/
theorem ellTransport_ellEquiv_symm {S : X ≃ₜ Ell.punct Λ} (hS : IsIso A (Ell.ellStr Λ) S)
    (p : X) (z : ℂ) :
    Ell.ellTransport hS p ((Ell.ellEquiv hS p).symm z) =
      (Ell.ellEquiv (IsIso.refl (Ell.ellStr Λ)) (S p)).symm z := by
  apply (Ell.ellEquiv (IsIso.refl (Ell.ellStr Λ)) (S p)).injective
  rw [RingEquiv.apply_symm_apply, ← Ell.ellEquiv_trans_apply hS (IsIso.refl _) p,
    ellEquiv_congr (ψ' := S) (by ext; rfl) _ hS p, RingEquiv.apply_symm_apply]

/-- **Transport of the model to `A_p`, read in `ℂ`**: for `S : (X, A) ≅ E_Λ`, the transport
along `S⁻¹` of the element of the model read as `z` is the element read as `z` through `S`. -/
theorem ellTransport_symm_ellEquiv_symm {S : X ≃ₜ Ell.punct Λ}
    (hS : IsIso A (Ell.ellStr Λ) S) (p : Ell.punct Λ) (z : ℂ) :
    Ell.ellTransport hS.symm p ((Ell.ellEquiv (IsIso.refl (Ell.ellStr Λ)) p).symm z) =
      (Ell.ellEquiv hS (S.symm p)).symm z := by
  apply (Ell.ellEquiv hS (S.symm p)).injective
  rw [RingEquiv.apply_symm_apply, ← Ell.ellEquiv_trans_apply hS.symm hS p,
    ellEquiv_congr (ψ' := Homeomorph.refl _) (by ext; simp) _ (IsIso.refl _) p,
    RingEquiv.apply_symm_apply]

end EllField

/-! ### The constituent `log(†F_v)` -/

section Constituent

/-- **The Kummer structure `κ_log` of `log(†F_v)`** (IUT III, Definition 1.1 (ii)): `O^▷` of the
archimedean Frobenioid `C_v`, identified with `O^▷_ℂ`, mapped into the field `A_{S}` of the
Aut-holomorphic space `S = †D_v` through `T : S ≅ E_Λ` (`Angular.kummerEll`). -/
def logArcKappa (S : EllSp) (T : S.Iso (ellModel Λ)) (p : S.X) (A : (fArcModel Λ).F.C)
    (hA : IsIsotropic (fArcModel Λ).F.P A) (e : Orhd (fArcModel Λ).F.P A) : Ell.EllField S.A p :=
  Angular.kummerEll (L := Λ) T.hol p hA e

/-- **The triple `log(†F_v) = (C_v, †D_v, κ_log)`** (IUT III, Definition 1.1 (ii)) for
`†D_v = S` and the identification `T : S ≅ E_Λ`. -/
def logArcData (S : EllSp) (T : S.Iso (ellModel Λ)) : FArcData where
  F := (fArcModel Λ).F
  S := S
  kappa := logArcKappa S T

/-- **`log(†F_v) ≅ F_v`**: the identity of `C_v` and `T` on the Aut-holomorphic spaces are
compatible with the Kummer structures, read through every isomorphism with a once-punctured
torus. -/
def logArcIso (S : EllSp) (T : S.Iso (ellModel Λ)) : (logArcData S T).Iso (fArcModel Λ) where
  F := FrobCat.Iso.refl _
  S := T
  map_iso _ h := h
  map_orhd _ _ h := h
  inv_iso _ h := h
  inv_orhd _ _ h := h
  kappa p A hA e L ψ hψ := by
    exact (Ell.ellEquiv_trans_apply T.hol hψ p _).trans
      (congrArg (Ell.ellEquiv hψ (T.e p)) (ellTransport_ellEquiv_symm T.hol p _))
  kappaInv p B hB e L ψ hψ := by
    exact (Ell.ellEquiv_trans_apply T.hol.symm hψ p _).trans
      (congrArg (Ell.ellEquiv hψ (T.e.symm p)) (ellTransport_symm_ellEquiv_symm T.hol p _))

/-- **The constituent `log(†F_v)`** at `v ∈ V^arc`, for `†D_v = S` and `T : S ≅ E_Λ`. -/
def logArcCompOf (S : EllSp) (T : S.Iso (ellModel Λ)) : FArcComp Λ :=
  ⟨logArcData S T, ⟨logArcIso S T⟩⟩

/-- **The Aut-holomorphic space of `log(†F_v)` is `†D_v`** (IUT III, Proposition 1.2 (i)). -/
@[simp] theorem logArcCompOf_S (S : EllSp) (T : S.Iso (ellModel Λ)) :
    (logArcCompOf S T).X.S = S := rfl

/-- **The Kummer structure of `log(†F_v)` read in `ℂ`** through `T` is the identification
`O^▷(C_v) ≅ O^▷_ℂ`. -/
theorem ellEquiv_logArcKappa (S : EllSp) (T : S.Iso (ellModel Λ)) (p : S.X) (A : (fArcModel Λ).F.C)
    (hA : IsIsotropic (fArcModel Λ).F.P A) (e : Orhd (fArcModel Λ).F.P A) :
    Ell.ellEquiv T.hol p (logArcKappa S T p A hA e) = Angular.val e.1 :=
  Angular.ellEquiv_kummerEll T.hol p hA e

/-- **The `Gal(ℂ/ℝ)`-ambiguity of `κ_log` from the chosen `T`** (not the indeterminacy of IUT III,
Proposition 1.2 (vii)): read through any isomorphism `ψ : S ≅ E_Λ`, the Kummer structure of
`log(†F_v)` is the identification `O^▷(C_v) ≅ O^▷_ℂ` or its complex conjugate, uniformly on
`O^▷(A)`. -/
theorem logArcKappa_indet (S : EllSp) (T : S.Iso (ellModel Λ)) {L : PeriodPair}
    {ψ : S.X ≃ₜ Ell.punct L} (hψ : IsIso S.A (Ell.ellStr L) ψ) (p : S.X) (A : (fArcModel Λ).F.C)
    (hA : IsIsotropic (fArcModel Λ).F.P A) :
    (∀ e, Ell.ellEquiv hψ p (logArcKappa S T p A hA e) = Angular.val e.1) ∨
      ∀ e, Ell.ellEquiv hψ p (logArcKappa S T p A hA e) = starRingEnd ℂ (Angular.val e.1) :=
  Angular.kummerEll_indet T.hol p hψ hA

end Constituent

end LogLink

end Multiradial

end Iut
