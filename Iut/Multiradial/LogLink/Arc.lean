/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogLink.Local
import Iut.LogLink.GaloisArch

/-!
# The Kummer part of IUT III, Proposition 1.2 (vii) on the genuine constituents at `V^arc`

(MR26, step 3.) At `v ∈ V^arc` the constituent `‡F_v = (‡C_v, ‡D_v, ‡κ_v)` of a genuine
`F`-prime-strip (`Iut.Multiradial.PrimeStrip.FArcComp`) carries a Kummer structure
`‡κ_v : O^▷(‡C_v) → A_{‡D_v}` into the field `A_{‡D_v}` reconstructed from the Aut-holomorphic
space `‡D_v` (`Ell.EllField`, [AbsTopIII] Corollary 2.7 (e)). This field is a topological field
isomorphic to `ℂ`, but only through a choice: an isomorphism `ψ : ‡D_v ≅ E_Λ` of Aut-holomorphic
spaces with a once-punctured complex torus gives `Ell.ellEquiv hψ p : A_{‡D_v} ≅ ℂ`. The
archimedean log-link of IUT III, Definition 1.1 (ii) is the logarithm on (the universal covering
of) the units of this field; read in `ℂ` through `ψ` it is `Complex.log`, well defined modulo the
deck transformations `2πiℤ`.

IUT III, Proposition 1.2 (vii): the log-shell at `v ∈ V^arc` (the closed disc of radius `π`, the
image of the units) is defined up to the archimedean poly-isomorphism `{±1} × Gal(ℂ/ℝ)`
(`Iut.LogLink.ArchPolyIso`: the orbit of the identity under the independent actions of `{±1}` on
the direct factors `ℝ`, `iℝ` of `ℂ`; `Iut/LogLink/GaloisArch.lean`), and is preserved by it.
Here this is proved on the genuine Kummer structures, for every `F`-prime-strip `P` and every
`v ∈ V^arc`, for the two choices that enter: the identification `ψ` and the inversion of the
units.

## Main definitions

* `kummerRead X hψ p A hA e`: the Kummer image `κ(e) ∈ A_{D}` of `e ∈ O^▷(A)` read in `ℂ` through
  `ψ` (`Ell.ellEquiv hψ p`), for any collection `X : FArcData` (in particular `(P.arc v).X`);
* `arcTransition hψ hψ' p`: the transition `ℂ ≅ A_D ≅ ℂ` between the readings through `ψ`, `ψ'`.

## Main results

* **`arcTransition_archPolyIso`**: the transition is (the underlying map of) an element of the
  poly-isomorphism `ArchPolyIso` of Proposition 1.2 (vii) — it is `id` or the complex
  conjugation — and preserves the log-shell `closedBall 0 π`;
* **`norm_log_kummerRead_le_pi`**: the logarithms of the Kummer images of the units of
  `O^▷(A)` (the elements of absolute value `1`) lie in the log-shell, whatever `ψ`;
* **`log_kummerRead_transition`**: the logarithms of the Kummer images read through `ψ'` are those
  read through `ψ`, transformed by the transition, modulo the deck group `2πiℤ`;
* **`logLink_prop12_vii_kummer`** (the Kummer part of Proposition 1.2 (vii), for every
  `P : FStrip D` and `v ∈ V^arc`): the readings of the log-shell of `(P.arc v)` through any two
  `ψ, ψ'` differ by an element of `{±1} × Gal(ℂ/ℝ)` which preserves the log-shell;
* **`exp_neg_log_kummerRead`**: the order-two automorphism `−1` of the log-shell is induced by the
  inversion of the units (`z ↦ z⁻¹` on the Kummer images);
* **`logLink_arc_kummerRead`**: the Kummer structure of the constituent `log(†F)_v` read through
  any `ψ` is `O^▷(C_v) ≅ O^▷_ℂ` or its conjugate. The `Gal(ℂ/ℝ)` ambiguity comes from the chosen
  `T` (`kummerIdArc`); it is not the indeterminacy of Proposition 1.2 (vii).

## Remaining debts (`TODO(MR26)`, `TODO(MR10)`)

* The constituent `log(†F)_v = (C_v, †D_v, κ_log)` is constructed in `ArcFrob.lean`
  (`logLink_arc_kummerRead` below: its Kummer structure is determined up to `Gal(ℂ/ℝ)`). The
  archimedean log map itself, `u ↦ log κ(u)` on the units of `†F_v`, is only available through a
  reading `ψ` (`Complex.log ∘ kummerRead`, well defined modulo `2πiℤ` and `Gal(ℂ/ℝ)`); the
  universal covering of the units of `A_{†D_v}` is not constructed.
* `†D_v` is modelled on `E_{Λ_v}` (`PrimeStrip.lamV`, WP-ARC; formerly one fixed `E_{Λ₀}`,
  caveat H5); its comparison with the orbispace of `E_v` is not formalised.
* Shell #18 (`Iut.LogLink.ArchLogLink`, `ArchColumn`) still stands for the same reason.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace LogLink

open Iut.Frobenioid Iut.AutHol Iut.Multiradial.PrimeStrip Complex Metric
open scoped ComplexConjugate

/-! ### Readings of the Kummer structure through isomorphisms with `E_Λ` -/

section Read

variable (X : FArcData) {L L' : PeriodPair} {ψ : X.S.X ≃ₜ Ell.punct L}
  {ψ' : X.S.X ≃ₜ Ell.punct L'}

/-- **The Kummer image `κ(e) ∈ A_D` of `e ∈ O^▷(A)`, read in `ℂ` through `ψ : D ≅ E_Λ`.** -/
def kummerRead (hψ : AutHol.IsIso X.S.A (Ell.ellStr L) ψ) (p : X.S.X) (A : X.F.C)
    (hA : IsIsotropic X.F.P A) (e : Orhd X.F.P A) : ℂ :=
  Ell.ellEquiv hψ p (X.kappa p A hA e)

variable {X}

/-- **The transition `ℂ ≅ A_D ≅ ℂ` between the readings through `ψ` and `ψ'`.** -/
def arcTransition (hψ : AutHol.IsIso X.S.A (Ell.ellStr L) ψ)
    (hψ' : AutHol.IsIso X.S.A (Ell.ellStr L') ψ') (p : X.S.X) : ℂ ≃+* ℂ :=
  (Ell.ellEquiv hψ p).symm.trans (Ell.ellEquiv hψ' p)

theorem continuous_arcTransition (hψ : AutHol.IsIso X.S.A (Ell.ellStr L) ψ)
    (hψ' : AutHol.IsIso X.S.A (Ell.ellStr L') ψ') (p : X.S.X) :
    Continuous (arcTransition hψ hψ' p) :=
  (Ell.continuous_ellEquiv hψ' p).comp (Ell.continuous_ellEquiv_symm hψ p)

/-- The transition maps the reading through `ψ` to the reading through `ψ'`. -/
theorem arcTransition_kummerRead (hψ : AutHol.IsIso X.S.A (Ell.ellStr L) ψ)
    (hψ' : AutHol.IsIso X.S.A (Ell.ellStr L') ψ') (p : X.S.X) (A : X.F.C)
    (hA : IsIsotropic X.F.P A) (e : Orhd X.F.P A) :
    arcTransition hψ hψ' p (kummerRead X hψ p A hA e) = kummerRead X hψ' p A hA e := by
  simp [arcTransition, kummerRead]

/-- **The transition is the identity or the complex conjugation.** -/
theorem arcTransition_eq_id_or_conj (hψ : AutHol.IsIso X.S.A (Ell.ellStr L) ψ)
    (hψ' : AutHol.IsIso X.S.A (Ell.ellStr L') ψ') (p : X.S.X) :
    (∀ z, arcTransition hψ hψ' p z = z) ∨ ∀ z, arcTransition hψ hψ' p z = conj z := by
  rcases Ell.ellEquiv_trans_eq hψ p hψ' with h | h
  · exact Or.inl fun z => congrArg (fun f : ℂ →+* ℂ => f z) h
  · exact Or.inr fun z => congrArg (fun f : ℂ →+* ℂ => f z) h

/-- **The transition belongs to the poly-isomorphism of IUT III, Proposition 1.2 (vii)**
(`{±1} × Gal(ℂ/ℝ)`, `ArchPolyIso`) and preserves the archimedean log-shell `closedBall 0 π`. -/
theorem arcTransition_archPolyIso (hψ : AutHol.IsIso X.S.A (Ell.ellStr L) ψ)
    (hψ' : AutHol.IsIso X.S.A (Ell.ellStr L') ψ') (p : X.S.X) :
    ∃ T : ℂ ≃ₗ[ℝ] ℂ, (∀ z, T z = arcTransition hψ hψ' p z) ∧ Iut.LogLink.ArchPolyIso T ∧
      T '' closedBall 0 Real.pi = closedBall 0 Real.pi := by
  obtain ⟨T, hT, hpoly⟩ := Iut.LogLink.archPolyIso_of_ringEquiv _
    (continuous_arcTransition hψ hψ' p)
  exact ⟨T, hT, hpoly, hpoly.image_closedBall Real.pi⟩

/-- **The logarithms of the Kummer images of the units lie in the log-shell**: for `e ∈ O^▷(A)`
whose Kummer image (read through `ψ`) has absolute value `1`, `‖log κ(e)‖ ≤ π`. The condition
does not depend on `ψ` (`norm_kummerRead_eq`). -/
theorem norm_log_kummerRead_le_pi (hψ : AutHol.IsIso X.S.A (Ell.ellStr L) ψ) (p : X.S.X)
    (A : X.F.C) (hA : IsIsotropic X.F.P A) (e : Orhd X.F.P A)
    (he : ‖kummerRead X hψ p A hA e‖ = 1) :
    Complex.log (kummerRead X hψ p A hA e) ∈ closedBall (0 : ℂ) Real.pi := by
  rw [mem_closedBall, dist_zero_right]
  exact Iut.LogLink.norm_log_le_pi he

/-- The absolute value of a Kummer image does not depend on the reading. -/
theorem norm_kummerRead_eq (hψ : AutHol.IsIso X.S.A (Ell.ellStr L) ψ)
    (hψ' : AutHol.IsIso X.S.A (Ell.ellStr L') ψ') (p : X.S.X) (A : X.F.C)
    (hA : IsIsotropic X.F.P A) (e : Orhd X.F.P A) :
    ‖kummerRead X hψ' p A hA e‖ = ‖kummerRead X hψ p A hA e‖ := by
  rw [← arcTransition_kummerRead hψ hψ']
  exact Iut.LogLink.norm_ringEquiv _ (continuous_arcTransition hψ hψ' p) _

/-- **The logarithms read through `ψ'` are those read through `ψ`, transformed by the transition,
modulo the deck group `2πiℤ`** of the universal covering `exp : ℂ → ℂ^×` (the archimedean
log-link of Definition 1.1 (ii) is defined on the universal covering). -/
theorem log_kummerRead_transition (hψ : AutHol.IsIso X.S.A (Ell.ellStr L) ψ)
    (hψ' : AutHol.IsIso X.S.A (Ell.ellStr L') ψ') (p : X.S.X) (A : X.F.C)
    (hA : IsIsotropic X.F.P A) (e : Orhd X.F.P A) (he : kummerRead X hψ p A hA e ≠ 0) :
    ∃ n : ℤ, Complex.log (kummerRead X hψ' p A hA e) -
        arcTransition hψ hψ' p (Complex.log (kummerRead X hψ p A hA e)) =
      n * (2 * Real.pi * I) := by
  rw [← Complex.exp_eq_one_iff, Complex.exp_sub, ← arcTransition_kummerRead hψ hψ']
  have he' : arcTransition hψ hψ' p (kummerRead X hψ p A hA e) ≠ 0 :=
    (map_ne_zero _).2 he
  rw [Complex.exp_log he']
  rcases arcTransition_eq_id_or_conj hψ hψ' p with h | h
  · rw [h, h, Complex.exp_log he, div_self he]
  · rw [h, h, Complex.exp_conj, Complex.exp_log he, div_self ((map_ne_zero _).2 he)]

/-- **The order-two automorphism `−1` of the log-shell is induced by the inversion of the units**:
`exp(−log κ(e)) = κ(e)⁻¹`, and `−log κ(e)` lies in the log-shell with `log κ(e)`. -/
theorem exp_neg_log_kummerRead (hψ : AutHol.IsIso X.S.A (Ell.ellStr L) ψ) (p : X.S.X)
    (A : X.F.C) (hA : IsIsotropic X.F.P A) (e : Orhd X.F.P A)
    (he : ‖kummerRead X hψ p A hA e‖ = 1) :
    Complex.exp (-Complex.log (kummerRead X hψ p A hA e)) = (kummerRead X hψ p A hA e)⁻¹ ∧
      -Complex.log (kummerRead X hψ p A hA e) ∈ closedBall (0 : ℂ) Real.pi := by
  have h0 : kummerRead X hψ p A hA e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    exact zero_ne_one he
  exact ⟨Iut.LogLink.exp_neg_log h0,
    (Iut.LogLink.neg_conj_mem_closedBall (norm_log_kummerRead_le_pi hψ p A hA e he)).1⟩

end Read

/-! ### Proposition 1.2 (vii) on the genuine `F`-prime-strips -/

section Strip

variable {D : InitialThetaData.{0}}

/-- **The Kummer part of IUT III, Proposition 1.2 (vii)** at `v ∈ V^arc`, for every genuine
`F`-prime-strip `P` (in particular for `logLink P`, whose Aut-holomorphic spaces are those of `P`,
`logLink_arc_S`): for any two isomorphisms `ψ, ψ'` of `‡D_v` with once-punctured
complex tori and any point `p`, there is an element `T` of the poly-isomorphism `{±1} × Gal(ℂ/ℝ)`
(`ArchPolyIso`) preserving the log-shell `closedBall 0 π`, such that for every unit `e` of
`O^▷(A)` (`A` isotropic) the Kummer image read through `ψ'` is `T` of the one read through `ψ`,
its logarithm lies in the log-shell, and the logarithms correspond under `T` modulo `2πiℤ`. -/
theorem logLink_prop12_vii_kummer (P : FStrip D) (v : Varc D) {L L' : PeriodPair}
    {ψ : (P.arc v).X.S.X ≃ₜ Ell.punct L} {ψ' : (P.arc v).X.S.X ≃ₜ Ell.punct L'}
    (hψ : AutHol.IsIso (P.arc v).X.S.A (Ell.ellStr L) ψ)
    (hψ' : AutHol.IsIso (P.arc v).X.S.A (Ell.ellStr L') ψ') (p : (P.arc v).X.S.X) :
    ∃ T : ℂ ≃ₗ[ℝ] ℂ, Iut.LogLink.ArchPolyIso T ∧
      T '' closedBall 0 Real.pi = closedBall 0 Real.pi ∧
      ∀ (A : (P.arc v).X.F.C) (hA : IsIsotropic (P.arc v).X.F.P A)
        (e : Orhd (P.arc v).X.F.P A), ‖kummerRead (P.arc v).X hψ p A hA e‖ = 1 →
        kummerRead (P.arc v).X hψ' p A hA e = T (kummerRead (P.arc v).X hψ p A hA e) ∧
        Complex.log (kummerRead (P.arc v).X hψ p A hA e) ∈ closedBall (0 : ℂ) Real.pi ∧
        Complex.log (kummerRead (P.arc v).X hψ' p A hA e) ∈ closedBall (0 : ℂ) Real.pi ∧
        ∃ n : ℤ, Complex.log (kummerRead (P.arc v).X hψ' p A hA e) -
            T (Complex.log (kummerRead (P.arc v).X hψ p A hA e)) = n * (2 * Real.pi * I) := by
  obtain ⟨T, hT, hpoly, hball⟩ := arcTransition_archPolyIso hψ hψ' p
  refine ⟨T, hpoly, hball, fun A hA e he => ?_⟩
  have he0 : kummerRead (P.arc v).X hψ p A hA e ≠ 0 := by
    intro h
    rw [h, norm_zero] at he
    exact zero_ne_one he
  refine ⟨by rw [hT, arcTransition_kummerRead], norm_log_kummerRead_le_pi hψ p A hA e he,
    norm_log_kummerRead_le_pi hψ' p A hA e (by rw [norm_kummerRead_eq hψ hψ', he]), ?_⟩
  rw [hT]
  exact log_kummerRead_transition hψ hψ' p A hA e he0

/-- **The Kummer structure of `log(†F)_v`, `v ∈ V^arc`, up to `Gal(ℂ/ℝ)`** (IUT III,
Definition 1.1 (ii)); the ambiguity comes from the chosen `T`, not from Proposition 1.2 (vii):
read through any isomorphism `ψ` of `†D_v = ((logLink P).arc v).X.S` with a once-punctured
torus, the Kummer structure of the constituent `log(†F)_v` is the identification
`O^▷(C_v) ≅ O^▷_ℂ` or its complex conjugate. -/
theorem logLink_arc_kummerRead (P : FStrip D) (v : Varc D) {L : PeriodPair}
    {ψ : ((logLink P).arc v).X.S.X ≃ₜ Ell.punct L}
    (hψ : AutHol.IsIso ((logLink P).arc v).X.S.A (Ell.ellStr L) ψ)
    (p : ((logLink P).arc v).X.S.X) (A : (fArcModel (lamV D v)).F.C)
    (hA : IsIsotropic (fArcModel (lamV D v)).F.P A) :
    (∀ e, kummerRead ((logLink P).arc v).X hψ p A hA e = Angular.val e.1) ∨
      ∀ e, kummerRead ((logLink P).arc v).X hψ p A hA e = conj (Angular.val e.1) :=
  logArcKappa_indet _ _ hψ p A hA

end Strip

end LogLink

end Multiradial

end Iut
