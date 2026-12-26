/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.KappaSol
import Iut.Multiradial.Kappa.KSolAut

/-!
# `π₁^{rat/κ-sol}` and `π₁^{κ-sol}` of the genuine initial Θ-data (IUT I, Rem. 3.1.7) (WP-KAPPA2)

Terminology (IUT I, Ex. 5.1 (v)): `Gal(\bar{L}_C/L_C(κ-sol))` (`PiKSol`, `piKSolMod`) is
`π₁^{rat/κ-sol}`; `π₁^{κ-sol}` is the quotient `Gal(L_C(κ-sol)/L_C) ≅ Gal(\bar{L}_C/L_C)/PiKSol`;
`outMap` is the κ-sol-outer representation `π₁^{κ-sol} → Out^{κ-sol}(π₁^{rat/κ-sol})`.

The generic constructions of `Kappa/KappaSol.lean` and `Kappa/KSolAut.lean` at the genuine
initial Θ-data `D`: `L = F_mod`, `\bar{L} = F̄` (`D.Fbar`), `\bar{L}_C = LbarC D =
AlgebraicClosure (F̄(x))` (`Kappa/Genuine.lean`), `g = gMod D` (the strictly critical points) and
`F_sol = Iut.solvableClosure` (the compositum of the finite solvable Galois subextensions of
`F̄/F_mod`, IUT I, Def. 3.1 (b); a derived object of `D`).

## Inputs (honesty requirement (1))

Everything here depends on `D` only through `F_mod ⊆ F̄`, `j(E_F)` (through `gMod D`, i.e. the
chosen model `E_mod = ofJ j` and its `x`-coordinate, `Kappa/Coordinate.lean`) and `F_sol`. The
group `π₁(†D^⊚)` and the group-theoretic reconstruction of these objects from it ([AbsTopIII]
Thm 1.9) are **not** used: these are the field-theoretic ("Frobenius-like") objects.

## Results (all **proved**, no named hypothesis, by instantiating the generic results)

* `normal_Fsol`: `F_sol / F_mod` is normal.
* `apply_mem_MInfKappa`: `Gal(\bar{L}_C / L_C)` (`L_C = F_mod(x)`) preserves `M^{∞κ} = MInfKappa D`;
  the action of the quotient `π₁^{κ-sol}` on `M^{∞κ}` (IUT I, Ex. 5.1 (v)) is induced by it
  (`PiKSol` acts trivially on `M^{∞κ} ⊆ L_C(κ-sol)`).
* `LCksolMod D` (`L_C(κ-sol)`, generated over `L_C` by the κ-solvable elements, see the docstring
  of `KSol.LCksol`), `piKSolMod D = Gal(\bar{L}_C/L_C(κ-sol))`: `exact_sequence_mod` (the
  tautological exact sequence of Rem. 3.1.7 (iv)); `MInfKappa D ⊆ L_C(κ-sol)` and
  `F_sol ⊆ L_C(κ-sol)` (`mem_LCksolMod_of_mem_MInfKappa`, `mem_LCksolMod_of_mem_Fsol`).
* The conjugation diagram of Rem. 3.1.7 (iv) at `D`: `conjKSol`, `outMap`, `outMap_mk`
  (commutativity, **by construction**), and `cartesian_mod`: the diagram is cartesian **if**
  `Gal(\bar{L}_C/L_C(κ-sol))` is center-free. The center-freeness (paper: IUT I Lemma 2.7 (vi),
  (vii) and [NodNon] Thm C) is **not proved**; it is a hypothesis of `cartesian_mod` only, with no
  consumer, so it is not a debt.
* `pairIso`: **only a formal compatibility statement**, not a construction of the symmetrizing
  isomorphisms. For `γ ∈ Gal(\bar{L}_C / L_C)`: (1) `PiKSol` is normal, (2) `γ` is a bijection of
  `M^{∞κ}` (`apply_mem_MInfKappa`), (3) the identity `γ (π f) = (γ π γ⁻¹)(γ f)`, which is
  formal. Since `M^{∞κ} ⊆ L_C(κ-sol)`, `PiKSol` acts trivially on `M^{∞κ}`; the relevant action
  is that of `Gal(\bar{L}_C/L_C)`, i.e. of its quotient `π₁^{κ-sol}`.

## Not done

* The linear disjointness of `L_C(C_K)` and `F(μ_l) · L_C(κ-sol)` over `F(μ_l) · L_C`
  (Rem. 3.1.7 (iii); uses that `SL₂(F_l)` is perfect) and the action of
  `Gal(L_C(C_K)/F(μ_l) · L_C)` on `L_C(C_K) · L_C(κ-sol)`.
* The characterisation "κ-solvable iff some power is ∞κ×-coric in `F_sol · L_C`" (Rem. 3.1.7
  (iii), "one verifies immediately").
* The profinite topologies on `Aut^{κ-sol}`, `Out^{κ-sol}` and the continuity of the arrows.
* The labelled copies `{π₁^{κ-sol} ↷ M^⊛_{∞κ}}_j`, `j ∈ LabCusp(†D^⊚)`
  (`Theater/LabCuspModel.lean`), with the symmetrizing isomorphisms of IUT II, Cor. 4.7 (ii).
  These are induced by the `F^⋇_l`-poly-action on `†D^⊚` (IUT I, Ex. 4.3 (iv)), i.e. by elements
  of `π₁(†D^⊛)` permuting the cusps of `C_K`. The comparison of `π₁(C_K)` and its cusps with the
  Galois groups of this file is not formalised. Only the formal compatibility `pairIso` for
  `γ ∈ Gal(\bar{L}_C/L_C)` is proved; it says nothing about elements of `π₁(†D^⊛)`.
-/

open Polynomial

noncomputable section

namespace Iut.Multiradial.Kappa.Genuine

open KSol

attribute [local instance] KSol.ratAlg

variable (D : InitialThetaData.{0})

/-- **`F_sol`** (IUT I, Def. 3.1 (b)): the maximal solvable subextension of `F̄ / F_mod`. -/
abbrev Fsol : IntermediateField (Fmod D) D.Fbar := solvableClosure D.F D.E D.Fbar

/-- **`F_sol / F_mod` is normal** (a compositum of Galois extensions). Proved. -/
instance normal_Fsol : Normal (Fmod D) (Fsol D) := by
  haveI : ∀ L : IntermediateField (Fmod D) D.Fbar, Normal (Fmod D) ↥(⨆ (_ : L ∈
      {L : IntermediateField (Fmod D) D.Fbar | FiniteDimensional (Fmod D) ↥L ∧
        IsGalois (Fmod D) ↥L ∧ IsSolvable (↥L ≃ₐ[Fmod D] ↥L)}), L) := by
    intro L
    by_cases h : L ∈ {L : IntermediateField (Fmod D) D.Fbar | FiniteDimensional (Fmod D) ↥L ∧
        IsGalois (Fmod D) ↥L ∧ IsSolvable (↥L ≃ₐ[Fmod D] ↥L)}
    · rw [iSup_pos h]
      haveI := h.2.1
      infer_instance
    · rw [iSup_neg h]
      infer_instance
  unfold Fsol solvableClosure
  exact IntermediateField.normal_iSup (Fmod D) D.Fbar _

instance isAlgebraic_Fmod_Fbar : Algebra.IsAlgebraic (Fmod D) D.Fbar :=
  Algebra.IsAlgebraic.tower_top (K := ℚ) (Fmod D)

instance charZero_Fmod : CharZero (Fmod D) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (Fmod D)).injective

theorem gL_ne_zero : gL D ≠ 0 := by
  intro h; have := natDegree_gL D; rw [h, natDegree_zero] at this; omega

instance fact_gL_ne_zero : Fact (gL D ≠ 0) := ⟨gL_ne_zero D⟩

/-- **`Gal(\bar{L}_C / L_C)`**, `L_C = F_mod(x)`, `\bar{L}_C = LbarC D`. -/
abbrev GalMod : Type := GalLC (Fmod D) D.Fbar

/-- **`Gal(\bar{L}_C / L_C)` preserves `M^{∞κ}`** at `D`. Proved. -/
theorem apply_mem_MInfKappa (σ : GalMod D) {f : LbarC D} (hf : f ∈ MInfKappa D) :
    σ f ∈ MInfKappa D :=
  isInfKappaCoric_apply (gL_ne_zero D) σ hf

/-- **`L_C(κ-sol)`** at `D`. -/
abbrev LCksolMod : IntermediateField (RatFunc (Fmod D)) (LbarC D) :=
  LCksol (Fmod D) (gMod D) (Fsol D)

/-- **`Gal(\bar{L}_C / L_C(κ-sol))`** at `D`. -/
abbrev piKSolMod : Subgroup (GalMod D) := PiKSol (Fmod D) (gMod D) (Fsol D)

/-- `L_C(κ-sol)` is normal over `L_C` at `D`. Proved. -/
instance normal_LCksolMod : Normal (RatFunc (Fmod D)) (LCksolMod D) :=
  normal_LCksol (gL_ne_zero D)

/-- `Gal(\bar{L}_C / L_C(κ-sol))` is normal in `Gal(\bar{L}_C / L_C)` at `D`. Proved. -/
instance piKSolMod_normal : (piKSolMod D).Normal :=
  piKSol_normal (gL := gL D)

/-- **The tautological exact sequence of IUT I, Rem. 3.1.7 (iv), at `D`.** Proved. -/
theorem exact_sequence_mod :
    (AlgEquiv.restrictNormalHom (F := RatFunc (Fmod D)) (K₁ := LbarC D) (LCksolMod D)).ker =
        piKSolMod D ∧
      Function.Surjective
        (AlgEquiv.restrictNormalHom (F := RatFunc (Fmod D)) (K₁ := LbarC D) (LCksolMod D)) :=
  exact_sequence (S := Fsol D) (gL_ne_zero D)

/-- `M^{∞κ} ⊆ L_C(κ-sol)` (the ∞κ-coric elements are κ-solvable, with `c = 1`). Proved. -/
theorem mem_LCksolMod_of_mem_MInfKappa {f : LbarC D} (hf : f ∈ MInfKappa D) :
    f ∈ LCksolMod D :=
  IntermediateField.subset_adjoin _ _ ⟨1, (Fsol D).one_mem, one_ne_zero, f, hf, by simp⟩

/-- `F_sol^× ⊆ L_C(κ-sol)` (constants of `F_sol` are κ-solvable, with `h = 1`). Proved. -/
theorem mem_LCksolMod_of_mem_Fsol {c : D.Fbar} (hc : c ∈ Fsol D) (hc0 : c ≠ 0) :
    algebraMap D.Fbar (LbarC D) c ∈ LCksolMod D :=
  IntermediateField.subset_adjoin _ _
    ⟨c, hc, hc0, 1, isInfKappaCoric_of_isOfFinOrder IsOfFinOrder.one, by simp⟩

/-- **The conjugation diagram of IUT I, Rem. 3.1.7 (iv), at `D` is cartesian if
`Gal(\bar{L}_C / L_C(κ-sol))` is center-free.** Proved (generic
`cartesian_of_center_eq_bot`); the center-freeness is a hypothesis (not proved here). -/
theorem cartesian_mod (hZ : Subgroup.center (piKSolMod D) = ⊥)
    (φ : AutKSol (piKSolMod D)) (q : GalMod D ⧸ piKSolMod D)
    (h : (φ : OutKSol (piKSolMod D)) = outMap (piKSolMod D) q) :
    ∃! g : GalMod D, conjKSol (piKSolMod D) g = φ ∧ (g : GalMod D ⧸ piKSolMod D) = q :=
  cartesian_of_center_eq_bot _ hZ φ q h

end Iut.Multiradial.Kappa.Genuine

namespace Iut.Multiradial.Kappa.Genuine

open KSol

attribute [local instance] KSol.ratAlg

variable (D : InitialThetaData.{0})

/-- **Formal compatibility of `γ ∈ Gal(\bar{L}_C / L_C)` with `PiKSol = π₁^{rat/κ-sol}` and
`M^{∞κ}`.** Three conjuncts: (1) normality of `PiKSol` (restates `piKSolMod_normal`); (2) `γ`
maps `M^{∞κ}` bijectively onto itself (restates `apply_mem_MInfKappa`); (3) the identity
`γ (π f) = (γ π γ⁻¹)(γ f)`, which is purely formal. Note `M^{∞κ} ⊆ L_C(κ-sol)`
(`mem_LCksolMod_of_mem_MInfKappa`), so `PiKSol` acts trivially on `M^{∞κ}`; the relevant action
is that of `Gal(\bar{L}_C/L_C)`, i.e. of its quotient `π₁^{κ-sol}`. This is **not** the
`F^⋇_l`-symmetrizing isomorphisms of IUT II, Cor. 4.7 (ii) (which would need the labelled copies
and the group-theoretic `M^⊛_{∞κ}`), and which `γ` realises a change of label is not determined
here. Proved. -/
theorem pairIso (γ : GalMod D) :
    (∀ π ∈ piKSolMod D, γ * π * γ⁻¹ ∈ piKSolMod D) ∧
    Set.BijOn γ (MInfKappa D) (MInfKappa D) ∧
    ∀ (π : GalMod D) (f : LbarC D), γ (π f) = (γ * π * γ⁻¹) (γ f) := by
  refine ⟨fun π hπ => (piKSolMod_normal D).conj_mem π hπ γ, ⟨fun f hf => apply_mem_MInfKappa D γ hf,
    fun f _ f' _ h => γ.injective h, fun f hf => ⟨γ.symm f, apply_mem_MInfKappa D γ⁻¹ hf, ?_⟩⟩,
    fun π f => ?_⟩
  · exact γ.apply_symm_apply f
  · simp [AlgEquiv.mul_apply]

end Iut.Multiradial.Kappa.Genuine
