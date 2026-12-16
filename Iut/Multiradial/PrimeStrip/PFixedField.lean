/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.VdashRes

/-!
# The `p`-fixing lifts of MR21 from the field structure on `\bar{ℚ}_p` ([AbsTopIII] Cor 1.10 (h))

MR21's named input `PFixedLift D v` (`VdashRes.lean`: every automorphism `σ` of `Π_v` has a
`σ`-equivariant `ord`-preserving lift to `\bar{ℚ}_p^×` fixing `p`) is, in IUT I, Example 3.3
(iii)(e), a consequence of the reconstruction of the *field* `\bar{k}` from `Π_v`: [AbsTopIII]
Cor 1.10 (h) (`Topics in Absolute Anabelian Geometry III.txt` l.2512–2530; `k` an MLF, `X` of
strictly Belyi type) reconstructs the additive structure on `\bar{k}^× ∪ {0}` as the continuous
extension of the Uchida field structure on `\bar{k}_{NF}^× ∪ {0}` of Thm 1.9 (e), functorially in
`Π_X`; [AbsTopIII] Prop 3.2 (iii) (l.4096–4106) is the resulting statement for MLF-Galois pairs.
Here:

* `FieldLift D v`: every automorphism `σ` of `Π_v` is compatible with a **continuous field
  automorphism** `τ` of `\bar{ℚ}_p` (`τ(g · x) = σ(g) · τ(x)`), i.e. the output of [AbsTopIII]
  Cor 1.10 (h) at `v`;
* `algebraMap_ringEquiv_of_continuous`, `norm_ringEquiv_of_continuous`: a continuous field
  automorphism of `\bar{ℚ}_p` is `ℚ_p`-linear (it fixes the dense subfield `ℚ`), hence preserves
  the (spectral) norm;
* `unitsLift τ`: the induced automorphism of `\bar{ℚ}_p^×`; it fixes `p` (`unitsLift_pMul`) and
  preserves `ord` (`ordPi_unitsLift`);
* **`pFixedLift_of_fieldLift`**: `FieldLift D v` implies MR21's input, and so does
  `tauLift_of_fieldLift` for the splitting input at `v ∉ V^bad`.

**What remains** for MR21's input (TODO(MR9)/(MR21)): `FieldLift D v` itself, i.e. the local
functoriality of MR9's `recFunctionField` along `Aut(Π_v)` (local `RecTripleIso`, MR9 R8b step 3)
and its continuous extension from `\bar{k}_{NF}` to `\bar{k}`. The input on the anabelian side is
the local Belyi cuspidalisation (`Reconstruction/Cusp/BelyiSpecPadic.lean`) and its consequence
for decomposition groups (`Reconstruction/Thm19/DecompIsoPadic.lean`; at the NF-points of a base
changed curve of strictly Belyi type without a Galois Belyi premise since wave 3,
`map_mem_ptDecomps_padic_numberField`); the bridge from `Π_v = π₁(X̲_v)` (an orbicurve, `Xv D v`) to
curves-jacobian's `arithmeticExt` of a `HypCurve` over `K_v` is also missing. At `V^bad`,
the splitting input is not implied by the field structure (étale theta function, IUT I Ex 3.2
(vi)(f)).
`FieldLift` is not used as a hypothesis anywhere else. Wave 3: `FieldLift D v` is equivalent to
`FieldLiftNF D v` (the same statement for continuous automorphisms of `\bar{ℚ} ⊆ \bar{ℚ}_p`;
`PrimeStrip/FieldLiftNF.lean`, continuous extension of [AbsTopIII] Cor 1.10 (h)).
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open NumberField Iut.Frobenioid

/-! ### Continuous field automorphisms of `\bar{ℚ}_p` -/

section PadicAlgCl

variable {p : ℕ} [Fact p.Prime]

/-- A continuous field automorphism of `\bar{ℚ}_p` fixes `ℚ_p` (it fixes the dense subfield
`ℚ`). -/
lemma algebraMap_ringEquiv_of_continuous (τ : PadicAlgCl p ≃+* PadicAlgCl p) (hτ : Continuous τ)
    (x : ℚ_[p]) : τ (algebraMap ℚ_[p] (PadicAlgCl p) x) = algebraMap ℚ_[p] (PadicAlgCl p) x := by
  have hc : Continuous (algebraMap ℚ_[p] (PadicAlgCl p)) :=
    (algebraMap_isometry ℚ_[p] (PadicAlgCl p)).continuous
  refine congrFun ((Padic.denseRange_ratCast p).equalizer (hτ.comp hc) hc ?_) x
  funext q
  simp

/-- A continuous field automorphism of `\bar{ℚ}_p`, as a `ℚ_p`-algebra automorphism. -/
def algEquivOfContinuous (τ : PadicAlgCl p ≃+* PadicAlgCl p) (hτ : Continuous τ) :
    PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p :=
  AlgEquiv.ofRingEquiv (f := τ) (algebraMap_ringEquiv_of_continuous τ hτ)

/-- **A continuous field automorphism of `\bar{ℚ}_p` preserves the norm** (it is `ℚ_p`-linear, and
the norm of `\bar{ℚ}_p` is the spectral norm). -/
lemma norm_ringEquiv_of_continuous (τ : PadicAlgCl p ≃+* PadicAlgCl p) (hτ : Continuous τ)
    (y : PadicAlgCl p) : ‖τ y‖ = ‖y‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv (algEquivOfContinuous τ hτ) y).symm

/-- The automorphism of `\bar{ℚ}_p^×` (written additively) induced by a field automorphism. -/
def unitsLift (τ : PadicAlgCl p ≃+* PadicAlgCl p) : PAdicGalois.Mul p ≃+ PAdicGalois.Mul p :=
  MulEquiv.toAdditive (Units.mapEquiv τ.toMulEquiv)

@[simp] lemma val_unitsLift (τ : PadicAlgCl p ≃+* PadicAlgCl p) (m : PAdicGalois.Mul p) :
    ((Additive.toMul (unitsLift τ m) : (PadicAlgCl p)ˣ) : PadicAlgCl p) =
      τ (Additive.toMul m : (PadicAlgCl p)ˣ) := rfl

lemma ord_unitsLift (τ : PadicAlgCl p ≃+* PadicAlgCl p) (hτ : Continuous τ)
    (m : PAdicGalois.Mul p) : PAdicGalois.ord p (unitsLift τ m) = PAdicGalois.ord p m := by
  change -Real.logb p ‖τ (Additive.toMul m : (PadicAlgCl p)ˣ)‖ =
    -Real.logb p ‖((Additive.toMul m : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖
  rw [norm_ringEquiv_of_continuous τ hτ]

end PadicAlgCl

/-! ### The `p`-fixing lifts from `FieldLift` -/

section Field

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **The field structure on `\bar{ℚ}_p` is reconstructed from `Π_v`** ([AbsTopIII] Cor 1.10 (h),
`Topics in Absolute Anabelian Geometry III.txt` l.2512–2530, Prop 3.2 (iii), l.4096–4106; for
`X̲_v` of strictly Belyi type): every automorphism `σ` of the topological group `Π_v` is
compatible with a continuous field automorphism `τ` of `\bar{ℚ}_p`,
`τ(g · x) = σ(g) · τ(x)` for `g ∈ Π_v` acting through `Π_v → G_v`. Not used as a hypothesis
outside this file (see the module docstring for what it needs). -/
def FieldLift : Prop :=
  ∀ σ : (Piv D v).carrier ≃ₜ* (Piv D v).carrier,
    ∃ τ : PadicAlgCl (pv D v) ≃+* PadicAlgCl (pv D v), Continuous τ ∧
      ∀ (g : (Piv D v).carrier) (x : PadicAlgCl (pv D v)),
        τ (piToG D v g x) = piToG D v (σ g) (τ x)

/-- A field automorphism fixes `p ∈ \bar{ℚ}_p^×`. -/
lemma unitsLift_pMul (τ : PadicAlgCl (pv D v) ≃+* PadicAlgCl (pv D v)) :
    unitsLift τ (pMul D v) = pMul D v := by
  apply Additive.toMul.injective
  apply Units.ext
  change τ (algebraMap ℚ_[pv D v] (PadicAlgCl (pv D v)) (pv D v)) =
    algebraMap ℚ_[pv D v] (PadicAlgCl (pv D v)) (pv D v)
  rw [map_natCast, map_natCast]

/-- **[AbsTopIII] Prop 3.2 (iii) gives the `p`-fixing lifts**: if every automorphism of `Π_v` is
compatible with a continuous field automorphism `τ` of `\bar{ℚ}_p` (`FieldLift`, [AbsTopIII]
Cor 1.10 (h)), then `τ` restricted to `\bar{ℚ}_p^×` is a `σ`-equivariant `ord`-preserving lift
fixing `p`. -/
theorem pFixedLift_of_fieldLift (h : FieldLift D v) : PFixedLift D v := by
  intro σ
  obtain ⟨τ, hτc, hτ⟩ := h σ
  refine ⟨unitsLift τ, fun g m => ?_, fun m => ord_unitsLift τ hτc m, unitsLift_pMul D v τ⟩
  apply Additive.toMul.injective
  apply Units.ext
  exact hτ g _

/-- At `v ∉ V^bad`, `FieldLift` gives the splitting input (through the `p`-fixing lifts). -/
theorem tauLift_of_fieldLift (hv : v ∉ D.VBad) (h : FieldLift D v) : TauLift D v :=
  tauLift_of_pFixedLift D v hv (pFixedLift_of_fieldLift D v h)

end Field

end PrimeStrip

end Multiradial

end Iut
