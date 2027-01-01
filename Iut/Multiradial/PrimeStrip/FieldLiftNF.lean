/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.PFixedField
import Iut.Multiradial.PrimeStrip.QbarExtension
import Iut.Multiradial.PrimeStrip.QbarContinuity
import Iut.Multiradial.PrimeStrip.PiToGGood

/-!
# `FieldLift` from the NF-portion `\bar{ℚ}` ([AbsTopIII] Cor 1.10 (h), continuous extension)

`FieldLift D v` (`PFixedField.lean`; [AbsTopIII] Cor 1.10 (h) at `v`) asks for a continuous field
automorphism of `\bar{ℚ}_p` compatible with each `σ ∈ Aut(Π_v)`. [AbsTopIII] Cor 1.10 (h)
(`Topics in Absolute Anabelian Geometry III.txt` l.2512–2530) obtains it in two steps: the
reconstruction of the field `\bar{k}_{NF}` (here `\bar{ℚ}`, the algebraic closure of `ℚ` in
`\bar{ℚ}_p`) of Thm 1.9 (e) together with its topology, and the *continuous extension* from
`\bar{k}_{NF}` to `\bar{k}`. This file proves the second step:

* `FieldLiftNFOf π` (for a topological group `P` with `π : P →* G_L`) and `FieldLiftNF D v`
  (`π = piToG D v`): every `σ ∈ Aut(Π_v)` is compatible with a **continuous** field automorphism
  `τ₀` of `\bar{ℚ} ⊆ \bar{ℚ}_p` (for `g ∈ Π_v`, `x ∈ \bar{ℚ}`: `τ₀(g · x) = σ(g) · τ₀(x)`);
* **`fieldLift_of_fieldLiftNF`**: `FieldLiftNF D v → FieldLift D v` (extension of `τ₀` by
  `exists_continuous_extension`; the compatibility extends from the dense `\bar{ℚ}`, `dense_qbar`,
  since `Π_v` acts on `\bar{ℚ}_p` by continuous automorphisms), and the converse
  `fieldLiftNF_of_fieldLift` (restriction), so **`fieldLift_iff_fieldLiftNF`**;
* `pFixedLift_of_fieldLiftNF` (all `v ∈ V^non`) and `tauLift_of_fieldLiftNF` (`v ∉ V^bad`);
* **`V^good` and `V^bad`**: `FieldLiftEt D v` is the statement for the profinite `π₁(X̲_v)` (with
  `piToGX`). At `v ∉ V^bad` it is `FieldLiftNF D v` (`fieldLiftNF_iff_fieldLiftEt`); at
  `v ∈ V^bad`, where `Π_v = π₁^{tp}(X̲_v)` is tempered, it implies `FieldLiftNF D v` once the
  automorphisms of `π₁^{tp}(X̲_v)` extend to `π₁(X̲_v)` along `Orbicurve.tempToEtale`
  (`TempAutExtends`; `fieldLiftNF_of_fieldLiftEt_bad`, `FieldLiftNFOf.comp`). Hence
  `pFixedLift_of_fieldLiftEt`, `tauLift_of_fieldLiftEt`.

* **Continuity is automatic** (`fieldLiftNFOf_of_fieldLiftAlgOf`, from
  `PrimeStrip/QbarContinuity.lean`): for `π : P ↠ G_L` surjective and `L / ℚ_p` finite, the
  statement `FieldLiftAlgOf π` without the continuity of `τ₀` suffices. Hence
  `fieldLiftEt_iff_fieldLiftEtAlg` (`π₁(X̲_v) ↠ G_v` by `piToGX_surjective`).

**What remains** (TODO(MR9)/(MR21)): `FieldLiftEtAlg D v`, i.e. the local [AbsTopIII] Thm 1.9 (e)
for the profinite `π₁(X̲_v)` (`\bar{ℚ}` with its field structure, functorially in `Aut(π₁(X̲_v))`:
the bridge `π₁(X̲_v) ↔ arithmeticExt` over `K_v`, then the local `RecTripleIso` on NF-stages,
MR9 R8b step 3; the continuity of Cor 1.10 (h) is no longer needed); at `V^bad` also
`TempAutExtends (Xv D v)` (the comparison `tempToEtale` as the profinite completion;
tempered-fundamental-groups). See `Plans/MR9Plan.md`, "Wave 3" and "Wave 3b".
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open NumberField Iut.Frobenioid

/-! ### The statement for a topological group over `G_L` -/

section Generic

variable {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-- **`\bar{ℚ}` with its topology, functorially in `Aut(P)`**, for a topological group `P` acting on
`\bar{ℚ}_p` through `π : P →* G_L`: every automorphism `σ` of `P` is compatible with a continuous
field automorphism `τ₀` of `\bar{ℚ} ⊆ \bar{ℚ}_p`: if `y = π(g) · x` then `τ₀ y = π(σ g) · τ₀ x`. -/
def FieldLiftNFOf {P : Type*} [Group P] [TopologicalSpace P] (π : P →* PAdicGalois.GK p L) :
    Prop :=
  ∀ σ : P ≃ₜ* P, ∃ τ₀ : qbar p ≃+* qbar p, Continuous τ₀ ∧
    ∀ (g : P) (x y : qbar p), (y : PadicAlgCl p) = π g (x : PadicAlgCl p) →
      (τ₀ y : PadicAlgCl p) = π (σ g) (τ₀ x : PadicAlgCl p)

/-- `FieldLiftNFOf` passes along a homomorphism `f : P →* Q` through which every automorphism of
`P` extends to `Q` (e.g. the tempered `Π^{tp}` and its profinite completion). -/
theorem FieldLiftNFOf.comp {P Q : Type*} [Group P] [TopologicalSpace P] [Group Q]
    [TopologicalSpace Q] {π : Q →* PAdicGalois.GK p L} (h : FieldLiftNFOf π) (f : P →* Q)
    (hf : ∀ σ : P ≃ₜ* P, ∃ σ' : Q ≃ₜ* Q, ∀ g, f (σ g) = σ' (f g)) :
    FieldLiftNFOf (π.comp f) := by
  intro σ
  obtain ⟨σ', hσ'⟩ := hf σ
  obtain ⟨τ₀, hc, hτ⟩ := h σ'
  refine ⟨τ₀, hc, fun g x y hy => ?_⟩
  simp only [MonoidHom.comp_apply, hσ'] at hy ⊢
  exact hτ (f g) x y hy

/-- **`FieldLiftNFOf` without continuity** (the field part of [AbsTopIII] Thm 1.9 (e)): every
automorphism `σ` of `P` is compatible with a field automorphism `τ₀` of `\bar{ℚ} ⊆ \bar{ℚ}_p`. -/
def FieldLiftAlgOf {P : Type*} [Group P] [TopologicalSpace P] (π : P →* PAdicGalois.GK p L) :
    Prop :=
  ∀ σ : P ≃ₜ* P, ∃ τ₀ : qbar p ≃+* qbar p,
    ∀ (g : P) (x y : qbar p), (y : PadicAlgCl p) = π g (x : PadicAlgCl p) →
      (τ₀ y : PadicAlgCl p) = π (σ g) (τ₀ x : PadicAlgCl p)

theorem FieldLiftNFOf.fieldLiftAlgOf {P : Type*} [Group P] [TopologicalSpace P]
    {π : P →* PAdicGalois.GK p L} (h : FieldLiftNFOf π) : FieldLiftAlgOf π := fun σ =>
  let ⟨τ₀, _, hτ⟩ := h σ
  ⟨τ₀, hτ⟩

/-- **Continuity is automatic** ([AbsTopIII] Cor 1.10 (h)): for `π : P ↠ G_L` surjective and
`L / ℚ_p` finite, a field automorphism of `\bar{ℚ}` compatible with `σ ∈ Aut(P)` preserves
`\bar{ℚ}^{G_L}` (`preserves_fixed_of_compat`), hence is continuous
(`continuous_of_preserves_fixed`: F. K. Schmidt's theorem for the henselian discrete valuation
ring of `\bar{ℚ}^{G_L} = \bar{ℚ} ∩ L`). -/
theorem fieldLiftNFOf_of_fieldLiftAlgOf [FiniteDimensional ℚ_[p] L] {P : Type*} [Group P]
    [TopologicalSpace P] {π : P →* PAdicGalois.GK p L} (hπ : Function.Surjective π)
    (h : FieldLiftAlgOf π) : FieldLiftNFOf π := by
  intro σ
  obtain ⟨τ₀, hτ⟩ := h σ
  obtain ⟨h₁, h₂⟩ := preserves_fixed_of_compat π hπ σ (EquivLike.surjective σ) τ₀ hτ
  exact ⟨τ₀, continuous_of_preserves_fixed τ₀ h₁ h₂, hτ⟩

theorem fieldLiftNFOf_iff_fieldLiftAlgOf [FiniteDimensional ℚ_[p] L] {P : Type*} [Group P]
    [TopologicalSpace P] {π : P →* PAdicGalois.GK p L} (hπ : Function.Surjective π) :
    FieldLiftNFOf π ↔ FieldLiftAlgOf π :=
  ⟨FieldLiftNFOf.fieldLiftAlgOf, fieldLiftNFOf_of_fieldLiftAlgOf hπ⟩

end Generic

/-! ### At `v` -/

section Field

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **The field `\bar{ℚ}` with its topology is reconstructed from `Π_v`** ([AbsTopIII] Thm 1.9 (e)
with the continuity of Cor 1.10 (h), at `v`): every automorphism `σ` of `Π_v` is compatible with
a continuous field automorphism `τ₀` of `\bar{ℚ} ⊆ \bar{ℚ}_p`: if `y = g · x` (`g ∈ Π_v` acting
through `Π_v → G_v`) then `τ₀ y = σ(g) · τ₀ x`. Equivalent to `FieldLift D v`
(`fieldLift_iff_fieldLiftNF`). -/
def FieldLiftNF : Prop := FieldLiftNFOf (piToG D v)

/-- **[AbsTopIII] Cor 1.10 (h), continuous extension**: a continuous automorphism of `\bar{ℚ}`
compatible with `σ ∈ Aut(Π_v)` extends to a continuous automorphism of `\bar{ℚ}_p` compatible
with `σ`. -/
theorem fieldLift_of_fieldLiftNF (h : FieldLiftNF D v) : FieldLift D v := by
  intro σ
  obtain ⟨τ₀, hτ₀c, hτ₀⟩ := h σ
  obtain ⟨τ, hτc, hτ⟩ := exists_continuous_extension τ₀ hτ₀c
  refine ⟨τ, hτc, fun g => ?_⟩
  have h1 : Continuous fun x => τ (piToG D v g x) := hτc.comp (continuous_algEquiv _)
  have h2 : Continuous fun x => piToG D v (σ g) (τ x) := (continuous_algEquiv _).comp hτc
  refine congrFun (Continuous.ext_on dense_qbar h1 h2 fun x hx => ?_)
  let y : qbar (pv D v) := ⟨piToG D v g x, mem_qbar_map (piToG D v g).toRingEquiv hx⟩
  change τ ((y : qbar (pv D v)) : PadicAlgCl (pv D v)) =
    piToG D v (σ g) (τ ((⟨x, hx⟩ : qbar (pv D v)) : PadicAlgCl (pv D v)))
  rw [hτ, hτ]
  exact hτ₀ g ⟨x, hx⟩ y rfl

/-- The restriction of a field automorphism of `\bar{ℚ}_p` to `\bar{ℚ}`. -/
def qbarRestrict {p : ℕ} [Fact p.Prime] (τ : PadicAlgCl p ≃+* PadicAlgCl p) :
    qbar p ≃+* qbar p where
  toFun x := ⟨τ (x : PadicAlgCl p), mem_qbar_map τ x.2⟩
  invFun x := ⟨τ.symm (x : PadicAlgCl p), mem_qbar_map τ.symm x.2⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply (x : PadicAlgCl p))
  right_inv x := Subtype.ext (τ.apply_symm_apply (x : PadicAlgCl p))
  map_mul' x y := Subtype.ext (map_mul τ (x : PadicAlgCl p) y)
  map_add' x y := Subtype.ext (map_add τ (x : PadicAlgCl p) y)

/-- `FieldLift D v` restricts to `\bar{ℚ}`. -/
theorem fieldLiftNF_of_fieldLift (h : FieldLift D v) : FieldLiftNF D v := by
  intro σ
  obtain ⟨τ, hτc, hτ⟩ := h σ
  refine ⟨qbarRestrict τ, ?_, fun g x y hy => ?_⟩
  · exact (hτc.comp continuous_subtype_val).subtype_mk _
  · change τ (y : PadicAlgCl (pv D v)) = piToG D v (σ g) (τ x)
    rw [hy]
    exact hτ g x

/-- **`FieldLift` is the reconstruction of `\bar{ℚ}` with its topology** ([AbsTopIII]
Cor 1.10 (h)): `FieldLift D v ↔ FieldLiftNF D v`. -/
theorem fieldLift_iff_fieldLiftNF : FieldLift D v ↔ FieldLiftNF D v :=
  ⟨fieldLiftNF_of_fieldLift D v, fieldLift_of_fieldLiftNF D v⟩

/-- The `p`-fixing lifts of MR21 (`PFixedLift`) from `FieldLiftNF`. -/
theorem pFixedLift_of_fieldLiftNF (h : FieldLiftNF D v) : PFixedLift D v :=
  pFixedLift_of_fieldLift D v (fieldLift_of_fieldLiftNF D v h)

/-- At `v ∉ V^bad`, `FieldLiftNF` gives the splitting input `TauLift`. -/
theorem tauLift_of_fieldLiftNF (hv : v ∉ D.VBad) (h : FieldLiftNF D v) : TauLift D v :=
  tauLift_of_fieldLift D v hv (fieldLift_of_fieldLiftNF D v h)

/-! ### `V^good` and `V^bad`: the profinite statement -/

/-- **The profinite statement at `v`**: `FieldLiftNFOf` for the profinite étale fundamental group
`π₁(X̲_v)` with `π₁(X̲_v) → G_v` (`piToGX`). At `v ∉ V^bad` this is `FieldLiftNF D v`
(`fieldLiftNF_iff_fieldLiftEt`); at `v ∈ V^bad` it implies it, given `TempAutExtends`
(`fieldLiftNF_of_fieldLiftEt_bad`). -/
def FieldLiftEt : Prop :=
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  FieldLiftNFOf (piToGX (Xv D v) (pv D v))

/-- **Automorphisms of the tempered `π₁^{tp}(X)` extend to the étale `π₁(X)`** along the comparison
`Orbicurve.tempToEtale` (mathematically, `π₁(X)` is the profinite completion of `π₁^{tp}(X)`).
Since WP-TAE proved from the density of `tempToEtale` and the named statement
`Orbicurve.TempFinIndexOpen` ([AbsTopI] §4; `MonoTheta.tempAutExtends_Xv` at `X̲_v`, in
`MonoTheta/TempAutExtendsV.lean`). -/
def TempAutExtends {k : Type} [Field k] (X : Anabelian.Orbicurve k) : Prop :=
  ∀ σ : X.temperedPi1 ≃ₜ* X.temperedPi1, ∃ σ' : X.genuinePi1 ≃ₜ* X.genuinePi1,
    ∀ g, X.tempToEtale (σ g) = σ' (X.tempToEtale g)

/-- At `v ∉ V^bad` (`Π_v` profinite), `FieldLiftNF D v` is the profinite statement. -/
theorem fieldLiftNF_iff_fieldLiftEt (hv : v ∉ D.VBad) : FieldLiftNF D v ↔ FieldLiftEt D v := by
  unfold FieldLiftNF FieldLiftEt piToG Piv piData
  rw [if_neg hv]
  exact Iff.rfl

/-- **At `v ∈ V^bad` (`Π_v` tempered)**, `FieldLiftNF D v` follows from the profinite statement
for `π₁(X̲_v)` and the extension of automorphisms from `Π_v = π₁^{tp}(X̲_v)` to `π₁(X̲_v)`. -/
theorem fieldLiftNF_of_fieldLiftEt_bad (hv : v ∈ D.VBad) (hext : TempAutExtends (Xv D v))
    (h : FieldLiftEt D v) : FieldLiftNF D v := by
  unfold FieldLiftNF piToG Piv piData
  rw [if_pos hv]
  exact FieldLiftNFOf.comp h _ hext

/-- **`PFixedLift` at every `v ∈ V^non` from the profinite statement** (with `TempAutExtends` at
`V^bad`). -/
theorem pFixedLift_of_fieldLiftEt (hext : v ∈ D.VBad → TempAutExtends (Xv D v))
    (h : FieldLiftEt D v) : PFixedLift D v := by
  refine pFixedLift_of_fieldLiftNF D v ?_
  by_cases hv : v ∈ D.VBad
  · exact fieldLiftNF_of_fieldLiftEt_bad D v hv (hext hv) h
  · exact (fieldLiftNF_iff_fieldLiftEt D v hv).2 h

/-- **`TauLift` at `v ∉ V^bad` from the profinite statement.** -/
theorem tauLift_of_fieldLiftEt (hv : v ∉ D.VBad) (h : FieldLiftEt D v) : TauLift D v :=
  tauLift_of_fieldLiftNF D v hv ((fieldLiftNF_iff_fieldLiftEt D v hv).2 h)

/-! ### Continuity is automatic: the field statement `FieldLiftEtAlg` -/

/-- **The field statement at `v`** (the local [AbsTopIII] Thm 1.9 (e) for `π₁(X̲_v)`, without
continuity): every automorphism of `π₁(X̲_v)` is compatible with a field automorphism of
`\bar{ℚ}`. Equivalent to the profinite statement with continuity
(`fieldLiftEt_iff_fieldLiftEtAlg`). -/
def FieldLiftEtAlg : Prop :=
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  FieldLiftAlgOf (piToGX (Xv D v) (pv D v))

/-- **The profinite statement is the field statement** ([AbsTopIII] Cor 1.10 (h): the continuity
of the reconstructed automorphism of `\bar{ℚ}` is automatic, since `π₁(X̲_v) → G_v` is surjective,
`piToGX_surjective`, and `K_v / ℚ_p` is finite). -/
theorem fieldLiftEt_iff_fieldLiftEtAlg : FieldLiftEt D v ↔ FieldLiftEtAlg D v := by
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  haveI : FiniteDimensional ℚ_[pv D v] (Kv D v) :=
    LocalConstruct.finite_padicAlgebra (p := pv D v) rfl
  haveI : FiniteDimensional ℚ_[pv D v] (Lfield (pv D v) (Kv D v)) :=
    LinearEquiv.finiteDimensional (eL (pv D v) (Kv D v)).toLinearEquiv
  exact fieldLiftNFOf_iff_fieldLiftAlgOf (piToGX_surjective (Xv D v) (pv D v))

end Field

end PrimeStrip

end Multiradial

end Iut
