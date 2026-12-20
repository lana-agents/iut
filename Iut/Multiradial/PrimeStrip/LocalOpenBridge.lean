/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.LocalArithBridge
import Iut.Reconstruction.Thm19.LocalBcExt

/-!
# The field statement at `v`, step (a) continued: from `π₁(E_v ∖ {O})` to `Π_v = π₁(X̲_v)`

Step (a) of the MR9 "Wave 3" plan (`Plans/MR9Plan.md`) passes from the genuine `π₁` of the
once-punctured elliptic curve `X_v = E_v ∖ {O}` (`LocalArithBridge.lean`, where it is identified
with curves-jacobian's `arithmeticExt` over `K_v`) to the open subgroup `Π_v = π₁(X̲_v)` of the
level-`ℓ` cover `X̲_v = Xv D v` of type `(1, ℓ-tors)`.

* **The open embedding** `piToOnce X : π₁(X) → π₁(E ∖ {O})` for a model orbicurve
  `X = (E, ℓ, M, false)` with `ℓ > 0` and `M ⊆ E[ℓ]` (the map induced by the cover
  `X → E ∖ {O}`; iut's `Genuine.pi1MapC`): **`isOpenEmbedding_piToOnce`**, and it is compatible with
  the restriction to the constants, **`piConstX_piToOnce`** and **`piToGX_piToOnce`**. These hold
  for `X̲_v` (`piToOnce_cond_Xv`: `ℓ` is prime, `M ⊆ E[ℓ]` and no `±`, from `XKu_type`).
* **The transfer** (no new input): `AutExtendsOnce X` (a definition: every `Δ`-preserving
  automorphism of `π₁(X)` extends along `piToOnce` to a `Δ`-preserving automorphism of
  `π₁(E ∖ {O})`) and **`fieldLiftAlgOf_of_autExtendsOnce`**: the automorphisms of `π₁(X)` preserve
  `Δ`, they extend (`AutExtendsOnce X`), and the `Δ`-preserving automorphisms of the Galois model of
  `E ∖ {O}` have the conjugation property on `\bar{ℚ}` (`AutNFConj E`), then `FieldLiftAlgOf` for
  `piToGX X`.
* **At `v`**: three named inputs (all in `scripts/debts.txt`):
  - `DeltaCharacteristicEt D v`: the automorphisms of the profinite `π₁(X̲_v)` preserve `Δ`
    ([AbsAnab] Lemma 1.3.8). At `v ∉ V^bad` it follows from MR13's debt `DeltaCharacteristic D v`
    (`deltaCharacteristicEt_of_deltaCharacteristic`). At `v ∈ V^bad`, `DeltaCharacteristic` is a
    statement about the tempered `Π_v`, so the profinite `DeltaCharacteristicEt` is a separate input
    there.
  - `PivAutExtends D v := AutExtendsOnce (Xv D v)`: the local form of `HodgeTheater/ExtendAut.lean`
    (`exists_extend`, with `piCmod_selfComm` over number fields). Mathematically: `C_v = X_v/{±1}`
    is the `K_v`-core of `X̲_v` ([CanLift] Prop 2.7), and `π₁(C_v)` is self-commensurating over
    `G_v` ([AbsTopII] Cor 3.3 (i), from the rel-isom-DGC over `K_v`), so `α` extends to `π₁(C_v)`.
    The extension preserves `π₁(X_v) = π₁(X̲_v) · Δ_{X_v}`, because `Δ_{X_v}` is the unique
    torsion-free subgroup of index `2` of `Δ_{C_v} ≅ ℤ/2 * ℤ/2 * ℤ/2`.
  - `LocalNFConjAt D v` (the debt `LocalNFConj` at `K_v`, `E_K`): the local [AbsTopIII] Thm 1.9 (e)
    for `X_v = E_v ∖ {O}` in its `\bar{ℚ}`-form (`NFConj`), i.e. step (c) (the local form of
    `exists_conj_of_aut`).

  **`fieldLiftEtAlg_of_localNFConj`**: these three inputs give `FieldLiftEtAlg D v`.
  `fieldLiftEtAlg_of_localNFConj_good` is the case `v ∉ V^bad`, with `DeltaCharacteristic D v`.

* **`exists_openEmbedding_piv_bcExt`**: with `Thm19/LocalBcExt.lean` (iut's `localize` is
  curves-jacobian's `bcExt`), `Π_v` is an open subgroup of `Π_U` of `hypCurveXK K_v E_K` (on which
  the NF-points `ptDecompsNF` are stated), with `Δ_v` the preimage of `ker pr`.

**Not done here:** the second half of step (b) (NF-points to NF-points) and step (c) (`LocalNFConj`
itself). The first half of step (b) now lives in `PrimeStrip/LocalNFPoints.lean`.
`PivAutExtends` and `DeltaCharacteristicEt` are open inputs. No debt is discharged.
-/

open CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp Belyi Belyi.Anabelian
  Pi1.Orbifold AffOrbicurve Topology KummerTheory KummerTheory.Curve Iut.Anabelian
  Iut.Reconstruction Iut.Reconstruction.Thm19 Iut.Reconstruction.HemiGenuine

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

attribute [local instance low] Classical.propDecidable

/-! ### The open embedding `π₁(X) ↪ π₁(E ∖ {O})` -/

section Cover

variable {k : Type} [Field k] [CharZero k] (X : Orbicurve k)

/-- **`π₁(X) → π₁(E ∖ {O})`** for a model orbicurve `X = (E, ℓ, M, ±)`: the map induced by the
cover `X → E ∖ {O}` (iut's `Genuine.pi1MapC`; an open embedding when `ℓ > 0`, `M ⊆ E[ℓ]` and there
is no `±`, `isOpenEmbedding_piToOnce`). -/
def piToOnce : X.genuinePi1 →* (Orbicurve.oncePunctured X.E).genuinePi1 :=
  Anabelian.Genuine.pi1MapC X.E (ℓ := X.level) (ℓ' := 1) (M := X.M) (M' := ⊥) (pm := X.pm)
    (pm' := false)

variable {X}

omit [CharZero k] in
/-- `[ℓ](M) = 0` for `M ⊆ E[ℓ]`. -/
lemma nsmul_mem_bot_of_le_torsion (hM : X.M ≤ X.torsion) :
    ∀ P ∈ X.M, X.level • P ∈ (⊥ : AddSubgroup X.E.toAffine.Point) := fun _ hP =>
  (AddSubgroup.mem_bot).2 (AddSubgroup.torsionBy.nsmul_iff.1 (hM hP))

/-- The condition under which `pi1MapC` is the map induced by the inclusion of Galois groups. -/
lemma piToOnce_cond (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion) (hpm : X.pm = false) :
    Anabelian.Genuine.Hgp X.E X.level X.M X.pm ≤ Anabelian.Genuine.Hgp X.E 1 ⊥ false ∧
      Anabelian.Genuine.SgenC X.E X.level X.M ⊆ Anabelian.Genuine.SgenC X.E 1 ⊥ := by
  refine ⟨Anabelian.Genuine.Hgp_le X.E (Anabelian.Genuine.compatible_divSys_of_charZero X.E)
    hℓ (mul_one _) (nsmul_mem_bot_of_le_torsion hM) (fun h => absurd (hpm.symm.trans h)
      Bool.false_ne_true), ?_⟩
  rw [Anabelian.Genuine.SgenC_of_charZero, Anabelian.Genuine.SgenC_of_charZero,
    Anabelian.Genuine.Sgen_eq_S0, Anabelian.Genuine.Sgen_eq_S0]

omit [CharZero k] in
/-- **`π₁(X) ↪ π₁(E ∖ {O})` is an open embedding.** -/
theorem isOpenEmbedding_piToOnce (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion)
    (hpm : X.pm = false) : IsOpenEmbedding (piToOnce X) :=
  Anabelian.Genuine.isOpenEmbedding_pi1MapC X.E hℓ (mul_one _) (nsmul_mem_bot_of_le_torsion hM)
    (fun h => absurd (hpm.symm.trans h) Bool.false_ne_true)

/-- **`piToOnce` is compatible with the restriction to the constants**: `k̄` is the same field for
`X` and `E ∖ {O}` (it only depends on `E`), and `piConstX` is the restriction of the same
`resConst`. -/
theorem piConstX_piToOnce (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion) (hpm : X.pm = false)
    (x : X.genuinePi1) :
    piConstX (Orbicurve.oncePunctured X.E) (piToOnce X x) = piConstX X x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  unfold piToOnce Anabelian.Genuine.pi1MapC
  rw [dif_pos (piToOnce_cond hℓ hM hpm)]
  rfl

variable (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [Algebra.IsAlgebraic ℚ_[p] k]

/-- `ker piToGX = ker piConstX` (`galK` is an isomorphism). -/
lemma piToGX_eq_one_iff (Y : Orbicurve k) (g : Y.genuinePi1) :
    piToGX Y p g = 1 ↔ piConstX Y g = 1 :=
  (galK Y p).toMulEquiv.map_eq_one_iff

/-- **`piToOnce` lies over `G_K`**: `piToGX` of `E ∖ {O}` restricts to `piToGX` of `X`. -/
theorem piToGX_piToOnce (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion) (hpm : X.pm = false)
    (x : X.genuinePi1) :
    piToGX (Orbicurve.oncePunctured X.E) p (piToOnce X x) = piToGX X p x := by
  change galK (Orbicurve.oncePunctured X.E) p
      (piConstX (Orbicurve.oncePunctured X.E) (piToOnce X x)) = galK X p (piConstX X x)
  rw [piConstX_piToOnce hℓ hM hpm]
  rfl

end Cover

/-! ### The transfer along `π₁(X) ↪ π₁(E ∖ {O})` -/

section Transfer

variable {k : Type} [Field k] [CharZero k] (X : Orbicurve k)

/-- **Automorphisms of `π₁(X)` extend to `π₁(E ∖ {O})`**: every automorphism of `π₁(X)`
preserving `Δ = ker piConstX` extends along `piToOnce` to an automorphism of `π₁(E ∖ {O})`
preserving `Δ`. A definition; at `X = X̲_v` it is the named debt `PivAutExtends`. -/
def AutExtendsOnce : Prop :=
  ∀ α : X.genuinePi1 ≃ₜ* X.genuinePi1,
    (∀ g, piConstX X (α g) = 1 ↔ piConstX X g = 1) →
      ∃ β : (Orbicurve.oncePunctured X.E).genuinePi1 ≃ₜ* (Orbicurve.oncePunctured X.E).genuinePi1,
        (∀ g, β (piToOnce X g) = piToOnce X (α g)) ∧
          ∀ g, piConstX (Orbicurve.oncePunctured X.E) (β g) = 1 ↔
            piConstX (Orbicurve.oncePunctured X.E) g = 1

/-- **The conjugation property on `\bar{ℚ}` for all automorphisms of `E ∖ {O}`**: every
automorphism of the Galois model `Pi (curveGaloisData k (transcendental_xN E))` preserving the
geometric subgroup has the conjugation property on the algebraic numbers (`NFConj`). A definition,
not assumed anywhere for an arbitrary `E`: for a curve `E` not defined over a number field it need
not hold (the NF-portion of [AbsTopIII] Thm 1.9 is then not `\bar{ℚ}(X)`). The named debt is its
restriction `LocalNFConj` to curves defined over a number field, over finite extensions of `ℚ_p`. -/
def AutNFConj (E : WeierstrassCurve k) [E.IsElliptic] : Prop :=
  ∀ αX : Pi (curveGaloisData k (transcendental_xN E)) ≃ₜ*
      Pi (curveGaloisData k (transcendental_xN E)),
    (∀ q, piToGk (curveGaloisData k (transcendental_xN E)) (αX q) = 1 ↔
      piToGk (curveGaloisData k (transcendental_xN E)) q = 1) → NFConj E αX

/-- **The local [AbsTopIII] Thm 1.9 (e) for `E ∖ {O}`, `\bar{ℚ}`-form (named debt)**: for a finite
extension `k` of `ℚ_p` and an elliptic curve `E₀` over a number field `K₀ ⊆ k`, every automorphism
of the Galois model of `(E₀ ∖ {O})_k` preserving the geometric subgroup has the conjugation property
on the algebraic numbers (`AutNFConj (E₀.map (algebraMap K₀ k))`). At `k = K_v`, `E₀ = E_K` it is
step (c) of the plan (`fieldLiftEtAlg_of_localNFConj`). Over a number field `k` the analogous
statement (on all of `k̄ = \bar{ℚ}`) is `exists_conj_of_aut` (`Thm19/AutConj.lean`). -/
def LocalNFConj (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [Algebra ℚ_[p] k]
    [FiniteDimensional ℚ_[p] k] {K₀ : Type} [Field K₀] [NumberField K₀] [Algebra K₀ k]
    (E₀ : WeierstrassCurve K₀) [E₀.IsElliptic] : Prop :=
  AutNFConj (E₀.map (algebraMap K₀ k))

variable {X} (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [Algebra.IsAlgebraic ℚ_[p] k]

/-- **The transfer along `π₁(X) ↪ π₁(E ∖ {O})`**: if the automorphisms of `π₁(X)` preserve `Δ`
(`hΔ`), extend to `π₁(E ∖ {O})` (`AutExtendsOnce X`), and the local Thm 1.9 holds for `E ∖ {O}`
(`AutNFConj X.E`), then `FieldLiftAlgOf` holds for `piToGX X`. -/
theorem fieldLiftAlgOf_of_autExtendsOnce (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion)
    (hpm : X.pm = false)
    (hΔ : ∀ (α : X.genuinePi1 ≃ₜ* X.genuinePi1) (g : X.genuinePi1),
      piConstX X (α g) = 1 ↔ piConstX X g = 1)
    (hext : AutExtendsOnce X) (h : AutNFConj X.E) : FieldLiftAlgOf (piToGX X p) := by
  intro α
  obtain ⟨β, hβ, hβΔ⟩ := hext α (hΔ α)
  obtain ⟨τ₀, hτ₀⟩ := exists_qbar_compat_of_nfConj X.E p β hβΔ h
  refine ⟨τ₀, fun g x y hy => ?_⟩
  rw [← piToGX_piToOnce p hℓ hM hpm] at hy ⊢
  rw [← hβ]
  exact hτ₀ _ x y hy

end Transfer

/-! ### `π₁(X) ↪ Π_U` of curves-jacobian's base change `(E₀ ∖ {O})_k` -/

section BcExt

variable {k : Type} [Field k] [CharZero k] {K₀ : Type} [Field K₀] [NumberField K₀]
  [Algebra K₀ k] (E₀ : WeierstrassCurve K₀) [E₀.IsElliptic]
  (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω] [CharZero Ω]
  [IsSlimGk k Ω]

/-- **`π₁(E ∖ {O}) ≃ₜ* Π_U` of `(E₀ ∖ {O})_k`** for `E = (E₀)_k`, matching the geometric subgroups
(`piXArith`, then the `bcExt` comparison `exists_piEquiv_bc`). -/
theorem exists_piEquiv_once_bcExt (E : WeierstrassCurve k) [E.IsElliptic]
    (hE : E = E₀.map (algebraMap K₀ k)) :
    ∃ Ψ : (Orbicurve.oncePunctured E).genuinePi1 ≃ₜ*
        (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi,
      ∀ y, (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (Ψ y) = 1 ↔
          piConstX (Orbicurve.oncePunctured E) y = 1 := by
  subst hE
  obtain ⟨Φ, c, hΦ⟩ := exists_piEquiv_bc k E₀ Ω
  refine ⟨(piXArith (E₀.map (algebraMap K₀ k)) Ω).trans Φ, fun y => ?_⟩
  have h1 := hΦ (piXArith (E₀.map (algebraMap K₀ k)) Ω y)
  change projGk Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)
      (Φ (piXArith (E₀.map (algebraMap K₀ k)) Ω y)) = 1 ↔ _
  rw [h1, ← pr_piXArith_eq_one_iff (E₀.map (algebraMap K₀ k)) Ω]
  change _ ↔ projGk Ω (hypCurveE (E₀.map (algebraMap K₀ k)))
    (compl_XE_nonempty (E₀.map (algebraMap K₀ k)))
      (piXArith (E₀.map (algebraMap K₀ k)) Ω y) = 1
  rw [mul_inv_eq_one, mul_eq_left]

/-- **`π₁(E ∖ {O}) ≅ Π_U` of `(E₀ ∖ {O})_k`** for `E = (E₀)_k`, as an open embedding matching the
geometric subgroups (`exists_piEquiv_once_bcExt`). -/
theorem exists_openEmbedding_once_bcExt (E : WeierstrassCurve k) [E.IsElliptic]
    (hE : E = E₀.map (algebraMap K₀ k)) :
    ∃ Ψ : (Orbicurve.oncePunctured E).genuinePi1 →*
        (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi,
      IsOpenEmbedding Ψ ∧ ∀ y,
        (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (Ψ y) = 1 ↔
          piConstX (Orbicurve.oncePunctured E) y = 1 := by
  obtain ⟨Ψ, hΨ⟩ := exists_piEquiv_once_bcExt E₀ Ω E hE
  exact ⟨Ψ.toMulEquiv.toMonoidHom, Ψ.toHomeomorph.isOpenEmbedding, hΨ⟩

/-- **`π₁(X) ↪ Π_U` of `(E₀ ∖ {O})_k`**: for a model orbicurve `X` over `k` whose curve is the
base change of an elliptic curve `E₀` over a number field `K₀ ⊆ k`, the genuine `π₁(X)` is an open
subgroup of curves-jacobian's `Π_U` of `hypCurveXK k E₀ = (hypCurveX E₀).bcExt k`, and the
geometric subgroups correspond (`Δ_X = ker piConstX` is the preimage of `ker pr`). Composite of
`piToOnce` and `exists_openEmbedding_once_bcExt`. -/
theorem exists_openEmbedding_bcExt (X : Orbicurve k) (hE : X.E = E₀.map (algebraMap K₀ k))
    (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion) (hpm : X.pm = false) :
    ∃ j : X.genuinePi1 →* (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi,
      IsOpenEmbedding j ∧ ∀ x,
        (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (j x) = 1 ↔
          piConstX X x = 1 := by
  obtain ⟨Ψ, hΨ, hpr⟩ := exists_openEmbedding_once_bcExt E₀ Ω X.E hE
  refine ⟨Ψ.comp (piToOnce X), hΨ.comp (isOpenEmbedding_piToOnce hℓ hM hpm), fun x => ?_⟩
  exact (hpr _).trans (iff_of_eq (congrArg (· = 1) (piConstX_piToOnce hℓ hM hpm x)))

end BcExt

/-! ### At `v` -/

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- `X̲_v` satisfies the hypotheses of `piToOnce`: positive level `ℓ`, `M ⊆ E[ℓ]`, no `±`. -/
lemma piToOnce_cond_Xv :
    0 < (Xv D v).level ∧ (Xv D v).M ≤ (Xv D v).torsion ∧ (Xv D v).pm = false := by
  obtain ⟨hℓ, hlev, hpm, hM, -⟩ := D.orb.XKu_type
  refine ⟨?_, ?_, hpm⟩
  · change 0 < D.orb.XKu.level
    rw [hlev]
    exact hℓ.pos
  · rintro _ ⟨P, hP, rfl⟩
    exact Orbicurve.pointMap_mem_torsion _ D.orb.XKu (hM hP)

/-- `E_v` is the base change of the curve `E_K` of `X̲_K` along `K → K_v`. -/
lemma Xv_E : (Xv D v).E = D.orb.XKu.E.map (algebraMap D.Kt (Kv D v)) := rfl

/-- **Step (a) at `v`: `Π_v = π₁(X̲_v)` is an open subgroup of `Π_U` of `(E_K ∖ {O})_{K_v}`**
(curves-jacobian's `hypCurveXK (Kv D v) E_K`, on which the NF-points `ptDecompsNF` and the Belyi
cuspidalisation over `K_v` are stated), with `Δ_v = ker piConstX` the preimage of `ker pr`. -/
theorem exists_openEmbedding_piv_bcExt (Ω : Type) [Field Ω] [Algebra (Kv D v) Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic (Kv D v) Ω] [CharZero Ω] [IsSlimGk (Kv D v) Ω] :
    ∃ j : (Xv D v).genuinePi1 →* (arithmeticExt Ω (hypCurveXK (Kv D v) D.orb.XKu.E)
        (compl_XEK_nonempty (Kv D v) D.orb.XKu.E)).Pi,
      IsOpenEmbedding j ∧ ∀ x,
        (arithmeticExt Ω (hypCurveXK (Kv D v) D.orb.XKu.E)
          (compl_XEK_nonempty (Kv D v) D.orb.XKu.E)).pr (j x) = 1 ↔
          piConstX (Xv D v) x = 1 :=
  let h := piToOnce_cond_Xv D v
  exists_openEmbedding_bcExt D.orb.XKu.E Ω (Xv D v) (Xv_E D v) h.1 h.2.1 h.2.2

/-- **[AbsAnab] Lemma 1.3.8 for the profinite `π₁(X̲_v)` (named debt)**: every automorphism of
`π₁(X̲_v)` preserves `Δ = ker piConstX`. At `v ∉ V^bad` this is `DeltaCharacteristic D v`
(`deltaCharacteristicEt_of_deltaCharacteristic`); at `v ∈ V^bad`, where `Π_v` is the tempered group,
it is the same lemma for the profinite completion. -/
def DeltaCharacteristicEt : Prop :=
  ∀ (α : (Xv D v).genuinePi1 ≃ₜ* (Xv D v).genuinePi1) (g : (Xv D v).genuinePi1),
    piConstX (Xv D v) (α g) = 1 ↔ piConstX (Xv D v) g = 1

/-- `Π_v` and `Π_v → G_v` at `v ∉ V^bad`: the profinite `π₁(X̲_v)` with `piToGX`. -/
lemma piData_of_not_mem (hv : v ∉ D.VBad) :
    letI := padicAlg D v
    haveI := isAlgebraic_padicAlg D v
    piData D v = ⟨⟨(Xv D v).genuinePi1⟩, piToGX (Xv D v) (pv D v),
      continuous_piToGX (Xv D v) (pv D v)⟩ := by
  unfold piData
  rw [if_neg hv]

/-- Transport of the `Δ`-preservation statement along an equality of the data `(Π, Π → G_v)`. -/
lemma map_ker_eq_of_piData_eq (pd pd' : Σ G : TopGrp, {f : G.carrier →* Gv D v // Continuous f})
    (hpd : pd = pd')
    (h : ∀ α : pd.1.carrier ≃ₜ* pd.1.carrier, pd.2.1.ker.map (α : _ →* _) = pd.2.1.ker) :
    ∀ α : pd'.1.carrier ≃ₜ* pd'.1.carrier, pd'.2.1.ker.map (α : _ →* _) = pd'.2.1.ker := by
  subst hpd
  exact h

/-- **At `v ∉ V^bad`, `DeltaCharacteristicEt` is `DeltaCharacteristic`** (`Π_v = π₁(X̲_v)` there,
and `ker(Π_v → G_v) = ker piConstX` since `galK` is an isomorphism). -/
theorem deltaCharacteristicEt_of_deltaCharacteristic (hv : v ∉ D.VBad)
    (h : DeltaCharacteristic D v) : DeltaCharacteristicEt D v := by
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  have h' : ∀ α : (Xv D v).genuinePi1 ≃ₜ* (Xv D v).genuinePi1,
      (piToGX (Xv D v) (pv D v)).ker.map (α : _ →* _) = (piToGX (Xv D v) (pv D v)).ker :=
    map_ker_eq_of_piData_eq D v (piData D v)
      ⟨⟨(Xv D v).genuinePi1⟩, piToGX (Xv D v) (pv D v), continuous_piToGX (Xv D v) (pv D v)⟩
      (piData_of_not_mem D v hv) h
  have hker : ∀ g, piToGX (Xv D v) (pv D v) g = 1 ↔ piConstX (Xv D v) g = 1 :=
    fun g => piToGX_eq_one_iff (pv D v) (Xv D v) g
  intro α g
  rw [← hker, ← hker, ← MonoidHom.mem_ker, ← MonoidHom.mem_ker]
  constructor
  · intro hg
    rw [← h' α] at hg
    obtain ⟨g', hg', he⟩ := hg
    have : g' = g := α.injective he
    exact this ▸ hg'
  · intro hg
    rw [← h' α]
    exact ⟨g, hg, rfl⟩

/-- **Automorphisms of `Π_v = π₁(X̲_v)` extend to `π₁(E_v ∖ {O})` (named debt)**: the local form of
`HodgeTheater.ExtendAut.exists_extend` (over number fields with `piCmod_selfComm`). See the module
docstring for the mathematical argument (the `K_v`-core `C_v` of `X̲_v`, [AbsTopII] Cor 3.3 (i),
[CanLift] Prop 2.7). -/
def PivAutExtends : Prop := AutExtendsOnce (Xv D v)

/-- `K_v` is finite over `ℚ_{p_v}` (for the structure `padicAlg D v`). -/
lemma finiteDimensional_padicAlg :
    letI := padicAlg D v
    FiniteDimensional ℚ_[pv D v] (Kv D v) :=
  LocalConstruct.finite_padicAlgebra (p := pv D v) rfl

/-- **The named debt `LocalNFConj` at `v`**: `LocalNFConj` for `K_v / ℚ_{p_v}` and the curve `E_K`
of `X̲_K` over the number field `K` (so `(E_K)_{K_v} = E_v`, `Xv_E`). -/
abbrev LocalNFConjAt : Prop :=
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  LocalNFConj (pv D v) (Kv D v) D.orb.XKu.E

/-- **The field statement at `v` from the local Thm 1.9 for `E_v ∖ {O}`**: `DeltaCharacteristicEt`,
`PivAutExtends` and `LocalNFConj` for `E_v = (E_K)_{K_v}` give `FieldLiftEtAlg D v`. -/
theorem fieldLiftEtAlg_of_localNFConj (hΔ : DeltaCharacteristicEt D v)
    (hext : PivAutExtends D v) (h : LocalNFConjAt D v) : FieldLiftEtAlg D v := by
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  obtain ⟨hℓ, hM, hpm⟩ := piToOnce_cond_Xv D v
  exact fieldLiftAlgOf_of_autExtendsOnce (pv D v) hℓ hM hpm hΔ hext h

/-- **At `v ∉ V^bad`** (`DeltaCharacteristic D v` for the profinite `Π_v`). -/
theorem fieldLiftEtAlg_of_localNFConj_good (hv : v ∉ D.VBad) (hΔ : DeltaCharacteristic D v)
    (hext : PivAutExtends D v) (h : LocalNFConjAt D v) : FieldLiftEtAlg D v :=
  fieldLiftEtAlg_of_localNFConj D v (deltaCharacteristicEt_of_deltaCharacteristic D v hv hΔ) hext h

end AtV

end PrimeStrip

end Multiradial

end Iut
