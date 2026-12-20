/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.LocalOpenBridge
import Iut.Reconstruction.Thm19.DecompIsoPadicAut

/-!
# The field statement at `v`, step (b): `Aut(Π_v)` on the NF-points of `Π_U`

Step (b) of the MR9 plan for the field statement at `v` (`Plans/MR9Plan.md`, "Wave 3"–"Wave 6"):
NF-points go to NF-points. `LocalOpenBridge.lean` puts `Π_v = π₁(X̲_v)` as an open subgroup of `Π_U`
of `(E_K ∖ {O})_{K_v}` (curves-jacobian's `hypCurveXK K_v E_K`), on which the decomposition groups
of the NF-points (`ptDecompsNF`, `Thm19/DecompIsoPadic.lean`) are stated. Here:

* generic (`X` a model orbicurve over a finite extension `k` of `ℚ_p` with `X.E = (E₀)_k`, `E₀` over
  a number field with rational `E₀[2]`, `ℓ > 0`, `M ⊆ E[ℓ]`, no `±`):
  **`exists_aut_bcExt_ptDecomps`**: there is an open embedding `j : π₁(X) ↪ Π_U` matching the
  geometric subgroups such that every automorphism `α` of `π₁(X)` (preserving `Δ` and extending
  to `π₁(E ∖ {O})`) is the restriction along `j` of a `Δ`-preserving automorphism `Φ` of `Π_U`
  (`Φ ∘ j = j ∘ α`), and `Φ` maps the decomposition groups of the NF-points of `(E₀ ∖ {O})_k` to
  decomposition groups of closed points (`map_mem_ptDecomps_padic_aut`; input: the rel-isom-DGC
  over the finite extensions of `ℚ_p`, MR7);
* **at `v`**: `exists_aut_piU_ptDecomps`, the same for `Π_v`, from the inputs of
  `LocalOpenBridge.lean` (`Δ`-preservation, extension to `π₁(E_v ∖ {O})`) and MR7 (`E_K[2]` is
  rational, `splits_Ψ₂Sq_XKu`, from `SixTorsionRational`: `splits_Ψ₂Sq_of_sixTorsionRational`).

**Not proved here:** that `Φ(D)` is again the decomposition group of an *NF*-point
(`Φ(ptDecompsNF) ⊆ ptDecompsNF`). This is the remaining half of step (b) ([AbsTopII] Cor 3.7 (a):
the NF-points are the cusps of the Belyi cuspidalisations; that the open `U_{X₂}` of Cor 3.8 (d) is
again defined over a number field needs the descent of covers of `ℙ¹ ∖ {0, 1, ∞}` from `\bar{K_v}`
to `\bar{ℚ}`, which is not available).
-/

open CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp Belyi Belyi.Anabelian
  Pi1.Orbifold AffOrbicurve Topology KummerTheory KummerTheory.Curve Iut.Anabelian
  Iut.Reconstruction Iut.Reconstruction.Thm19 Iut.Reconstruction.HemiGenuine

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

/-! ### `E[2]` is rational over `F` -/

section TwoTorsion

variable {F : Type*} [Field F] [NumberField F] {E : WeierstrassCurve F} [E.IsElliptic]
  {Fbar : Type*} [Field Fbar] [Algebra F Fbar] [IsAlgClosed Fbar]

local notation "𝒲" => WeierstrassCurve.Affine.baseChange E Fbar

/-- **`E[2]` rational ⟹ `Ψ₂Sq` splits**: if the `6`-torsion of `E` is rational over `F`
(`SixTorsionRational`, IUT I Def 3.1 (b)), the `2`-division polynomial `Ψ₂Sq` splits over `F`
(each root `x` gives the `2`-torsion point `(x, -(a₁x + a₃)/2)` of `E(F̄)`, which is
`F`-rational). -/
theorem splits_Ψ₂Sq_of_sixTorsionRational (h : SixTorsionRational F E Fbar) :
    E.Ψ₂Sq.Splits := by
  classical
  refine Polynomial.Splits.of_splits_map (algebraMap F Fbar) (IsAlgClosed.splits _) ?_
  intro x hx
  have : CharZero Fbar := charZero_of_injective_algebraMap (algebraMap F Fbar).injective
  have h4 : (4 : F) ≠ 0 := by norm_num
  have h2 : (2 : Fbar) ≠ 0 := by norm_num
  have hx' : (E.Ψ₂Sq.map (algebraMap F Fbar)).eval x = 0 :=
    (Polynomial.mem_roots (Polynomial.map_ne_zero (E.Ψ₂Sq_ne_zero h4))).mp hx
  haveI : (𝒲).IsElliptic := inferInstanceAs (E.map (algebraMap F Fbar)).IsElliptic
  have hΨ : (𝒲).Ψ₂Sq = E.Ψ₂Sq.map (algebraMap F Fbar) := WeierstrassCurve.map_Ψ₂Sq _ _
  rw [← hΨ] at hx'
  set y : Fbar := -((𝒲).a₁ * x + (𝒲).a₃) / 2 with hy
  have hy2 : 2 * y = -((𝒲).a₁ * x + (𝒲).a₃) := by rw [hy]; field_simp
  have heq : (𝒲).Equation x y := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [WeierstrassCurve.Ψ₂Sq, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆] at hx'
    have : 4 * (y ^ 2 + (𝒲).a₁ * x * y + (𝒲).a₃ * y
        - (x ^ 3 + (𝒲).a₂ * x ^ 2 + (𝒲).a₄ * x + (𝒲).a₆)) = 0 := by
      linear_combination (2 * y + (𝒲).a₁ * x + (𝒲).a₃) * hy2 - hx'
    have h4' : (4 : Fbar) ≠ 0 := by norm_num
    linear_combination (mul_eq_zero.mp this).resolve_left h4'
  have hns : (𝒲).Nonsingular x y := WeierstrassCurve.Affine.equation_iff_nonsingular.mp heq
  set P : (𝒲).Point := .some _ _ hns
  have hneg : -P = P := by
    simp only [P, WeierstrassCurve.Affine.Point.neg_some,
      WeierstrassCurve.Affine.Point.some.injEq, true_and]
    rw [WeierstrassCurve.Affine.negY]
    linear_combination -hy2
  have hP : P ∈ AddSubgroup.torsionBy (𝒲).Point 6 := by
    rw [Submodule.mem_toAddSubgroup, Submodule.mem_torsionBy_iff,
      show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, natCast_zsmul]
    have h2P : 2 • P = 0 := by
      rw [two_nsmul]; nth_rewrite 1 [← hneg]; exact neg_add_cancel P
    rw [show 6 • P = 3 • 2 • P by rw [smul_smul]; rfl, h2P, smul_zero]
  obtain ⟨Q, hQ⟩ := h P hP
  rcases Q with _ | ⟨x', y', hQ'⟩
  · exact absurd hQ nofun
  · rw [WeierstrassCurve.Affine.Point.baseChange, WeierstrassCurve.Affine.Point.map_some] at hQ
    simp only [P, WeierstrassCurve.Affine.Point.some.injEq] at hQ
    exact ⟨x', hQ.1⟩

end TwoTorsion

/-! ### Generic: `π₁(X) ↪ Π_U` and automorphisms -/

section Generic

variable (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharZero k] [Algebra ℚ_[p] k]
  [FiniteDimensional ℚ_[p] k] {K₀ : Type} [Field K₀] [NumberField K₀] [Algebra K₀ k]
  {E₀ : WeierstrassCurve K₀} [E₀.IsElliptic]
  (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω] [CharZero Ω]
  [IsSlimGk k Ω]

/-- **Step (b), up to NF-ness of the image**: for a model orbicurve `X` over a finite extension `k`
of `ℚ_p` whose curve is `(E₀)_k`, `E₀` over a number field with rational `E₀[2]`, there is an open
embedding `j : π₁(X) ↪ Π_U` (`Π_U` of `(E₀ ∖ {O})_k`) with `Δ_X` the preimage of `ker pr`, such that
every automorphism `α` of `π₁(X)` is the restriction along `j` of an automorphism `Φ` of `Π_U`
preserving `ker pr`, and `Φ` maps the decomposition groups of the NF-points to decomposition groups
of closed points. Inputs: `hΔ` (the automorphisms of `π₁(X)` preserve `Δ`), `AutExtendsOnce X`,
the rel-isom-DGC over the finite extensions of `ℚ_p` (MR7). -/
theorem exists_aut_bcExt_ptDecomps
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} p fun L _ _ ↦ RelIsomDGC.Exists L)
    (hE : E₀.Ψ₂Sq.Splits) (X : Orbicurve k) (hXE : X.E = E₀.map (algebraMap K₀ k))
    (hℓ : 0 < X.level) (hM : X.M ≤ X.torsion) (hpm : X.pm = false)
    (hΔ : ∀ (α : X.genuinePi1 ≃ₜ* X.genuinePi1) (g : X.genuinePi1),
      piConstX X (α g) = 1 ↔ piConstX X g = 1)
    (hext : AutExtendsOnce X) :
    ∃ j : X.genuinePi1 →* (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi,
      IsOpenEmbedding j ∧
      (∀ x, (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (j x) = 1 ↔
        piConstX X x = 1) ∧
      ∀ α : X.genuinePi1 ≃ₜ* X.genuinePi1,
        ∃ Φ : (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi ≃ₜ*
            (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).Pi,
          (∀ x, (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (Φ x) = 1 ↔
            (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr x = 1) ∧
          (∀ x, Φ (j x) = j (α x)) ∧
          ∀ D ∈ ptDecompsNF Ω (compl_XEK_nonempty k E₀),
            D.map Φ.toMulEquiv.toMonoidHom ∈
              ptDecomps Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀) := by
  obtain ⟨Ψ, hΨ⟩ := exists_piEquiv_once_bcExt E₀ Ω X.E hXE
  refine ⟨Ψ.toMulEquiv.toMonoidHom.comp (piToOnce X),
    Ψ.toHomeomorph.isOpenEmbedding.comp (isOpenEmbedding_piToOnce hℓ hM hpm), fun x => ?_,
    fun α => ?_⟩
  · exact (hΨ _).trans (iff_of_eq (congrArg (· = 1) (piConstX_piToOnce hℓ hM hpm x)))
  obtain ⟨β, hβ, hβΔ⟩ := hext α (hΔ α)
  let Φ := Ψ.symm.trans (β.trans Ψ)
  have hΦ : ∀ y, Φ (Ψ y) = Ψ (β y) := fun y => by
    change Ψ (β (Ψ.symm (Ψ y))) = Ψ (β y)
    rw [ContinuousMulEquiv.symm_apply_apply]
  have hΦΔ : ∀ x, (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr (Φ x) = 1 ↔
      (arithmeticExt Ω (hypCurveXK k E₀) (compl_XEK_nonempty k E₀)).pr x = 1 := fun x => by
    obtain ⟨y, rfl⟩ := Ψ.surjective x
    rw [hΦ, hΨ, hΨ]
    exact hβΔ y
  refine ⟨Φ, hΦΔ, fun x => ?_, fun D hD => map_mem_ptDecomps_padic_aut p hDGCp hE Φ hΦΔ hD⟩
  change Φ (Ψ (piToOnce X x)) = Ψ (piToOnce X (α x))
  rw [hΦ, hβ]

end Generic

/-! ### At `v` -/

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **`E_K[2]` is `K`-rational** (`X̲_K` covers `X_K = (E_F ∖ {O})_K`, and `E_F[6]` is `F`-rational,
IUT I Def 3.1 (b)): `Ψ₂Sq` of the curve of `X̲_K` splits over `K`. -/
theorem splits_Ψ₂Sq_XKu : D.orb.XKu.E.Ψ₂Sq.Splits := by
  haveI : IsAlgClosed D.Fbar := IsAlgClosure.isAlgClosed D.F
  rw [D.orb.XKu_to_XK.E_eq]
  change (D.E.map (algebraMap D.F D.Kt)).Ψ₂Sq.Splits
  rw [WeierstrassCurve.map_Ψ₂Sq]
  exact (splits_Ψ₂Sq_of_sixTorsionRational D.global.six_torsion_rational).map _

set_option maxHeartbeats 1000000 in
-- unifying the generic statement with `X̲_v`, `K_v`, `E_K` unfolds the completion `K_v`
/-- **Step (b) at `v`, up to NF-ness of the image**: `Π_v = π₁(X̲_v)` embeds openly into `Π_U` of
`(E_K ∖ {O})_{K_v}` (`j`, with `Δ_v` the preimage of `ker pr`), every automorphism `α` of `Π_v` is
the restriction along `j` of a `ker pr`-preserving automorphism `Φ` of `Π_U`, and `Φ` maps the
decomposition groups of the NF-points of `(E_K ∖ {O})_{K_v}` to decomposition groups of closed
points. Inputs: `Δ`-preservation and the extension to `π₁(E_v ∖ {O})` (named debts of
`LocalOpenBridge.lean`), the rel-isom-DGC over the finite extensions of `ℚ_p` (MR7). -/
theorem exists_aut_piU_ptDecomps (hΔ : DeltaCharacteristicEt D v) (hext : PivAutExtends D v)
    (hDGCp : CurvesJacobian.LocAn.ForallMLF.{0} (pv D v) fun L _ _ ↦ RelIsomDGC.Exists L)
    (Ω : Type) [Field Ω] [Algebra (Kv D v) Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic (Kv D v) Ω]
    [CharZero Ω] [IsSlimGk (Kv D v) Ω] :
    ∃ j : (Xv D v).genuinePi1 →* (arithmeticExt Ω (hypCurveXK (Kv D v) D.orb.XKu.E)
        (compl_XEK_nonempty (Kv D v) D.orb.XKu.E)).Pi,
      IsOpenEmbedding j ∧
      (∀ x, (arithmeticExt Ω (hypCurveXK (Kv D v) D.orb.XKu.E)
          (compl_XEK_nonempty (Kv D v) D.orb.XKu.E)).pr (j x) = 1 ↔
        piConstX (Xv D v) x = 1) ∧
      ∀ α : (Xv D v).genuinePi1 ≃ₜ* (Xv D v).genuinePi1,
        ∃ Φ : (arithmeticExt Ω (hypCurveXK (Kv D v) D.orb.XKu.E)
              (compl_XEK_nonempty (Kv D v) D.orb.XKu.E)).Pi ≃ₜ*
            (arithmeticExt Ω (hypCurveXK (Kv D v) D.orb.XKu.E)
              (compl_XEK_nonempty (Kv D v) D.orb.XKu.E)).Pi,
          (∀ x, (arithmeticExt Ω (hypCurveXK (Kv D v) D.orb.XKu.E)
              (compl_XEK_nonempty (Kv D v) D.orb.XKu.E)).pr (Φ x) = 1 ↔
            (arithmeticExt Ω (hypCurveXK (Kv D v) D.orb.XKu.E)
              (compl_XEK_nonempty (Kv D v) D.orb.XKu.E)).pr x = 1) ∧
          (∀ x, Φ (j x) = j (α x)) ∧
          ∀ Dg ∈ ptDecompsNF Ω (compl_XEK_nonempty (Kv D v) D.orb.XKu.E),
            Dg.map Φ.toMulEquiv.toMonoidHom ∈ ptDecomps Ω (hypCurveXK (Kv D v) D.orb.XKu.E)
              (compl_XEK_nonempty (Kv D v) D.orb.XKu.E) := by
  letI := padicAlg D v
  haveI := finiteDimensional_padicAlg D v
  obtain ⟨hℓ, hM, hpm⟩ := piToOnce_cond_Xv D v
  exact exists_aut_bcExt_ptDecomps (k := Kv D v) (K₀ := D.Kt) (E₀ := D.orb.XKu.E) (pv D v) Ω
    hDGCp (splits_Ψ₂Sq_XKu D) (Xv D v) (Xv_E D v) hℓ hM hpm hΔ hext

end AtV

end PrimeStrip

end Multiradial

end Iut
