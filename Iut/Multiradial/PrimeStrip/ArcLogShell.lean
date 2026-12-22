/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.VdashGroupoid

/-!
# Archimedean mono-analytic log-shells of `D⊢`-prime-strips (MR30 Phase I, WP-A2)

IUT III, Proposition 1.2 (vii), Remark 1.2.1 (ii); [AbsTopIII], Definition 5.6 (i),
Proposition 5.8 (v). At `v ∈ V^arc` the constituent of a `D⊢`-prime-strip is an object
`C = (C, C→)` of `TM^⊢` (`TMVdash`, `PrimeStrip/Arc.lean`). The mono-analytic log-shell
`I(D⊢_v)` is built from `C` alone:

* the **angular line** `log(C^×)`: the one-parameter subgroups `ℝ → C^×` (`OneParam`), a real
  line, with the **intrinsic angular norm** `‖φ‖ = 2π / inf{t > 0 : φ(t) = 1}`
  (`OneParam.angNorm`): the unit circle `C^× ≅ S¹` has length `2π`. This metric on the units
  fixes the normalisation (Remark 1.2.1 (ii); compare `Iut.LogLink.archPolyIso_iff_isometry`);
* the **radial line** `ℝ`;
* **the log-shell** `ArcLogShell C`: the closed disc of radius `π` in `ℝ × log(C^×)` for the
  norm `x² + ‖φ‖²`;
* **the automorphism of order 2** (`ArcLogShell.conj`, the inversion of the angular line), and
  the action of `ℤ/2 = Multiplicative (ZMod 2)` (the `V^arc` factor `IsmAll` of the (Ind2)-group
  of `Iut/Multiradial/Main.lean`).

## Results (all proved, no hypotheses)

* `circleHom_eq_exp_mul`: every continuous homomorphism `ℝ → S¹` is `t ↦ exp(i·c·t)` (path
  lifting through the covering `Circle.exp`); `circleExp_mul_injective`: `c` is unique.
* **Model** (`O^▷_ℂ`, the object `tmModel` determined by `K_v ≅ ℂ`):
  `OneParam.equivReal : OneParam O^▷_ℂ ≃ ℝ`, `angNorm_ofReal : ‖φ_c‖ = |c|`, and
  **`ArcLogShell.equivClosedBall`: the log-shell of `O^▷_ℂ` is the closed disc of radius `π`**
  in `ℂ` (`(x, φ_c) ↦ x + i·c`); the automorphism of order 2 is complex conjugation
  (`conj_equivClosedBall`).
* **Functoriality**: an isomorphism in `TM^⊢` induces a map of log-shells
  (`TMVdash.Iso.logShellMap`), compatible with identities, composites and the `ℤ/2`-action.
* **Automorphisms act through `ℤ/2`** (`TMVdash.Iso.logShellMap_eq_or`): every automorphism of an
  object of `TM^⊢` acts on its log-shell trivially or by the automorphism of order 2. Both occur
  on the model (`tmIsoOfConj`, `logShellMap_tmIsoOfConj`). In particular the radial rescalings
  `z ↦ (z/|z|)·|z|^λ`, which are automorphisms of `(O^▷_ℂ, (0, 1])`, act trivially: the
  construction uses only the units and the radial line `ℝ`.
* **As a functor of the strip**: `DVdashStrip.arcLogShellFunctor D v : DVdashStrip D ⥤ Type`
  on the groupoid of `D⊢`-prime-strips (`PrimeStrip/VdashGroupoid.lean`), `ℤ/2`-equivariant
  (`arcLogShellFunctor_map_smul`); at the tautological strip it is the closed disc of radius
  `π` (`arcLogShell_ofThetaData`).

## Scope and deviations

* The radial line is the abstract `ℝ`; it is not identified with `log` of the ray `C→` (no
  such identification is intrinsic: the radial rescalings above are automorphisms in `TM^⊢`).
  The paper's normalisation of the radial direction by the metric on the units (Remark 1.2.1
  (ii)) is built into the norm `x² + ‖φ‖²`. **(verify)** against the text of [AbsTopIII],
  Proposition 5.8 (v), which was not available in this session.
* Only the `ℤ/2` coming from automorphisms of `D⊢_v` is an action here. The full archimedean
  poly-isomorphism of `Iut.LogLink.ArchPolyIso` (independent signs on the radial and angular
  lines) also contains the radial sign, which is not induced by an automorphism of `TM^⊢`.
* Deviation H5 of `Arc.lean` (the `D_v` at `V^arc` is a fixed torus) does not enter: only the
  `TM^⊢`-constituent `D⊢_v` is used.
* Log-volumes and tensor packets are WP-A3.
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory

namespace PrimeStrip

open Real


/-! ### Continuous homomorphisms `ℝ → S¹` -/

/-- Lifts through `Circle.exp : ℝ → S¹` with value `0` at `0` are unique. -/
theorem circleExp_lift_unique {f : C(ℝ, Circle)} {F G : C(ℝ, ℝ)} (hF0 : F 0 = 0)
    (hG0 : G 0 = 0) (hF : ∀ t, Circle.exp (F t) = f t) (hG : ∀ t, Circle.exp (G t) = f t) :
    F = G := by
  obtain ⟨H, -, hH⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0 0
    (by rw [Circle.exp_zero, ← hF 0, hF0, Circle.exp_zero])
  exact (hH F ⟨hF0, funext hF⟩).trans (hH G ⟨hG0, funext hG⟩).symm

/-- **The continuous homomorphisms `ℝ → S¹` are the maps `t ↦ exp(i·c·t)`.** Proof: lift
through the covering `Circle.exp`; the lift is additive by uniqueness of lifts, hence linear. -/
theorem circleHom_eq_exp_mul (f : ℝ → Circle) (hc : Continuous f)
    (hadd : ∀ s t, f (s + t) = f s * f t) : ∃ c : ℝ, ∀ t, f t = Circle.exp (c * t) := by
  have h0 : f 0 = 1 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact mul_eq_left.mp this.symm
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨f, hc⟩ 0 0 (by rw [Circle.exp_zero]; exact h0.symm)
  have hF' : ∀ t, Circle.exp (F t) = f t := fun t => congrFun hF t
  have hadd' : ∀ s t, F (s + t) = F s + F t := by
    intro s
    let G : C(ℝ, ℝ) := ⟨fun t => F (s + t) - F s, by fun_prop⟩
    have hG : G = F := circleExp_lift_unique (f := ⟨f, hc⟩) (by simp [G]) hF0
      (fun t => by
        change Circle.exp (F (s + t) - F s) = f t
        rw [Circle.exp_sub, hF', hF', hadd, mul_div_cancel_left]) hF'
    intro t
    have := congrArg (fun g : C(ℝ, ℝ) => g t) hG
    simp only [G, ContinuousMap.coe_mk] at this
    linarith
  let A : ℝ →+ ℝ := ⟨⟨F, hF0⟩, hadd'⟩
  refine ⟨F 1, fun t => ?_⟩
  have hlin := map_real_smul A F.continuous t 1
  simp only [smul_eq_mul, mul_one] at hlin
  change F t = t * F 1 at hlin
  rw [← hF', hlin, mul_comm]

/-- The exponent of a one-parameter subgroup of `S¹` is unique. -/
theorem circleExp_mul_injective {c c' : ℝ} (h : ∀ t, Circle.exp (c * t) = Circle.exp (c' * t)) :
    c = c' := by
  by_contra hne
  have hne' : c - c' ≠ 0 := sub_ne_zero.mpr hne
  have h1 := h (π / (c - c'))
  rw [Circle.exp_eq_exp] at h1
  obtain ⟨m, hm⟩ := h1
  have hpi : (c - c') * (π / (c - c')) = π := mul_div_cancel₀ _ hne'
  have h2 : π = m * (2 * π) := by linear_combination hm - hpi
  have h3 : (1 : ℝ) = 2 * m := by
    have := Real.pi_pos
    field_simp at h2
    linarith
  have h4 : (1 : ℤ) = 2 * m := by exact_mod_cast h3
  omega

/-- The positive periods of `t ↦ exp(i·c·t)`: their infimum is `2π/|c|` (`0` if `c = 0`). -/
theorem csInf_periods_circleExp (c : ℝ) :
    sInf {t : ℝ | 0 < t ∧ Circle.exp (c * t) = 1} = 2 * π / |c| := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_mul, Circle.exp_zero, and_true, abs_zero, div_zero]
    exact csInf_Ioi
  · have hc' : 0 < |c| := abs_pos.mpr hc
    apply IsLeast.csInf_eq
    refine ⟨⟨div_pos (by positivity) hc', ?_⟩, ?_⟩
    · rw [Circle.exp_eq_one]
      rcases lt_or_gt_of_ne hc with h | h
      · refine ⟨-1, ?_⟩
        rw [abs_of_neg h]; field_simp; push_cast; ring
      · refine ⟨1, ?_⟩
        rw [abs_of_pos h]; field_simp; push_cast; ring
    · rintro t ⟨ht, he⟩
      rw [Circle.exp_eq_one] at he
      obtain ⟨n, hn⟩ := he
      have hn0 : n ≠ 0 := by
        rintro rfl
        simp only [Int.cast_zero, zero_mul, mul_eq_zero] at hn
        rcases hn with h | h
        · exact hc h
        · exact ht.ne' h
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
      have h2 : |c| * t = |(n : ℝ)| * (2 * π) := by
        have := congrArg abs hn
        rwa [abs_mul, abs_mul, abs_of_pos ht, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
          at this
      rw [div_le_iff₀ hc', mul_comm t]
      nlinarith [Real.pi_pos]

/-! ### One-parameter subgroups and the angular norm -/

/-- **A one-parameter subgroup** of the units of a topological monoid: a continuous
homomorphism `ℝ → Mˣ`. For `M ≅ O^▷_ℂ` these form the angular line `log(S¹) = iℝ` of
the archimedean log-shell (`OneParam.equivReal`). -/
structure OneParam (M : Type*) [Monoid M] [TopologicalSpace M] where
  /-- The homomorphism. -/
  toFun : ℝ → Mˣ
  /-- It is continuous. -/
  continuous : Continuous toFun
  /-- It is a homomorphism. -/
  map_add : ∀ s t, toFun (s + t) = toFun s * toFun t

namespace OneParam

variable {M N L : Type*} [Monoid M] [TopologicalSpace M] [Monoid N] [TopologicalSpace N]
  [Monoid L] [TopologicalSpace L]

@[ext]
lemma ext {φ ψ : OneParam M} (h : ∀ t, φ.toFun t = ψ.toFun t) : φ = ψ := by
  obtain ⟨f, _, _⟩ := φ
  obtain ⟨g, _, _⟩ := ψ
  have : f = g := funext h
  subst this
  rfl

lemma map_zero (φ : OneParam M) : φ.toFun 0 = 1 := by
  have := φ.map_add 0 0
  rw [add_zero] at this
  exact mul_eq_left.mp this.symm

/-- The positive periods of `φ`. -/
def periods (φ : OneParam M) : Set ℝ := {t | 0 < t ∧ φ.toFun t = 1}

/-- **The angular norm** `‖φ‖ = 2π / inf{t > 0 : φ(t) = 1}` (`0` if `φ` is trivial or has no
period): intrinsic, so preserved by every isomorphism of topological monoids. On the model
`φ_c(t) = exp(i·c·t)` it is `|c|` (`angNorm_ofReal`): the circle `S¹ = O^×_ℂ` has length
`2π`, the normalisation of IUT III, Remark 1.2.1 (ii). -/
def angNorm (φ : OneParam M) : ℝ := 2 * π / sInf φ.periods

/-- Transport along an isomorphism of topological monoids. -/
def map (e : M ≃ₜ* N) (φ : OneParam M) : OneParam N where
  toFun t := Units.map (e : M →* N) (φ.toFun t)
  continuous := (Continuous.units_map _ e.continuous).comp φ.continuous
  map_add s t := by rw [φ.map_add, map_mul]

@[simp] lemma map_toFun (e : M ≃ₜ* N) (φ : OneParam M) (t : ℝ) :
    (φ.map e).toFun t = Units.map (e : M →* N) (φ.toFun t) := rfl

lemma map_refl (φ : OneParam M) : φ.map (ContinuousMulEquiv.refl M) = φ :=
  ext fun _ => Units.ext rfl

lemma map_trans (e : M ≃ₜ* N) (e' : N ≃ₜ* L) (φ : OneParam M) :
    φ.map (e.trans e') = (φ.map e).map e' :=
  ext fun _ => Units.ext rfl

lemma periods_map (e : M ≃ₜ* N) (φ : OneParam M) : (φ.map e).periods = φ.periods := by
  ext t
  simp only [periods, Set.mem_setOf_eq, map_toFun]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => by rw [h, map_one]⟩
  apply Units.ext
  apply e.injective
  have := congrArg Units.val h
  simpa using this

lemma angNorm_map (e : M ≃ₜ* N) (φ : OneParam M) : (φ.map e).angNorm = φ.angNorm := by
  rw [angNorm, angNorm, periods_map]

/-- **The inversion** `φ ↦ (t ↦ φ(-t))`. -/
def neg (φ : OneParam M) : OneParam M where
  toFun t := φ.toFun (-t)
  continuous := φ.continuous.comp continuous_neg
  map_add s t := by rw [neg_add, φ.map_add]

@[simp] lemma neg_toFun (φ : OneParam M) (t : ℝ) : φ.neg.toFun t = φ.toFun (-t) := rfl

@[simp] lemma neg_neg (φ : OneParam M) : φ.neg.neg = φ := ext fun t => by simp

lemma map_neg (e : M ≃ₜ* N) (φ : OneParam M) : φ.neg.map e = (φ.map e).neg := rfl

lemma periods_neg (φ : OneParam M) : φ.neg.periods = φ.periods := by
  ext t
  simp only [periods, Set.mem_setOf_eq, neg_toFun]
  refine and_congr_right fun _ => ?_
  have h := φ.map_add t (-t)
  rw [add_neg_cancel, map_zero] at h
  constructor
  · intro h1; rw [h1, mul_one] at h; exact h.symm
  · intro h1; rw [h1, one_mul] at h; exact h.symm

lemma angNorm_neg (φ : OneParam M) : φ.neg.angNorm = φ.angNorm := by
  rw [angNorm, angNorm, periods_neg]

end OneParam

/-! ### The archimedean log-shell -/

/-- **The mono-analytic archimedean log-shell** of a topological monoid `M ≅ O^▷_ℂ` (IUT III,
Proposition 1.2 (vii)): the closed disc of radius `π` in `ℝ × OneParam M`, the radial line `ℝ`
times the angular line `log(M^×)`, for the norm `x² + ‖φ‖²` (`OneParam.angNorm`). -/
def ArcLogShell (M : Type*) [Monoid M] [TopologicalSpace M] : Type _ :=
  {p : ℝ × OneParam M // p.1 ^ 2 + p.2.angNorm ^ 2 ≤ π ^ 2}

namespace ArcLogShell

variable {M N L : Type*} [Monoid M] [TopologicalSpace M] [Monoid N] [TopologicalSpace N]
  [Monoid L] [TopologicalSpace L]

@[ext]
lemma ext {p q : ArcLogShell M} (h : p.1 = q.1) : p = q := Subtype.ext h

/-- **Transport along an isomorphism** of topological monoids. -/
def map (e : M ≃ₜ* N) (p : ArcLogShell M) : ArcLogShell N :=
  ⟨(p.1.1, p.1.2.map e), by rw [OneParam.angNorm_map]; exact p.2⟩

@[simp] lemma map_val (e : M ≃ₜ* N) (p : ArcLogShell M) :
    (map e p).1 = (p.1.1, p.1.2.map e) := rfl

lemma map_refl (p : ArcLogShell M) : map (ContinuousMulEquiv.refl M) p = p :=
  ext (Prod.ext rfl (OneParam.map_refl _))

lemma map_trans (e : M ≃ₜ* N) (e' : N ≃ₜ* L) (p : ArcLogShell M) :
    map (e.trans e') p = map e' (map e p) :=
  ext (Prod.ext rfl (OneParam.map_trans _ _ _))

/-- **The automorphism of order 2** (IUT III, Proposition 1.2 (vii); the `ℤ/2` of (Ind2) at
`V^arc`): the inversion of the angular line, `(x, φ) ↦ (x, φ⁻¹)` (on the model: `z ↦ z̄`,
`conj_equivClosedBall`). -/
def conj (p : ArcLogShell M) : ArcLogShell M :=
  ⟨(p.1.1, p.1.2.neg), by rw [OneParam.angNorm_neg]; exact p.2⟩

@[simp] lemma conj_conj (p : ArcLogShell M) : conj (conj p) = p :=
  ext (Prod.ext rfl (OneParam.neg_neg _))

lemma map_conj (e : M ≃ₜ* N) (p : ArcLogShell M) : map e (conj p) = conj (map e p) := rfl

lemma map_symm_map (e : M ≃ₜ* N) (p : ArcLogShell M) : map e.symm (map e p) = p :=
  ext (Prod.ext rfl (OneParam.ext fun _ => Units.ext (by simp)))

/-- The action of `g ∈ ℤ/2`: `conj` if `g` is the generator. -/
def act (g : Multiplicative (ZMod 2)) (p : ArcLogShell M) : ArcLogShell M :=
  if Multiplicative.toAdd g = 0 then p else conj p

lemma act_mul (g h : Multiplicative (ZMod 2)) (p : ArcLogShell M) :
    act (g * h) p = act g (act h p) := by
  have key : ∀ a b : ZMod 2, a + b = 0 ↔ (a = 0 ↔ b = 0) := by decide
  simp only [act, toAdd_mul]
  by_cases hg : Multiplicative.toAdd g = 0 <;> by_cases hh : Multiplicative.toAdd h = 0
  · rw [if_pos ((key _ _).2 (iff_of_true hg hh)), if_pos hg, if_pos hh]
  · rw [if_neg (fun h' => hh (((key _ _).1 h').1 hg)), if_pos hg, if_neg hh]
  · rw [if_neg (fun h' => hg (((key _ _).1 h').2 hh)), if_neg hg, if_pos hh]
  · rw [if_pos ((key _ _).2 (iff_of_false hg hh)), if_neg hg, if_neg hh, conj_conj]

/-- **The `ℤ/2`-action on the archimedean log-shell** (the `V^arc` factor of the (Ind2)-group,
`Iut.Multiradial.IsmAll`). -/
instance : MulAction (Multiplicative (ZMod 2)) (ArcLogShell M) where
  smul := act
  one_smul p := by simp [HSMul.hSMul, act]
  mul_smul := act_mul

lemma smul_def (g : Multiplicative (ZMod 2)) (p : ArcLogShell M) : g • p = act g p := rfl

/-- **The action commutes with transport**: `ArcLogShell.map e` is `ℤ/2`-equivariant. -/
lemma map_smul (e : M ≃ₜ* N) (g : Multiplicative (ZMod 2)) (p : ArcLogShell M) :
    map e (g • p) = g • map e p := by
  simp only [smul_def, act]
  split_ifs <;> rfl

end ArcLogShell

/-! ### The model `O^▷_ℂ` -/

section Model

open Iut.Frobenioid.Angular Complex Metric

/-- `S¹ ≅ (O^▷_ℂ)^×`. -/
def circleUnit (u : Circle) : (orhdC)ˣ where
  val := ⟨u, mem_orhdC.mpr ⟨u.coe_ne_zero, (Circle.norm_coe u).le⟩⟩
  inv := ⟨(u⁻¹ : Circle), mem_orhdC.mpr ⟨(u⁻¹).coe_ne_zero, (Circle.norm_coe _).le⟩⟩
  val_inv := Subtype.ext (by simp)
  inv_val := Subtype.ext (by simp)

@[simp] lemma coe_circleUnit (u : Circle) : (((circleUnit u : (orhdC)ˣ) : orhdC) : ℂ) = u := rfl

lemma circleUnit_mul (u v : Circle) : circleUnit (u * v) = circleUnit u * circleUnit v :=
  Units.ext (Subtype.ext rfl)

lemma continuous_circleUnit : Continuous circleUnit :=
  Units.continuous_iff.mpr ⟨(continuous_subtype_val).subtype_mk _,
    ((Complex.continuous_conj.comp continuous_subtype_val).congr fun u =>
      (Circle.coe_inv_eq_conj u).symm).subtype_mk _⟩

/-- `(O^▷_ℂ)^× ≅ S¹` (the units have absolute value `1`). -/
def unitCircle (u : (orhdC)ˣ) : Circle :=
  ⟨((u : orhdC) : ℂ), mem_sphere_zero_iff_norm.mpr (norm_units_orhdC u)⟩

@[simp] lemma coe_unitCircle (u : (orhdC)ˣ) : (unitCircle u : ℂ) = ((u : orhdC) : ℂ) := rfl

lemma continuous_unitCircle : Continuous unitCircle :=
  (continuous_subtype_val.comp Units.continuous_val).subtype_mk _

@[simp] lemma unitCircle_circleUnit (u : Circle) : unitCircle (circleUnit u) = u :=
  Circle.ext rfl

@[simp] lemma circleUnit_unitCircle (u : (orhdC)ˣ) : circleUnit (unitCircle u) = u :=
  Units.ext (Subtype.ext rfl)

lemma unitCircle_mul (u v : (orhdC)ˣ) : unitCircle (u * v) = unitCircle u * unitCircle v :=
  Circle.ext rfl

lemma circleUnit_eq_one {u : Circle} : circleUnit u = 1 ↔ u = 1 := by
  constructor
  · intro h; rw [← unitCircle_circleUnit u, h]; rfl
  · rintro rfl; exact Units.ext (Subtype.ext rfl)

namespace OneParam

/-- **The one-parameter subgroup `φ_c(t) = exp(i·c·t)`** of `(O^▷_ℂ)^×`. -/
def ofReal (c : ℝ) : OneParam orhdC where
  toFun t := circleUnit (Circle.exp (c * t))
  continuous := continuous_circleUnit.comp (Circle.exp.continuous.comp (continuous_const_mul c))
  map_add s t := by rw [mul_add, Circle.exp_add, circleUnit_mul]

lemma exists_ofReal (φ : OneParam orhdC) : ∃ c, φ = ofReal c := by
  obtain ⟨c, hc⟩ := circleHom_eq_exp_mul (fun t => unitCircle (φ.toFun t))
    (continuous_unitCircle.comp φ.continuous) (fun s t => by rw [φ.map_add, unitCircle_mul])
  exact ⟨c, ext fun t => by rw [← circleUnit_unitCircle (φ.toFun t), hc]; rfl⟩

lemma ofReal_injective : Function.Injective ofReal := fun c c' h =>
  circleExp_mul_injective fun t => by
    have := congrArg (fun φ : OneParam orhdC => unitCircle (φ.toFun t)) h
    simpa [ofReal] using this

/-- The exponent `c` of `φ = φ_c`. -/
def toReal (φ : OneParam orhdC) : ℝ := (exists_ofReal φ).choose

lemma ofReal_toReal (φ : OneParam orhdC) : ofReal (toReal φ) = φ :=
  (exists_ofReal φ).choose_spec.symm

@[simp] lemma toReal_ofReal (c : ℝ) : toReal (ofReal c) = c :=
  ofReal_injective (ofReal_toReal _)

/-- **The angular line of `O^▷_ℂ` is `ℝ`**: `φ_c ↔ c` (`log(S¹) = iℝ`, `c ↔ i·c`). -/
def equivReal : OneParam orhdC ≃ ℝ where
  toFun := toReal
  invFun := ofReal
  left_inv := ofReal_toReal
  right_inv := toReal_ofReal

lemma periods_ofReal (c : ℝ) :
    (ofReal c).periods = {t : ℝ | 0 < t ∧ Circle.exp (c * t) = 1} := by
  ext t
  simp only [periods, Set.mem_setOf_eq, ofReal, circleUnit_eq_one]

/-- **The angular norm of `φ_c` is `|c|`.** -/
@[simp] lemma angNorm_ofReal (c : ℝ) : (ofReal c).angNorm = |c| := by
  rw [angNorm, periods_ofReal, csInf_periods_circleExp,
    div_div_cancel₀ (by positivity : (2 : ℝ) * π ≠ 0)]

lemma angNorm_eq_abs (φ : OneParam orhdC) : φ.angNorm = |toReal φ| := by
  conv_lhs => rw [← ofReal_toReal φ]
  exact angNorm_ofReal _

@[simp] lemma neg_ofReal (c : ℝ) : (ofReal c).neg = ofReal (-c) :=
  ext fun t => by simp only [neg_toFun, ofReal, mul_neg, neg_mul]

lemma toReal_neg (φ : OneParam orhdC) : toReal φ.neg = -toReal φ := by
  conv_lhs => rw [← ofReal_toReal φ]
  rw [neg_ofReal, toReal_ofReal]

end OneParam

namespace ArcLogShell

/-- `x² + y² ≤ π²` iff `x + i·y` lies in the closed disc of radius `π`. -/
lemma mem_closedBall_iff (x y : ℝ) :
    (x : ℂ) + y * I ∈ closedBall (0 : ℂ) π ↔ x ^ 2 + y ^ 2 ≤ π ^ 2 := by
  rw [mem_closedBall, dist_zero_right, norm_add_mul_I, Real.sqrt_le_left Real.pi_pos.le]

/-- **The archimedean log-shell of `O^▷_ℂ` is the closed disc of radius `π`** (IUT III,
Proposition 1.2 (vii); `Iut.LogLink.Arch`): `(x, φ_c) ↦ x + i·c`. -/
def equivClosedBall : ArcLogShell orhdC ≃ closedBall (0 : ℂ) π where
  toFun p := ⟨p.1.1 + OneParam.toReal p.1.2 * I, (mem_closedBall_iff _ _).mpr (by
    have := p.2; rwa [OneParam.angNorm_eq_abs, sq_abs] at this)⟩
  invFun z := ⟨((z : ℂ).re, OneParam.ofReal (z : ℂ).im), by
    rw [OneParam.angNorm_ofReal, sq_abs, ← mem_closedBall_iff, re_add_im]; exact z.2⟩
  left_inv p := ext (Prod.ext (by simp) (by simp [OneParam.ofReal_toReal]))
  right_inv z := Subtype.ext (by simp [re_add_im])

@[simp] lemma coe_equivClosedBall (p : ArcLogShell orhdC) :
    (equivClosedBall p : ℂ) = p.1.1 + OneParam.toReal p.1.2 * I := rfl

/-- **The automorphism of order 2 is complex conjugation** on the model. -/
lemma conj_equivClosedBall (p : ArcLogShell orhdC) :
    (equivClosedBall (conj p) : ℂ) = (starRingEnd ℂ) (equivClosedBall p : ℂ) := by
  simp only [coe_equivClosedBall, conj, OneParam.toReal_neg, map_add, map_mul, conj_ofReal,
    conj_I]
  push_cast; ring

end ArcLogShell

end Model

/-! ### Automorphisms act through `ℤ/2` -/

section Aut

open Iut.Frobenioid.Angular

namespace OneParam

lemma map_ofReal_of_forall (e : orhdC ≃ₜ* orhdC) (k : ℝ)
    (hk : ∀ t, unitCircle (Units.map (e : orhdC →* orhdC) (circleUnit (Circle.exp t))) =
      Circle.exp (k * t)) (c : ℝ) : (ofReal c).map e = ofReal (k * c) := by
  refine ext fun t => ?_
  change Units.map (e : orhdC →* orhdC) (circleUnit (Circle.exp (c * t))) =
    circleUnit (Circle.exp (k * c * t))
  rw [← circleUnit_unitCircle (Units.map _ _), hk, mul_assoc]

/-- **Every automorphism of the topological monoid `O^▷_ℂ` acts on the angular line as `±1`**:
its restriction to the units `S¹` is a continuous automorphism of `S¹`, hence `u ↦ u^{±1}`
(`circleHom_eq_exp_mul`). -/
theorem map_eq_or (e : orhdC ≃ₜ* orhdC) :
    (∀ φ : OneParam orhdC, φ.map e = φ) ∨ (∀ φ : OneParam orhdC, φ.map e = φ.neg) := by
  set β : Circle → Circle := fun u =>
    unitCircle (Units.map (e : orhdC →* orhdC) (circleUnit u)) with hβ
  have hβc : Continuous β := continuous_unitCircle.comp
    ((Continuous.units_map _ e.continuous).comp continuous_circleUnit)
  have hβm : ∀ u v, β (u * v) = β u * β v := fun u v => by
    simp only [hβ, circleUnit_mul, map_mul, unitCircle_mul]
  have hβ1 : β 1 = 1 := by
    have := hβm 1 1
    rw [mul_one] at this
    exact mul_eq_left.mp this.symm
  have hβi : Function.Injective β := by
    intro u v h
    have h1 := congrArg circleUnit h
    simp only [hβ, circleUnit_unitCircle] at h1
    have h2 : circleUnit u = circleUnit v :=
      Units.ext (e.injective (congrArg Units.val h1))
    rw [← unitCircle_circleUnit u, h2, unitCircle_circleUnit]
  obtain ⟨k, hk⟩ := circleHom_eq_exp_mul (fun t => β (Circle.exp t))
    (hβc.comp Circle.exp.continuous) (fun s t => by rw [Circle.exp_add, hβm])
  have hpi : (0 : ℝ) < π := Real.pi_pos
  -- `k ∈ ℤ`
  obtain ⟨n, hn⟩ : ∃ n : ℤ, k = n := by
    have h := hk (2 * π)
    rw [Circle.exp_two_pi, hβ1, eq_comm, Circle.exp_eq_one] at h
    obtain ⟨n, hn⟩ := h
    exact ⟨n, by field_simp at hn; linarith⟩
  -- `k ≠ 0`
  have hn0 : n ≠ 0 := by
    rintro rfl
    have h := hk π
    rw [hn, Int.cast_zero, zero_mul, Circle.exp_zero, ← hβ1] at h
    have h' := hβi h
    rw [Circle.exp_eq_one] at h'
    obtain ⟨m, hm⟩ := h'
    have : (1 : ℝ) = 2 * m := by field_simp at hm; linarith
    have : (1 : ℤ) = 2 * m := by exact_mod_cast this
    omega
  -- `k = ±1`
  have hn1 : n = 1 ∨ n = -1 := by
    have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn0
    have h := hk (2 * π / n)
    rw [hn, mul_div_cancel₀ _ hnr, Circle.exp_two_pi, ← hβ1] at h
    have h' := hβi h
    rw [Circle.exp_eq_one] at h'
    obtain ⟨m, hm⟩ := h'
    have h3 : (1 : ℝ) = m * n := by field_simp at hm; linarith
    have h4 : (m : ℤ) * n = 1 := by exact_mod_cast h3.symm
    exact Int.eq_one_or_neg_one_of_mul_eq_one' h4 |>.elim (fun h => Or.inl h.2)
      (fun h => Or.inr h.2)
  have hmap := map_ofReal_of_forall e k (fun t => hk t)
  rcases hn1 with rfl | rfl
  · left
    intro φ
    rw [← ofReal_toReal φ, hmap, hn, Int.cast_one, one_mul]
  · right
    intro φ
    rw [← ofReal_toReal φ, hmap, hn, neg_ofReal, Int.cast_neg, Int.cast_one, neg_one_mul]

/-- **Complex conjugation acts as the inversion of the angular line.** -/
theorem map_eq_neg_of_conj (e : orhdC ≃ₜ* orhdC)
    (he : ∀ z : orhdC, ((e z : orhdC) : ℂ) = (starRingEnd ℂ) (z : ℂ))
    (φ : OneParam orhdC) :
    φ.map e = φ.neg := by
  rw [← ofReal_toReal φ, neg_ofReal]
  ext t
  change ((e (circleUnit (Circle.exp (toReal φ * t)) : orhdC) : ℂ)) =
    (Circle.exp (-(toReal φ) * t) : ℂ)
  rw [he, coe_circleUnit, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, neg_mul]

end OneParam

namespace ArcLogShell

/-- **The automorphisms of `O^▷_ℂ` act on the archimedean log-shell through `ℤ/2`**: trivially,
or by the automorphism of order 2 (IUT III, Proposition 1.2 (vii)). -/
theorem map_eq_or (e : orhdC ≃ₜ* orhdC) :
    (∀ p : ArcLogShell orhdC, map e p = p) ∨ (∀ p : ArcLogShell orhdC, map e p = conj p) := by
  rcases OneParam.map_eq_or e with h | h
  · exact Or.inl fun p => ext (Prod.ext rfl (h _))
  · exact Or.inr fun p => ext (Prod.ext rfl (h _))

end ArcLogShell

end Aut

/-! ### `TM^⊢` -/

namespace TMVdash

/-- **The archimedean mono-analytic log-shell `I(D⊢_v)` of an object `D⊢_v` of `TM^⊢`**
(IUT III, Proposition 1.2 (vii)). -/
abbrev logShell (T : TMVdash) : Type := ArcLogShell T.M

namespace Iso

variable {X Y Z : TMVdash}

/-- **The map of log-shells induced by an isomorphism in `TM^⊢`.** -/
def logShellMap (f : X.Iso Y) : X.logShell → Y.logShell := ArcLogShell.map f.e

lemma logShellMap_refl (X : TMVdash) : (refl X).logShellMap = id :=
  funext ArcLogShell.map_refl

lemma logShellMap_trans (f : X.Iso Y) (g : Y.Iso Z) :
    (f.trans g).logShellMap = g.logShellMap ∘ f.logShellMap :=
  funext (ArcLogShell.map_trans f.e g.e)

lemma logShellMap_smul (f : X.Iso Y) (g : Multiplicative (ZMod 2)) (p : X.logShell) :
    f.logShellMap (g • p) = g • f.logShellMap p :=
  ArcLogShell.map_smul f.e g p

lemma logShellMap_conj (f : X.Iso Y) (p : X.logShell) :
    f.logShellMap (ArcLogShell.conj p) = ArcLogShell.conj (f.logShellMap p) := rfl

/-- **Automorphisms in `TM^⊢` act on the log-shell through `ℤ/2`**: trivially or by the
automorphism of order 2. -/
theorem logShellMap_eq_or (f : X.Iso X) :
    (∀ p, f.logShellMap p = p) ∨ (∀ p, f.logShellMap p = ArcLogShell.conj p) := by
  obtain ⟨ψ⟩ := X.iso_orhd
  have key : ∀ p : X.logShell, f.logShellMap p =
      ArcLogShell.map ψ.symm (ArcLogShell.map ((ψ.symm.trans f.e).trans ψ)
        (ArcLogShell.map ψ p)) := by
    intro p
    change ArcLogShell.map f.e p = _
    rw [ArcLogShell.map_trans, ArcLogShell.map_trans, ArcLogShell.map_symm_map,
      ArcLogShell.map_symm_map]
  rcases ArcLogShell.map_eq_or ((ψ.symm.trans f.e).trans ψ) with h | h
  · exact Or.inl fun p => by rw [key, h, ArcLogShell.map_symm_map]
  · exact Or.inr fun p => by
      rw [key, h, ← ArcLogShell.map_conj, ArcLogShell.map_symm_map]

/-- **Complex conjugation, an automorphism of `(O^▷_ℂ, (0, 1])`, acts on the log-shell as the
automorphism of order 2.** -/
theorem logShellMap_tmIsoOfConj :
    (tmIsoOfConj (starRingEnd ℂ) (Or.inr rfl)).logShellMap = ArcLogShell.conj :=
  funext fun _ => ArcLogShell.ext (Prod.ext rfl
    (OneParam.map_eq_neg_of_conj _ (fun z => tmCoord_tmIsoOfConj _ _ z) _))

end Iso

end TMVdash

/-! ### As a functor of the `D⊢`-prime-strip -/

namespace DVdashStrip

variable {D : InitialThetaData.{0}}

/-- **The archimedean log-shell `I(D⊢_v)` of a `D⊢`-prime-strip** at `v ∈ V^arc`. -/
abbrev arcLogShell (P : DVdashStrip D) (v : Varc D) : Type := (P.arc v).T.logShell

variable (D) in
/-- **The archimedean log-shells as a functor of the `D⊢`-prime-strip** (IUT III,
Proposition 1.2 (vii)), on the groupoid `DVdashStrip.groupoid`: an isomorphism of strips acts
through its `TM^⊢`-component at `v`. -/
def arcLogShellFunctor (v : Varc D) : DVdashStrip D ⥤ Type where
  obj P := P.arcLogShell v
  map a := TypeCat.ofHom (a.2 v).logShellMap
  map_id _ := ConcreteCategory.hom_ext _ _ fun x =>
    congrFun (TMVdash.Iso.logShellMap_refl _) x
  map_comp a b := ConcreteCategory.hom_ext _ _ fun x =>
    congrFun (TMVdash.Iso.logShellMap_trans (a.2 v) (b.2 v)) x

lemma arcLogShellFunctor_map_apply (v : Varc D) {P Q : DVdashStrip D} (a : P ⟶ Q)
    (x : P.arcLogShell v) : (arcLogShellFunctor D v).map a x = (a.2 v).logShellMap x := rfl

/-- **The functor is `ℤ/2`-equivariant** (the `V^arc` factor of the (Ind2)-group commutes with
the (Ind1)-action of isomorphisms of strips). -/
lemma arcLogShellFunctor_map_smul (v : Varc D) {P Q : DVdashStrip D} (a : P ⟶ Q)
    (g : Multiplicative (ZMod 2)) (x : P.arcLogShell v) :
    @Eq (Q.arcLogShell v) ((arcLogShellFunctor D v).map a (g • x))
      (g • (show Q.arcLogShell v from (arcLogShellFunctor D v).map a x)) :=
  TMVdash.Iso.logShellMap_smul _ g x

/-- **Automorphisms of a `D⊢`-prime-strip act on the archimedean log-shells through `ℤ/2`.** -/
theorem arcLogShellFunctor_aut (v : Varc D) {P : DVdashStrip D} (a : P ⟶ P) :
    (∀ x : P.arcLogShell v, (arcLogShellFunctor D v).map a x = x) ∨
      (∀ x : P.arcLogShell v, (arcLogShellFunctor D v).map a x = ArcLogShell.conj x) :=
  TMVdash.Iso.logShellMap_eq_or (a.2 v)

variable (D) in
/-- **At the tautological strip `∘D⊢`, the archimedean log-shell is the closed disc of radius
`π` in `ℂ`** (IUT III, Proposition 1.2 (vii); `Iut.LogLink.Arch`), the automorphism of order 2
being complex conjugation (`ArcLogShell.conj_equivClosedBall`). -/
def arcLogShell_ofThetaData (v : Varc D) :
    (DVdashStrip.ofThetaData D).arcLogShell v ≃ Metric.closedBall (0 : ℂ) Real.pi :=
  ArcLogShell.equivClosedBall

end DVdashStrip

end PrimeStrip

end Iut.Multiradial

end
