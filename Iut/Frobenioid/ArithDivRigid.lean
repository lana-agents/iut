/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Frobenioid.GlobalGalois
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Rigidity of the arithmetic divisor monoid of a number field (MR30 Phase I, WP-H2c)

The divisor step of the proof of IUT I, Corollary 5.3 (i) (`references/iut1.txt`, l.8801–8846)
for the global model Frobenioids (`Multiradial/Theater/NFBridge.lean`). Here `Φ^gp(K)` is the
group `ArithDivG K` of arithmetic divisors of [FrdI], Example 6.3 (`Frobenioid/GlobalGalois.lean`):
an invertible fractional ideal (the finite part) and a real number at each archimedean place.
`Φ(K) = effG K` is the cone of effective divisors and `divG K : K^× → Φ^gp(K)` is the principal
divisor `x ↦ ((x), −log|x|_v)`.

## Main results

* **`ArithDiv.isIntegral_of_divG`**: let `ρ` be an additive endomorphism of `Φ^gp(K)` that maps
  `Φ(K)` into `Φ(K)`. If `ρ(div x) = div y` and `x` is an algebraic integer, then so is `y`.
  (`ρ` maps divisors supported at the archimedean places to such divisors: they are divisible in
  `Φ(K)`, `ArithDiv.fst_rho_arch`.)
* **`ArithDiv.eq_of_fixes_divG`**: an additive automorphism `ρ` of `Φ^gp(K)` with
  `ρ(Φ(K)) = Φ(K)` that fixes every principal divisor is the identity.

  Proof. Write `ρ(0, s) = (0, T s)` at the archimedean places.
  * For an integer `x ≠ 0`, the divisors `div x + (0, s)` that are effective are exactly those
    with `s ≥ log|x|`. Comparing with `ρ` gives `T(log|x|) = log|x|`, and so `T` fixes
    `log|x|` for all `x ∈ K^×`.
  * These vectors are dense in `ℝ^{V_∞(K)}` (weak approximation at the archimedean places,
    Mathlib's `InfinitePlace.denseRange_algebraMap_pi`), and `T` is monotone, so `T = id`.
  * Finally `x ∈ I⁻¹` iff `div x + (I, t) + (0, s)` is effective for large `s`. Hence `ρ` fixes
    finite parts (fractional ideals are determined by their elements), and then the archimedean
    coordinates too.

The inputs are Mathlib theorems only; there are no named hypotheses.
-/

noncomputable section

namespace Iut

namespace Frobenioid

namespace ArithDiv

open NumberField FractionalIdeal

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

/-! ### Notation -/

/-- The finite part of a divisor, an invertible fractional ideal. -/
abbrev fin (D : ArithDivG K) : (FI K)ˣ := Additive.toMul D.1

/-- The divisor `(0, s)` supported at the archimedean places. -/
def arch (s : InfinitePlace K → ℝ) : ArithDivG K := (0, s)

@[simp] lemma arch_fst (s : InfinitePlace K → ℝ) : (arch s).1 = 0 := rfl
@[simp] lemma arch_snd (s : InfinitePlace K → ℝ) : (arch s).2 = s := rfl

lemma arch_add (s t : InfinitePlace K → ℝ) : arch s + arch t = arch (s + t) :=
  Prod.ext (add_zero _) rfl

lemma arch_nsmul (n : ℕ) (s : InfinitePlace K → ℝ) : n • arch s = arch (n • s) :=
  Prod.ext (nsmul_zero _) rfl

lemma arch_mem_effG {s : InfinitePlace K → ℝ} : arch s ∈ effG K ↔ 0 ≤ s := by
  rw [mem_effG]
  exact ⟨fun h v => h.2 v, fun h => ⟨le_of_eq (by simp [arch]), fun v => h v⟩⟩

@[simp] lemma fin_add (D D' : ArithDivG K) : fin (D + D') = fin D * fin D' := rfl

@[simp] lemma fin_arch (s : InfinitePlace K → ℝ) : fin (arch s) = 1 := rfl

lemma fin_divG (x : Kˣ) : (fin (divG K (Additive.ofMul x)) : FI K) = spanSingleton _ (x : K) :=
  rfl

/-- The vector `(log|x|_v)_v`. -/
def logv (x : K) : InfinitePlace K → ℝ := fun v => Real.log (v x)

lemma divG_snd_eq (x : Kˣ) : (divG K (Additive.ofMul x)).2 = -logv (x : K) := by
  funext v
  rw [divG_snd]
  rfl

omit [NumberField K] in
lemma logv_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : logv (x * y) = logv x + logv y := by
  funext v
  simp only [logv, map_mul, Pi.add_apply]
  exact Real.log_mul ((v.pos_iff.2 hx).ne') ((v.pos_iff.2 hy).ne')

lemma spanSingleton_le_one_iff_isIntegral (x : K) :
    spanSingleton (𝓞 K)⁰ x ≤ 1 ↔ IsIntegral ℤ x := by
  rw [spanSingleton_le_iff_mem, mem_one_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact a.isIntegral_coe
  · intro h
    exact ⟨⟨x, h⟩, rfl⟩

/-- `x ∈ Φ(K)` iff the finite part is integral and the archimedean part is nonnegative. -/
lemma mem_effG_iff (D : ArithDivG K) : D ∈ effG K ↔ (fin D : FI K) ≤ 1 ∧ 0 ≤ D.2 :=
  ⟨fun h => ⟨h.1, fun v => h.2 v⟩, fun h => ⟨h.1, fun v => h.2 v⟩⟩

/-! ### Divisible effective divisors have trivial finite part -/

/-- An integral fractional ideal that is an `n`-th power of an integral one for every `n ≥ 1`
is `1` (compare absolute norms). -/
lemma eq_one_of_forall_pow {J : (FI K)ˣ} (hJ : (J : FI K) ≤ 1)
    (h : ∀ n : ℕ, 0 < n → ∃ J' : (FI K)ˣ, (J' : FI K) ≤ 1 ∧ J = J' ^ n) : J = 1 := by
  obtain ⟨I, hI⟩ := le_one_iff_exists_coeIdeal.1 hJ
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    rw [coeIdeal_bot] at hI
    exact J.ne_zero hI.symm
  have hN : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (Ideal.absNorm_ne_zero_of_nonZeroDivisors
    ⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩)
  obtain ⟨J', hJ', e⟩ := h (Ideal.absNorm I) hN
  obtain ⟨I', hI'⟩ := le_one_iff_exists_coeIdeal.1 hJ'
  have hI'0 : I' ≠ ⊥ := by
    rintro rfl
    rw [coeIdeal_bot] at hI'
    exact J'.ne_zero hI'.symm
  have hnorm : (Ideal.absNorm I : ℚ) = (Ideal.absNorm I' : ℚ) ^ Ideal.absNorm I := by
    have := congrArg (fun A : (FI K)ˣ => absNorm (A : FI K)) e
    simp only [Units.val_pow_eq_pow_val, map_pow] at this
    rw [← hI, ← hI', coeIdeal_absNorm, coeIdeal_absNorm] at this
    exact this
  have hnorm' : Ideal.absNorm I = Ideal.absNorm I' ^ Ideal.absNorm I := by exact_mod_cast hnorm
  have h1 : Ideal.absNorm I' = 1 := by
    by_contra hne
    have h2 : 2 ≤ Ideal.absNorm I' := by
      have : Ideal.absNorm I' ≠ 0 := Ideal.absNorm_ne_zero_of_nonZeroDivisors
        ⟨I', mem_nonZeroDivisors_of_ne_zero hI'0⟩
      omega
    have h3 := Nat.lt_two_pow_self (n := Ideal.absNorm I)
    have h4 := Nat.pow_le_pow_left h2 (Ideal.absNorm I)
    omega
  rw [Ideal.absNorm_eq_one_iff] at h1
  have hJ'1 : J' = 1 := Units.ext (by rw [← hI', h1, coeIdeal_top]; rfl)
  rw [e, hJ'1, one_pow]

section Hom

variable (ρ : ArithDivG K →+ ArithDivG K) (hpos : ∀ D, D ∈ effG K → ρ D ∈ effG K)

include hpos in
/-- `ρ` maps an archimedean divisor `(0, s)`, `s ≥ 0`, to a divisor with trivial finite part:
`(0, s)` is divisible in `Φ(K)`. -/
lemma fin_rho_arch_of_nonneg {s : InfinitePlace K → ℝ} (hs : 0 ≤ s) : fin (ρ (arch s)) = 1 := by
  refine eq_one_of_forall_pow (hpos _ (arch_mem_effG.2 hs)).1 fun n hn => ?_
  refine ⟨fin (ρ (arch ((n : ℝ)⁻¹ • s))), (hpos _ (arch_mem_effG.2 fun v => ?_)).1, ?_⟩
  · exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (hs v)
  · have e : arch s = n • arch ((n : ℝ)⁻¹ • s) := by
      rw [arch_nsmul]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hn.ne'),
        one_smul]
    rw [e, map_nsmul]
    rfl

include hpos in
/-- `ρ (0, s)` has trivial finite part for every `s`. -/
lemma fst_rho_arch (s : InfinitePlace K → ℝ) : (ρ (arch s)).1 = 0 := by
  have e : arch s = arch (fun v => max (s v) 0) - arch (fun v => max (-s v) 0) :=
    Prod.ext (sub_zero _).symm (funext fun v => (max_zero_sub_max_neg_zero_eq_self (s v)).symm)
  have h1 := fin_rho_arch_of_nonneg ρ hpos (s := fun v => max (s v) 0) fun v => le_max_right _ _
  have h2 := fin_rho_arch_of_nonneg ρ hpos (s := fun v => max (-s v) 0) fun v => le_max_right _ _
  rw [e, map_sub]
  change Additive.ofMul (fin (ρ _ - ρ _)) = 0
  change Additive.ofMul (fin (ρ _) / fin (ρ _)) = 0
  rw [h1, h2, _root_.div_one]
  rfl

/-- The archimedean part `T` of `ρ`: `ρ(0, s) = (0, T s)`. -/
def archPart : (InfinitePlace K → ℝ) →+ (InfinitePlace K → ℝ) :=
  (AddMonoidHom.snd _ _).comp (ρ.comp (AddMonoidHom.inr _ _))

include hpos in
lemma rho_arch (s : InfinitePlace K → ℝ) : ρ (arch s) = arch (archPart ρ s) :=
  Prod.ext (fst_rho_arch ρ hpos s) rfl

include hpos in
lemma archPart_nonneg {s : InfinitePlace K → ℝ} (hs : 0 ≤ s) : 0 ≤ archPart ρ s := by
  have := hpos _ (arch_mem_effG.2 hs)
  rw [rho_arch ρ hpos] at this
  exact arch_mem_effG.1 this

include hpos in
lemma archPart_mono {s t : InfinitePlace K → ℝ} (h : s ≤ t) : archPart ρ s ≤ archPart ρ t := by
  have := archPart_nonneg ρ hpos (s := t - s) (sub_nonneg.2 h)
  rw [map_sub] at this
  exact sub_nonneg.1 this

/-! ### Integrality -/

include hpos in
/-- **`ρ` preserves integrality**: if `ρ(div x) = div y` and `x` is an algebraic integer, so is
`y`. -/
theorem isIntegral_of_divG {x y : Kˣ}
    (hxy : ρ (divG K (Additive.ofMul x)) = divG K (Additive.ofMul y)) (hx : IsIntegral ℤ (x : K)) :
    IsIntegral ℤ (y : K) := by
  set s : InfinitePlace K → ℝ := fun v => |logv (x : K) v|
  have hD : divG K (Additive.ofMul x) + arch s ∈ effG K := by
    rw [mem_effG_iff]
    refine ⟨?_, fun v => ?_⟩
    · rw [fin_add, fin_arch, mul_one, fin_divG]
      exact (spanSingleton_le_one_iff_isIntegral _).2 hx
    · change 0 ≤ (divG K (Additive.ofMul x)).2 v + s v
      rw [divG_snd_eq]
      simp only [Pi.neg_apply, s]
      linarith [le_abs_self (logv (x : K) v)]
  have h := hpos _ hD
  rw [map_add, hxy, rho_arch ρ hpos, mem_effG_iff, fin_add, fin_arch, mul_one, fin_divG] at h
  exact (spanSingleton_le_one_iff_isIntegral _).1 h.1

/-! ### The archimedean part is the identity -/

variable (hdiv : ∀ b, ρ (divG K b) = divG K b)

include hpos hdiv in
/-- For an integer `x ≠ 0`, `T(log|x|) ≥ log|x|`: `div x + (0, log|x|)` is effective. -/
lemma logv_le_archPart {x : Kˣ} (hx : IsIntegral ℤ (x : K)) :
    logv (x : K) ≤ archPart ρ (logv (x : K)) := by
  have hD : divG K (Additive.ofMul x) + arch (logv (x : K)) ∈ effG K := by
    rw [mem_effG_iff]
    refine ⟨?_, ?_⟩
    · rw [fin_add, fin_arch, mul_one, fin_divG]
      exact (spanSingleton_le_one_iff_isIntegral _).2 hx
    · change 0 ≤ (divG K (Additive.ofMul x)).2 + logv (x : K)
      rw [divG_snd_eq, neg_add_cancel]
  have h := hpos _ hD
  rw [map_add, rho_arch ρ hpos, hdiv, mem_effG_iff] at h
  intro v
  have := h.2 v
  change 0 ≤ (divG K (Additive.ofMul x)).2 v + archPart ρ (logv (x : K)) v at this
  rw [divG_snd_eq] at this
  simp only [Pi.neg_apply] at this
  linarith

end Hom

/-- **Weak approximation**: the vectors `(log|x|_v)_v`, `x ∈ K^×`, are dense in `ℝ^{V_∞(K)}`. -/
lemma exists_logv_near (t : InfinitePlace K → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : K, x ≠ 0 ∧ ∀ v, |logv x v - t v| < ε := by
  let U : Set ((v : InfinitePlace K) → WithAbs v.1) :=
    ⋂ v, (fun z => ‖z v‖) ⁻¹' Set.Ioo (Real.exp (t v - ε)) (Real.exp (t v + ε))
  have hU : IsOpen U := isOpen_iInter_of_finite fun v =>
    isOpen_Ioo.preimage ((continuous_apply v).norm)
  have hne : U.Nonempty := by
    have hq : ∀ v : InfinitePlace K,
        ∃ q : ℚ, Real.exp (t v - ε) < q ∧ (q : ℝ) < Real.exp (t v + ε) :=
      fun v => exists_rat_btwn (Real.exp_lt_exp.2 (by linarith))
    choose q hq using hq
    refine ⟨(fun v => WithAbs.toAbs v.1 ((q v : ℚ) : K) : (v : InfinitePlace K) → WithAbs v.1),
      Set.mem_iInter.2 fun v => ?_⟩
    change ‖WithAbs.toAbs v.1 ((q v : ℚ) : K)‖ ∈ Set.Ioo (Real.exp (t v - ε)) (Real.exp (t v + ε))
    rw [WithAbs.norm_toAbs_eq]
    change v ((q v : ℚ) : K) ∈ _
    rw [InfinitePlace.map_ratCast, ← Rat.norm_cast_real, Real.norm_eq_abs,
      abs_of_pos ((Real.exp_pos _).trans (hq v).1)]
    exact hq v
  obtain ⟨x, hx⟩ := (InfinitePlace.denseRange_algebraMap_pi K).exists_mem_open hU hne
  have hxv : ∀ v : InfinitePlace K, v x ∈ Set.Ioo (Real.exp (t v - ε)) (Real.exp (t v + ε)) :=
    fun v => Set.mem_iInter.1 hx v
  have hx0 : x ≠ 0 := by
    rintro rfl
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have := (hxv v).1
    rw [map_zero] at this
    exact (Real.exp_pos _).not_gt this
  refine ⟨x, hx0, fun v => abs_sub_lt_iff.2 ⟨?_, ?_⟩⟩
  · have := Real.log_lt_log ((Real.exp_pos _).trans (hxv v).1) (hxv v).2
    rw [Real.log_exp] at this
    change Real.log (v x) - t v < ε
    linarith
  · have := Real.log_lt_log (Real.exp_pos _) (hxv v).1
    rw [Real.log_exp] at this
    change t v - Real.log (v x) < ε
    linarith

/-- A monotone additive `T` fixing every `log|x|` is the identity (`exists_logv_near`). -/
lemma eq_of_mono_of_fixes (T : (InfinitePlace K → ℝ) →+ (InfinitePlace K → ℝ)) (hmono : Monotone T)
    (hfix : ∀ x : K, x ≠ 0 → T (logv x) = logv x) (t : InfinitePlace K → ℝ) : T t = t := by
  funext v
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε => ?_)
    (le_of_forall_pos_lt_add fun ε hε => ?_)
  · obtain ⟨x, hx0, hx⟩ := exists_logv_near (t + fun _ => 2 * (ε / 3)) (by positivity : 0 < ε / 3)
    have hle : t ≤ logv x := fun w => by
      have := (abs_sub_lt_iff.1 (hx w)).2
      simp only [Pi.add_apply] at this
      linarith
    have h1 := hmono hle v
    rw [hfix x hx0] at h1
    have := (abs_sub_lt_iff.1 (hx v)).1
    simp only [Pi.add_apply] at this
    linarith
  · obtain ⟨x, hx0, hx⟩ := exists_logv_near (t - fun _ => 2 * (ε / 3)) (by positivity : 0 < ε / 3)
    have hle : logv x ≤ t := fun w => by
      have := (abs_sub_lt_iff.1 (hx w)).1
      simp only [Pi.sub_apply] at this
      linarith
    have h1 := hmono hle v
    rw [hfix x hx0] at h1
    have := (abs_sub_lt_iff.1 (hx v)).2
    simp only [Pi.sub_apply] at this
    linarith

/-! ### Automorphisms fixing the principal divisors -/

section Equiv

variable (ρ : ArithDivG K ≃+ ArithDivG K) (hpos : ∀ D, D ∈ effG K ↔ ρ D ∈ effG K)
  (hdiv : ∀ b, ρ (divG K b) = divG K b)

include hpos in
lemma symm_pos : ∀ D, D ∈ effG K → ρ.symm D ∈ effG K := fun D hD =>
  (hpos _).2 (by rwa [ρ.apply_symm_apply])

include hdiv in
lemma symm_div : ∀ b, ρ.symm (divG K b) = divG K b := fun b => by
  conv_lhs => rw [← hdiv b]
  exact ρ.symm_apply_apply _

include hpos in
lemma archPart_symm (s : InfinitePlace K → ℝ) :
    archPart ρ.toAddMonoidHom (archPart ρ.symm.toAddMonoidHom s) = s := by
  have h1 := rho_arch ρ.symm.toAddMonoidHom (symm_pos ρ hpos) s
  have h2 := rho_arch ρ.toAddMonoidHom (fun D hD => (hpos D).1 hD)
    (archPart ρ.symm.toAddMonoidHom s)
  have e : ρ (ρ.symm (arch s)) = arch s := ρ.apply_symm_apply _
  change ρ.symm (arch s) = _ at h1
  change ρ (arch _) = _ at h2
  rw [h1, h2] at e
  exact congrArg Prod.snd e

include hpos hdiv in
lemma archPart_logv_of_isIntegral {x : Kˣ} (hx : IsIntegral ℤ (x : K)) :
    archPart ρ.toAddMonoidHom (logv (x : K)) = logv (x : K) := by
  have hpos' : ∀ D, D ∈ effG K → ρ.toAddMonoidHom D ∈ effG K := fun D hD => (hpos D).1 hD
  refine le_antisymm ?_ (logv_le_archPart ρ.toAddMonoidHom hpos' hdiv hx)
  have h := logv_le_archPart ρ.symm.toAddMonoidHom (symm_pos ρ hpos) (symm_div ρ hdiv) hx
  have := archPart_mono ρ.toAddMonoidHom hpos' h
  rwa [archPart_symm ρ hpos] at this

include hpos hdiv in
lemma archPart_logv {x : K} (hx : x ≠ 0) :
    archPart ρ.toAddMonoidHom (logv x) = logv x := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 K) x
  have hb0 : algebraMap (𝓞 K) K b ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).2
      (nonZeroDivisors.ne_zero hb)
  have ha0 : algebraMap (𝓞 K) K a ≠ 0 := by
    rintro h
    rw [h, zero_div] at hx
    exact hx rfl
  have e : logv (algebraMap (𝓞 K) K a / algebraMap (𝓞 K) K b) =
      logv (algebraMap (𝓞 K) K a) - logv (algebraMap (𝓞 K) K b) := by
    have := logv_mul (div_ne_zero ha0 hb0) hb0
    rw [div_mul_cancel₀ _ hb0] at this
    rw [this]
    abel
  have hA := archPart_logv_of_isIntegral ρ hpos hdiv (x := Units.mk0 _ ha0) a.isIntegral_coe
  have hB := archPart_logv_of_isIntegral ρ hpos hdiv (x := Units.mk0 _ hb0) b.isIntegral_coe
  simp only [Units.val_mk0] at hA hB
  rw [e, map_sub, hA, hB]

include hpos hdiv in
/-- **The archimedean part of `ρ` is the identity.** -/
lemma archPart_eq (s : InfinitePlace K → ℝ) : archPart ρ.toAddMonoidHom s = s :=
  eq_of_mono_of_fixes _ (fun _ _ h => archPart_mono ρ.toAddMonoidHom (fun D hD => (hpos D).1 hD) h)
    (fun _ hx => archPart_logv ρ hpos hdiv hx) s

/-- `A ≤ I⁻¹ ↔ A I ≤ 1` for an invertible fractional ideal `I`. -/
lemma le_inv_iff (I : (FI K)ˣ) (A : FI K) : A ≤ ((I⁻¹ : (FI K)ˣ) : FI K) ↔ A * I ≤ 1 := by
  constructor
  · intro h
    calc A * I ≤ ((I⁻¹ : (FI K)ˣ) : FI K) * I := mul_le_mul' h le_rfl
      _ = 1 := Units.inv_mul I
  · intro h
    calc A = A * I * ((I⁻¹ : (FI K)ˣ) : FI K) := by rw [mul_assoc, Units.mul_inv, mul_one]
      _ ≤ 1 * ((I⁻¹ : (FI K)ˣ) : FI K) := mul_le_mul' h le_rfl
      _ = _ := one_mul _

/-- `div x + E + (0, s)` is effective iff `(x) E_fin ≤ 1`, for `s` large. -/
lemma mem_effG_add_arch (x : Kˣ) (E : ArithDivG K) (s : InfinitePlace K → ℝ)
    (hs : ∀ v, |logv (x : K) v| + |E.2 v| ≤ s v) :
    divG K (Additive.ofMul x) + E + arch s ∈ effG K ↔
      spanSingleton (𝓞 K)⁰ (x : K) * (fin E : FI K) ≤ 1 := by
  rw [mem_effG_iff, fin_add, fin_add, fin_arch, mul_one, Units.val_mul, fin_divG]
  refine ⟨fun h => h.1, fun h => ⟨h, fun v => ?_⟩⟩
  change 0 ≤ (divG K (Additive.ofMul x)).2 v + E.2 v + s v
  rw [divG_snd_eq]
  simp only [Pi.neg_apply]
  linarith [hs v, le_abs_self (logv (x : K) v), neg_abs_le (E.2 v)]

include hpos hdiv in
/-- **An automorphism of `Φ^gp(K)` preserving `Φ(K)` and fixing every principal divisor is the
identity.** -/
theorem eq_of_fixes_divG (D : ArithDivG K) : ρ D = D := by
  have harch : ∀ s, ρ (arch s) = arch s := fun s => by
    have := rho_arch ρ.toAddMonoidHom (fun D hD => (hpos D).1 hD) s
    change ρ (arch s) = _ at this
    rw [this, archPart_eq ρ hpos hdiv]
  have key : ∀ (x : Kˣ) (s : InfinitePlace K → ℝ),
      divG K (Additive.ofMul x) + D + arch s ∈ effG K ↔
        divG K (Additive.ofMul x) + ρ D + arch s ∈ effG K := fun x s => by
    rw [hpos (divG K (Additive.ofMul x) + D + arch s), map_add, map_add, hdiv, harch]
  -- the finite parts agree
  have hfin : fin (ρ D) = fin D := by
    have hinv : (((fin D)⁻¹ : (FI K)ˣ) : FI K) = (((fin (ρ D))⁻¹ : (FI K)ˣ) : FI K) := by
      ext y
      by_cases hy : y = 0
      · subst hy
        exact iff_of_true (FractionalIdeal.zero_mem _) (FractionalIdeal.zero_mem _)
      · rw [← spanSingleton_le_iff_mem, ← spanSingleton_le_iff_mem, le_inv_iff, le_inv_iff]
        set u : Kˣ := Units.mk0 y hy
        have hs : ∀ v, |logv (u : K) v| + |D.2 v| ≤
            |logv (u : K) v| + |D.2 v| + |(ρ D).2 v| := fun v => by
          linarith [abs_nonneg ((ρ D).2 v)]
        have hs' : ∀ v, |logv (u : K) v| + |(ρ D).2 v| ≤
            |logv (u : K) v| + |D.2 v| + |(ρ D).2 v| := fun v => by
          linarith [abs_nonneg (D.2 v)]
        have := key u fun v => |logv (u : K) v| + |D.2 v| + |(ρ D).2 v|
        rw [mem_effG_add_arch u D _ hs, mem_effG_add_arch u (ρ D) _ hs'] at this
        exact this
    exact (inv_inj.1 (Units.ext hinv.symm))
  -- an element `x` with `(x) D_fin ≤ 1`
  obtain ⟨a, I₀, ha, hI₀⟩ := exists_eq_spanSingleton_mul (fin D : FI K)
  have ha0 : algebraMap (𝓞 K) K a ≠ 0 :=
    (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 K) K)).2 ha
  set x : Kˣ := Units.mk0 _ ha0
  have hx : spanSingleton (𝓞 K)⁰ (x : K) * (fin D : FI K) ≤ 1 := by
    rw [Units.val_mk0, hI₀, ← mul_assoc, spanSingleton_mul_spanSingleton,
      mul_inv_cancel₀ ha0, spanSingleton_one, one_mul]
    exact coeIdeal_le_one
  have hx' : spanSingleton (𝓞 K)⁰ (x : K) * (fin (ρ D) : FI K) ≤ 1 := by rwa [hfin]
  -- the archimedean parts agree
  have arch_ge : ∀ E E' : ArithDivG K,
      spanSingleton (𝓞 K)⁰ (x : K) * (fin E : FI K) ≤ 1 →
      (divG K (Additive.ofMul x) + E + arch (logv (x : K) - E.2) ∈ effG K →
        divG K (Additive.ofMul x) + E' + arch (logv (x : K) - E.2) ∈ effG K) → E.2 ≤ E'.2 := by
    intro E E' hE himp v
    have hmem : divG K (Additive.ofMul x) + E + arch (logv (x : K) - E.2) ∈ effG K := by
      rw [mem_effG_iff, fin_add, fin_add, fin_arch, mul_one, Units.val_mul, fin_divG]
      refine ⟨hE, fun w => ?_⟩
      change 0 ≤ (divG K (Additive.ofMul x)).2 w + E.2 w + (logv (x : K) - E.2) w
      rw [divG_snd_eq]
      simp
    have := ((mem_effG_iff _).1 (himp hmem)).2 v
    change 0 ≤ (divG K (Additive.ofMul x)).2 v + E'.2 v + (logv (x : K) - E.2) v at this
    rw [divG_snd_eq] at this
    simp only [Pi.neg_apply, Pi.sub_apply] at this
    linarith
  have h1 : D.2 ≤ (ρ D).2 := arch_ge D (ρ D) hx (key x _).1
  have h2 : (ρ D).2 ≤ D.2 := arch_ge (ρ D) D hx' (key x _).2
  exact Prod.ext (congrArg Additive.ofMul hfin) (le_antisymm h2 h1)

end Equiv

end ArithDiv

end Frobenioid

end Iut
