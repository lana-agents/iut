/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.ModFrob.Data

/-!
# The realified Frobenioids `F^{⊛ℝ}_MOD`, `F^{⊛ℝ}_mod` (IUT III, Thm 3.11 (i)(c); WP-MOD)

IUT III, Theorem 3.11 (i)(c) asks for "natural isomorphisms between the associated global
non-realified/realified Frobenioids `F^⊛_MOD ⥲ F^⊛_mod`, `F^{⊛ℝ}_MOD ⥲ F^{⊛ℝ}_mod`"; Example 3.6
(iii): "the induced isomorphism between the respective perfections [hence also on realifications]
of `F^⊛_mod`, `F^⊛_MOD` is completely determined by this condition". The realification of a
Frobenioid is [FrdI] Proposition 5.3; for the Frobenioids of Example 3.6 (base category with one
arrow) it is described by the realified divisor monoid and the realified rational functions.

## Construction (for `M ⊆ ∏_i K_i^×` as in `ModFrob/Basic.lean`)

* **`RlfFrob M`**: objects are real divisors `d ∈ ι →₀ ℝ`; a morphism `d₁ → d₂` is a Frobenius
  degree `n` and a realified rational function `u ∈ ratR M = span_ℝ (divM M)` with
  `n · d₁ ≤ u + d₂` coordinatewise; composition `(m, u') ∘ (n, u) = (mn, u' + m u)`. This is the
  model Frobenioid on the realified monoids (as `Frobenioid.GlobalRealified` for a number field);
  it is **defined** this way, its identification with the abstract realification of [FrdI]
  Prop 5.3 is not formalised.
* **`rlfId : IdFrob M ⥤ RlfFrob M`** (`J ↦ (log r_i(J))_i`, `(n, f) ↦ (n, divM f)`) and
  **`rlfTor : TorFrob M ⥤ RlfFrob M`** (`T ↦ τ(t_T)` at a chosen point `t_T`, `(n, ψ) ↦
  (n, divM g)` where `ψ(t_{T₁}) = g · t_{T₂}`), the realification functors.
* **`rlfCompat : toTor M ⋙ rlfTor M ≅ rlfId M`** (proved): the realifications of `F^⊛_mod` and
  `F^⊛_MOD` are compatible with the equivalence `toTor` of Example 3.6 (iii). Thus the realified
  Frobenioids of `F^⊛_mod` and `F^⊛_MOD` are **the same category `RlfFrob M`** (by definition:
  their divisor and rational function monoids agree), and the realification functors agree up to
  the natural isomorphism `rlfCompat`.
* **Degrees**: `RlfObj.deg w d = Σ_i w_i d_i`; given the product formula it vanishes on `ratR M`
  (`ratR_deg_eq_zero`), so a morphism of Frobenius degree `n` satisfies `n · deg d₁ ≤ deg d₂`
  (nonnegative weights, `RlfObj.mul_deg_le`), and `deg (rlfId J) = deg J` (by definition).

For the datum (c): `FrobRlf D P j := RlfFrob (MD D P)` with `thm311_i_c_rlf` (`rlfCompat`) and
`deg_le_of_rlfHom`.

**Not done.** The uniqueness assertion of Example 3.6 (iii) (the isomorphism of realifications is
determined by inducing the identity on `F_mod^×`).
-/

noncomputable section

namespace Iut.Multiradial.ModFrob

open CategoryTheory

variable {ι : Type} {K : ι → Type} [∀ i, NormedField (K i)] (M : Subgroup (almostUnits K))

/-- **The realified rational functions** `span_ℝ {divM m | m ∈ M}`. -/
def ratR : Submodule ℝ (ι →₀ ℝ) := Submodule.span ℝ (Set.range (divM M))

lemma divM_mem_ratR (m : M) : divM M m ∈ ratR M := Submodule.subset_span ⟨m, rfl⟩

/-- An object of the realified Frobenioid: a real divisor. -/
structure RlfObj (_M : Subgroup (almostUnits K)) where
  /-- The divisor. -/
  d : ι →₀ ℝ

/-- **A morphism of the realified Frobenioid**: a Frobenius degree `n` and a realified rational
function `u` with `n · d₁ ≤ u + d₂`. -/
@[ext]
structure RlfHom (X Y : RlfObj M) where
  /-- The Frobenius degree. -/
  deg : ℕ+
  /-- The realified rational function. -/
  u : ratR M
  /-- Integrality. -/
  integral : ∀ i, ((deg : ℕ) : ℝ) * X.d i ≤ (u : ι →₀ ℝ) i + Y.d i

/-- **The realified Frobenioid `F^{⊛ℝ}`** of `F^⊛_mod` and of `F^⊛_MOD` (model on the realified
monoids). -/
abbrev RlfFrob : Type := RlfObj M

instance : Category (RlfFrob M) where
  Hom := RlfHom M
  id X := ⟨1, 0, fun i => by simp⟩
  comp {X Y Z} φ ψ := ⟨ψ.deg * φ.deg, ψ.u + ((ψ.deg : ℕ) : ℝ) • φ.u, fun i => by
      have h1 := φ.integral i
      have h2 := ψ.integral i
      have hm : (0 : ℝ) ≤ (ψ.deg : ℕ) := Nat.cast_nonneg _
      simp only [PNat.mul_coe, Nat.cast_mul, Submodule.coe_add, Submodule.coe_smul,
        Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      nlinarith⟩
  id_comp φ := RlfHom.ext (mul_one _) (by simp)
  comp_id φ := RlfHom.ext (one_mul _) (by simp)
  assoc φ ψ χ := RlfHom.ext (mul_assoc _ _ _).symm (by
    apply Subtype.ext
    simp only [PNat.mul_coe, Nat.cast_mul, Submodule.coe_add, Submodule.coe_smul, smul_add,
      mul_smul]
    abel)

namespace RlfFrob

variable {M}

@[ext] lemma hom_ext {X Y : RlfFrob M} {φ ψ : X ⟶ Y} (h₁ : φ.deg = ψ.deg) (h₂ : φ.u = ψ.u) :
    φ = ψ :=
  RlfHom.ext h₁ h₂

@[simp] lemma id_deg (X : RlfFrob M) : RlfHom.deg (𝟙 X) = 1 := rfl
@[simp] lemma id_u (X : RlfFrob M) : RlfHom.u (𝟙 X) = 0 := rfl
@[simp] lemma comp_deg {X Y Z : RlfFrob M} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    RlfHom.deg (φ ≫ ψ) = ψ.deg * φ.deg := rfl
@[simp] lemma comp_u {X Y Z : RlfFrob M} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    RlfHom.u (φ ≫ ψ) = ψ.u + ((ψ.deg : ℕ) : ℝ) • φ.u := rfl

end RlfFrob

/-! ### The realification functors -/

/-- **Realification of `F^⊛_mod`**: `J ↦ (log r_i(J))_i`, `(n, f) ↦ (n, divM f)`. -/
def rlfId : IdFrob M ⥤ RlfFrob M where
  obj J := ⟨IdObj.logRad J⟩
  map {J₁ J₂} φ := ⟨φ.deg, ⟨divM M φ.f, divM_mem_ratR M φ.f⟩, fun i => by
    have h := (IdObj.integral_iff (M := M) J₁ J₂ _ φ.f).1 φ.integral i
    have h1 := J₁.rad_pos i
    have hlog := Real.log_le_log (mul_pos (norm_units_pos (coord M φ.f i)) (pow_pos h1 _)) h
    rw [Real.log_mul (norm_units_pos _).ne' (pow_pos h1 _).ne', Real.log_pow] at hlog
    change ((φ.deg : ℕ) : ℝ) * J₁.logRad i ≤ divM M φ.f i + J₂.logRad i
    rw [divM_apply, IdObj.logRad_apply, IdObj.logRad_apply]
    simp only [nlog]
    linarith⟩
  map_id J := RlfFrob.hom_ext rfl (Subtype.ext (divM_one M))
  map_comp {J₁ J₂ J₃} φ ψ := RlfFrob.hom_ext rfl (Subtype.ext (by
    change divM M (ψ.f * φ.f ^ (ψ.deg : ℕ)) = divM M ψ.f + ((ψ.deg : ℕ) : ℝ) • divM M φ.f
    rw [divM_mul, divM_pow, Nat.cast_smul_eq_nsmul]))

variable {M} in
/-- The chosen point of a torsor. -/
def TorObj.pt (T : TorObj M) : T.T := T.nonempty.some

variable {M} in
/-- The element `g` with `ψ(t_{T₁}) = g · t_{T₂}`. -/
def TorHom.g {T₁ T₂ : TorFrob M} (φ : T₁ ⟶ T₂) : M := (T₂.trans T₂.pt (φ.ψ T₁.pt)).choose

variable {M} in
lemma TorHom.g_spec {T₁ T₂ : TorFrob M} (φ : T₁ ⟶ T₂) : φ.g • T₂.pt = φ.ψ T₁.pt :=
  (T₂.trans T₂.pt (φ.ψ T₁.pt)).choose_spec

variable {M} in
lemma TorHom.g_eq {T₁ T₂ : TorFrob M} (φ : T₁ ⟶ T₂) {g : M} (h : g • T₂.pt = φ.ψ T₁.pt) :
    φ.g = g :=
  TorObj.smul_left_injective T₂ T₂.pt ((TorHom.g_spec φ).trans h.symm)

/-- **Realification of `F^⊛_MOD`**: `T ↦ τ(t_T)`, `(n, ψ) ↦ (n, divM g)` with
`ψ(t_{T₁}) = g · t_{T₂}`. -/
def rlfTor : TorFrob M ⥤ RlfFrob M where
  obj T := ⟨T.τ T.pt⟩
  map {T₁ T₂} φ := ⟨φ.deg, ⟨divM M φ.g, divM_mem_ratR M φ.g⟩, fun i => by
    have h := φ.integral T₁.pt i
    rw [← TorHom.g_spec φ, T₂.τ_smul] at h
    exact h⟩
  map_id T := RlfFrob.hom_ext rfl (Subtype.ext (by
    change divM M (TorHom.g (𝟙 T)) = 0
    rw [TorHom.g_eq (𝟙 T) (g := 1) (by rw [one_smul]; rfl), divM_one]))
  map_comp {T₁ T₂ T₃} φ ψ := RlfFrob.hom_ext rfl (Subtype.ext (by
    change divM M (TorHom.g (φ ≫ ψ)) = divM M ψ.g + ((ψ.deg : ℕ) : ℝ) • divM M φ.g
    have h : (φ.g ^ (ψ.deg : ℕ) * ψ.g) • T₃.pt = (φ ≫ ψ).ψ T₁.pt := by
      rw [mul_smul, TorHom.g_spec ψ, ← ψ.ψ_smul, TorHom.g_spec φ]
      rfl
    rw [TorHom.g_eq (φ ≫ ψ) h, divM_mul, divM_pow, Nat.cast_smul_eq_nsmul, add_comm]))

/-- **The realifications of `F^⊛_mod` and `F^⊛_MOD` agree** (up to natural isomorphism) along
the equivalence `toTor` of Example 3.6 (iii): the component at `J` is `(1, divM t_J)`. -/
def rlfCompat : toTor M ⋙ rlfTor M ≅ rlfId M :=
  NatIso.ofComponents
    (fun J => {
      hom := ⟨1, ⟨divM M ((toTor M).obj J).pt, divM_mem_ratR M _⟩, fun i => by
        change ((1 : ℕ) : ℝ) * (divM M ((toTor M).obj J).pt + J.logRad) i ≤
          divM M ((toTor M).obj J).pt i + J.logRad i
        rw [Nat.cast_one, one_mul, Finsupp.add_apply]⟩
      inv := ⟨1, ⟨-divM M ((toTor M).obj J).pt, neg_mem (divM_mem_ratR M _)⟩, fun i => by
        change ((1 : ℕ) : ℝ) * J.logRad i ≤ (-divM M ((toTor M).obj J).pt) i +
          (divM M ((toTor M).obj J).pt + J.logRad) i
        rw [Nat.cast_one, one_mul, Finsupp.add_apply, Finsupp.neg_apply]
        linarith⟩
      hom_inv_id := RlfFrob.hom_ext rfl (Subtype.ext (by
        change (-divM M ((toTor M).obj J).pt) + ((1 : ℕ) : ℝ) • divM M ((toTor M).obj J).pt = 0
        rw [Nat.cast_one, one_smul, neg_add_cancel]))
      inv_hom_id := RlfFrob.hom_ext rfl (Subtype.ext (by
        change divM M ((toTor M).obj J).pt + ((1 : ℕ) : ℝ) • (-divM M ((toTor M).obj J).pt) = 0
        rw [Nat.cast_one, one_smul, add_neg_cancel])) })
    (fun {J₁ J₂} φ => RlfFrob.hom_ext (by
      change (1 : ℕ+) * φ.deg = φ.deg * 1
      rw [one_mul, mul_one]) (Subtype.ext (by
      set s₁ : M := ((toTor M).obj J₁).pt
      set s₂ : M := ((toTor M).obj J₂).pt
      have hg : ((toTor M).map φ).g = φ.f * s₁ ^ (φ.deg : ℕ) * s₂⁻¹ := by
        refine TorHom.g_eq _ ?_
        change φ.f * s₁ ^ (φ.deg : ℕ) * s₂⁻¹ * s₂ = φ.f * s₁ ^ (φ.deg : ℕ)
        rw [inv_mul_cancel_right]
      change divM M s₂ + ((1 : ℕ) : ℝ) • divM M ((toTor M).map φ).g =
        divM M φ.f + ((φ.deg : ℕ) : ℝ) • divM M s₁
      have hinv : divM M s₂⁻¹ = -divM M s₂ := by
        rw [eq_neg_iff_add_eq_zero, ← divM_mul, inv_mul_cancel, divM_one]
      rw [hg, divM_mul, divM_mul, divM_pow, hinv, Nat.cast_one, one_smul,
        Nat.cast_smul_eq_nsmul]
      abel)))

/-! ### Degrees of the realified Frobenioid -/

variable (w : ι → ℝ)

/-- The global degree of a realified object: `Σ_i w_i d_i`. -/
def RlfObj.deg {M : Subgroup (almostUnits K)} (X : RlfObj M) : ℝ := X.d.sum fun i a => w i * a

/-- The degree as a linear functional. -/
def degLin : (ι →₀ ℝ) →ₗ[ℝ] ℝ where
  toFun d := d.sum fun i a => w i * a
  map_add' a b := sum_weight_add w a b
  map_smul' c a := by
    simp only [RingHom.id_apply, smul_eq_mul]
    rw [Finsupp.sum_smul_index' (fun i => mul_zero _), Finsupp.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- **The degree vanishes on the realified rational functions** (product formula). -/
theorem ratR_deg_eq_zero (hP : ProductFormula M w) {u : ι →₀ ℝ} (hu : u ∈ ratR M) :
    u.sum (fun i a => w i * a) = 0 := by
  change degLin w u = 0
  refine Submodule.span_induction (p := fun u _ => degLin w u = 0) ?_ (map_zero _) ?_ ?_ hu
  · rintro _ ⟨m, rfl⟩
    exact hP m
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [map_smul, hx, smul_zero]

/-- **Degrees along morphisms of the realified Frobenioid**: `n · deg d₁ ≤ deg d₂` (product
formula, nonnegative weights). -/
theorem RlfObj.mul_deg_le (hP : ProductFormula M w) (hw : ∀ i, 0 ≤ w i) {X Y : RlfFrob M}
    (φ : X ⟶ Y) : ((φ.deg : ℕ) : ℝ) * RlfObj.deg w X ≤ RlfObj.deg w Y := by
  have h := sum_weight_le w hw (a := ((φ.deg : ℕ) • X.d)) (b := (φ.u : ι →₀ ℝ) + Y.d) fun i => by
    rw [Finsupp.smul_apply, nsmul_eq_mul, Finsupp.add_apply]
    exact φ.integral i
  rw [sum_weight_smul, sum_weight_add, ratR_deg_eq_zero M w hP φ.u.2, zero_add] at h
  exact h

/-- The realification of `F^⊛_mod` preserves global degrees (by definition). -/
theorem deg_rlfId (J : IdFrob M) : RlfObj.deg w ((rlfId M).obj J) = IdObj.deg w J := rfl

/-! ### The datum (c) -/

variable {D : InitialThetaData.{0}}

variable (D) in
/-- **`F^{⊛ℝ}_MOD(∘HT)_j = F^{⊛ℝ}_mod(∘HT)_j`** for the datum (c) and the label `j` (the model
Frobenioid on the realified monoids; the same category for both, by definition). -/
@[nolint unusedArguments]
abbrev FrobRlf (P : Input D) (_j : Fin (lstar D)) : Type := RlfFrob (MD D P)

/-- **IUT III, Theorem 3.11 (i)(c), the realified line**, for the datum (c): the realification
functors of `F^⊛_mod` and `F^⊛_MOD` into `F^{⊛ℝ}` are compatible, up to natural isomorphism,
with the equivalence `thm311_i_c` (`rlfCompat`, proved). -/
def thm311_i_c_rlf (P : Input D) (j : Fin (lstar D)) :
    (thm311_i_c D P j).functor ⋙ (rlfTor (MD D P) : _ ⥤ FrobRlf D P j) ≅ rlfId (MD D P) :=
  rlfCompat (MD D P)

/-- **Degrees along morphisms of `F^{⊛ℝ}` of the datum (c)** (from the product formula
`productFormula_MD`). -/
theorem deg_le_of_rlfHom (P : Input D) (j : Fin (lstar D)) {X Y : FrobRlf D P j} (φ : X ⟶ Y) :
    ((φ.deg : ℕ) : ℝ) * RlfObj.deg (weight D) X ≤ RlfObj.deg (weight D) Y :=
  RlfObj.mul_deg_le (MD D P) (weight D) (productFormula_MD P) weight_nonneg φ

end Iut.Multiradial.ModFrob
