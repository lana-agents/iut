/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EqToHom

/-!
# `F^⊛_MOD` and `F^⊛_mod` of a group of local units (IUT III, Example 3.6; MR30 WP-MOD)

IUT III, Example 3.6 (`references/iut3.txt` l.6003–6150) builds two Frobenioids from the number
field `F_mod` *together with its local fields* `K_v`, `v ∈ V`:

* (i) (*rational function torsor version*) "For each `v ∈ V`, the valuation on `K_v` determined
  by `v` determines a group homomorphism `β_v : F_mod^× → K_v^×/O^×_{K_v}` [...]. An object
  `T = (T, {t_v}_{v∈V})` of `F^⊛_MOD` consists of a collection of data (a) an `F_mod^×`-torsor `T`;
  (b) for each `v ∈ V`, a trivalization `t_v` of the torsor `T_v` obtained from `T` by executing
  the "change of structure group" operation determined by the homomorphism `β_v` subject to the
  condition that there exists an element `t ∈ T` such that `t_v` coincides with the trivialization
  of `T_v` determined by `t` for all but finitely many `v`. An elementary morphism [...] is defined
  to be an isomorphism `T_1 ⥲ T_2` of `F_mod^×`-torsors which is integral at each `v ∈ V`, i.e.,
  maps the trivialization `t_{1,v}` to an element of the `O^▷_{K_v}`-orbit of `t_{2,v}`. [...] A
  morphism [...] is defined to consist of a positive integer `n` and an elementary morphism
  `(T_1)^{⊗n} → T_2`."
* (ii) (*local fractional ideal version*) "An object `J = {J_v}_{v∈V}` of `F^⊛_mod` consists of a
  collection of "fractional ideals" `J_v ⊆ K_v` for each `v ∈ V` — i.e., a finitely generated
  nonzero `O_{K_v}`-submodule of `K_v` when `v ∈ V^non`; a positive real multiple of
  `O_{K_v} = {λ ∈ K_v | |λ| ≤ 1} ⊆ K_v` when `v ∈ V^arc` — such that `J_v = O_{K_v}` for all but
  finitely many `v`. [...] An elementary morphism `J_1 → J_2` [...] is defined to be an element
  `f ∈ F_mod^×` that is integral with respect to `J_1` and `J_2` in the sense that
  `f · J_{1,v} ⊆ J_{2,v}` for each `v ∈ V`. [...] A morphism [...] is defined to consist of a
  positive integer `n` and an elementary morphism `(J_1)^{⊗n} → J_2`."
* (iii) "By composing the isomorphisms of Frobenioids of (i) and (ii), one thus obtains a natural
  isomorphism of Frobenioids `F^⊛_mod ⥲ F^⊛_MOD` that induces the identity morphism
  `F_mod^× → F_mod^×` on the associated rational function monoids".

By IUT III, Proposition 3.7 (i), (ii), these constructions are applied to "the [number] field given
by the image `(†M^⊛_MOD)_α`" of `F_mod` in the product of the local fields. This file does the
constructions **for an arbitrary subgroup `M` of `∏_{i ∈ ι} K_i^×`** (`ι` any index set, `K_i` any
normed fields), whose elements have norm `1` at almost all `i` (`almostUnits`).

**Deviation from Prop 3.7 (ii):** the paper builds `(†F^⊛_mod)_α` from `Ψ_log(^{A,α}F_v)`, with
`J_v ⊆ I^ℚ(^{A,α}F_v)`. Here `IdFrob` is the Ex 3.6 (ii) category on the completions `K_v`, with
`O_{K_v}`, and is used in its place.

* `nlog u = −log ‖u‖`, so `β_i : M → K_i^×/O^×_{K_i}` is `m ↦ nlog (m_i)` (the units of norm `1`
  are `O^×_{K_i}`; we identify `K_i^×/O^×_{K_i}` with the value group `valGrp K i = −log ‖K_i^×‖`);
  `divM M m = (β_i(m))_i : ι →₀ ℝ`;
* **`TorFrob K M`** (Example 3.6 (i)): `M`-torsors `T` with trivialisations encoded, as in
  `Frobenioid/GlobalTorsor.lean`, by an equivariant `τ : T → (ι →₀ ℝ)` with values in the value
  groups (`τ (f • t) = divM f + τ t`; `τ t` finitely supported is the "almost all `v`" condition);
  a morphism is `(n, ψ)` with `ψ` `n`-equivariant and `n · τ₁ t ≤ τ₂ (ψ t)` coordinatewise (the
  `O^▷`-orbit condition, `O^▷ = {0 < ‖x‖ ≤ 1}`);
* **`IdFrob K M`** (Example 3.6 (ii)): families `J_i = x_i · O_{K_i}` (`x_i ∈ K_i^×`,
  `O_{K_i} = closedBall 0 1`), almost all equal to `O_{K_i}`; a morphism is `(n, f)`, `f ∈ M`, with
  `f · y_1 ⋯ y_n ∈ J_{2,i}` for all `y_k ∈ J_{1,i}` (`f · J_1^{⊗n} ⊆ J_2`);
* **`toTor : IdFrob K M ⥤ TorFrob K M`** (`J ↦` the trivial torsor `M` with
  `τ(g) = divM g + (log r_i(J))_i`, `r_i(J)` the radius of `J_i`; `(n, f) ↦ (g ↦ f · gⁿ)`), which
  is **full, faithful and essentially surjective** (`idTorEquiv`, Example 3.6 (iii) in this
  generality), **preserves Frobenius degrees** (`toTor_map_deg`, by definition) and **induces the
  identity on `M`** (`toTor_map_one`: the image of `(n, f)` sends the base point `1` to `f`; by
  definition);
* **global degrees** for weights `w : ι → ℝ`: `IdObj.deg w J = Σ_i w_i log r_i(J)` and
  `TorObj.degAt w T t = Σ_i w_i τ_i(t)`. If `M` satisfies the product formula for `w`
  (`ProductFormula`), then `TorObj.degAt` does not depend on the point of the torsor
  (`TorObj.degAt_eq`), `toTor` preserves degrees (`degAt_toTor`), and for nonnegative weights
  every morphism of Frobenius degree `n` satisfies `n · deg T₁ ≤ deg T₂` (`TorObj.mul_degAt_le`,
  `IdObj.mul_deg_le`), so isomorphic objects have the same degree (`TorObj.degAt_eq_of_iso`).
  These are proved from the product formula, which is a hypothesis here.

**Inputs.** Everything here depends only on the subgroup `M ⊆ ∏ K_i^×` and the norms of the
`K_i`. In particular `F^⊛_MOD` is built from `M` and the subquotients `K_i^×/O^×_{K_i}` only
(IUT III, Remark 3.6.1, Remark 3.10.1 (i): "the construction of `(†F^⊛_MOD)_α` only involves the
group `(†M^⊛_MOD)_α`, together with the collection of subquotients of its perfection indexed by
`V`"), whereas `F^⊛_mod` uses the local modules `J_i ⊆ K_i`.

**Deviations from the text.**
* At `v ∈ V^non` the text asks for finitely generated nonzero `O_{K_v}`-submodules of `K_v`; we take
  the principal ones `x_v · O_{K_v}`. For a discretely valued `K_v` (the case of IUT) these are the
  same, since `O_{K_v}` is a principal ideal domain; this equivalence is **not formalised** here.
  At `V^arc` the text's "positive real multiple of `O_{K_v}`" is literally `x_v · O_{K_v}` with
  `|x_v|` the multiple.
* `(J_1)^{⊗n}` is read through the products `y_1 ⋯ y_n`, `y_k ∈ J_{1,v}`; for `J_{1,v} = x · O`
  these generate `xⁿ · O`.
* Ramification: the `K_v` of IUT are the completions of `K ⊇ F_mod`, so their value groups may be
  finer than those of `F_mod` (cf. the remark in `Frobenioid/GlobalFracIdeal.lean`). Both
  categories here use the value groups of the `K_v`, exactly as the text, so the equivalence
  `idTorEquiv` holds without restriction; the comparison with the Frobenioid of arithmetic line
  bundles on `S_mod` (IUT I, Ex 5.1 (iii)) is a different statement, not made here.
-/

noncomputable section

namespace Iut.Multiradial.ModFrob

open CategoryTheory Metric
open scoped Pointwise

variable {ι : Type} (K : ι → Type) [∀ i, NormedField (K i)]

/-! ### Almost units, `β_v` and value groups -/

/-- **The units of `∏_i K_i` of norm `1` at almost all `i`** (the ambient of `M^⊛_MOD`). -/
def almostUnits : Subgroup (∀ i, (K i)ˣ) where
  carrier := {x | {i | ‖((x i : (K i)ˣ) : K i)‖ ≠ 1}.Finite}
  one_mem' := by
    change {i | ‖((1 : (K i)ˣ) : K i)‖ ≠ 1}.Finite
    simp
  mul_mem' {a b} ha hb := (ha.union hb).subset fun i hi => by
    by_contra h
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
    apply hi
    change ‖((a i * b i : (K i)ˣ) : K i)‖ = 1
    rw [Units.val_mul, norm_mul, h.1, h.2, mul_one]
  inv_mem' {a} ha := ha.subset fun i hi => by
    by_contra h
    simp only [Set.mem_setOf_eq, not_not] at h
    apply hi
    change ‖(((a i)⁻¹ : (K i)ˣ) : K i)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, h, inv_one]

variable {K}

/-- `−log ‖u‖`: the class of `u ∈ K_i^×` in `K_i^×/O^×_{K_i}`, read in the value group. -/
def nlog {i : ι} (u : (K i)ˣ) : ℝ := -Real.log ‖(u : K i)‖

lemma norm_units_pos {i : ι} (u : (K i)ˣ) : 0 < ‖(u : K i)‖ := norm_pos_iff.2 u.ne_zero

@[simp] lemma nlog_one (i : ι) : nlog (1 : (K i)ˣ) = 0 := by simp [nlog]

lemma nlog_mul {i : ι} (u v : (K i)ˣ) : nlog (u * v) = nlog u + nlog v := by
  simp only [nlog, Units.val_mul, norm_mul]
  rw [Real.log_mul (norm_units_pos u).ne' (norm_units_pos v).ne']
  ring

lemma nlog_inv {i : ι} (u : (K i)ˣ) : nlog u⁻¹ = -nlog u := by
  simp only [nlog, Units.val_inv_eq_inv_val, norm_inv, Real.log_inv]

lemma nlog_pow {i : ι} (u : (K i)ˣ) (n : ℕ) : nlog (u ^ n) = n * nlog u := by
  simp only [nlog, Units.val_pow_eq_pow_val, norm_pow, Real.log_pow]
  ring

lemma nlog_eq_zero_iff {i : ι} (u : (K i)ˣ) : nlog u = 0 ↔ ‖(u : K i)‖ = 1 := by
  constructor
  · intro h
    have h' : Real.log ‖(u : K i)‖ = 0 := by
      simp only [nlog, neg_eq_zero] at h
      exact h
    rw [← Real.exp_log (norm_units_pos u), h', Real.exp_zero]
  · intro h
    simp [nlog, h]

variable (K) in
/-- **The value group `K_i^×/O^×_{K_i} ≅ −log ‖K_i^×‖ ⊆ ℝ`.** -/
def valGrp (i : ι) : AddSubgroup ℝ where
  carrier := {t | ∃ u : (K i)ˣ, nlog u = t}
  zero_mem' := ⟨1, nlog_one i⟩
  add_mem' {a b} := by
    rintro ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨u * v, nlog_mul u v⟩
  neg_mem' {a} := by
    rintro ⟨u, rfl⟩
    exact ⟨u⁻¹, nlog_inv u⟩

lemma nlog_mem_valGrp {i : ι} (u : (K i)ˣ) : nlog u ∈ valGrp K i := ⟨u, rfl⟩

variable (M : Subgroup (almostUnits K))

/-- The `i`-th coordinate of an element of `M`. -/
def coord (m : M) (i : ι) : (K i)ˣ := ((m : almostUnits K) : ∀ i, (K i)ˣ) i

@[simp] lemma coord_one (i : ι) : coord M 1 i = 1 := rfl
@[simp] lemma coord_mul (m n : M) (i : ι) : coord M (m * n) i = coord M m i * coord M n i := rfl
@[simp] lemma coord_inv (m : M) (i : ι) : coord M m⁻¹ i = (coord M m i)⁻¹ := rfl
@[simp] lemma coord_pow (m : M) (k : ℕ) (i : ι) : coord M (m ^ k) i = coord M m i ^ k := rfl

lemma finite_coord (m : M) : {i | ‖(coord M m i : K i)‖ ≠ 1}.Finite := (m : almostUnits K).2

/-- **`(β_i(m))_i`**, the divisor of `m ∈ M` (finitely supported since `m` is an almost unit). -/
def divM (m : M) : ι →₀ ℝ :=
  Finsupp.ofSupportFinite (fun i => nlog (coord M m i)) ((finite_coord M m).subset fun _ hi =>
    fun h => hi ((nlog_eq_zero_iff _).2 h))

lemma divM_apply (m : M) (i : ι) : divM M m i = nlog (coord M m i) := rfl

@[simp] lemma divM_one : divM M 1 = 0 := Finsupp.ext fun i => by simp [divM_apply]

lemma divM_mul (m n : M) : divM M (m * n) = divM M m + divM M n :=
  Finsupp.ext fun i => by simp [divM_apply, nlog_mul]

lemma divM_pow (m : M) (k : ℕ) : divM M (m ^ k) = k • divM M m :=
  Finsupp.ext fun i => by simp [divM_apply, nlog_pow]

/-! ### `F^⊛_MOD`: the rational function torsor version (Example 3.6 (i)) -/

/-- **An object of `F^⊛_MOD`** (IUT III, Example 3.6 (i)): an `M`-torsor `T` together with the
trivialisations `t_v` of its pushouts along the `β_v`, encoded as an equivariant
`τ : T → (ι →₀ ℝ)` with values in the value groups. -/
structure TorObj where
  /-- The torsor. -/
  T : Type
  [act : MulAction M T]
  /-- A torsor is nonempty. -/
  nonempty : Nonempty T
  /-- The action is free. -/
  free : ∀ (f : M) (t : T), f • t = t → f = 1
  /-- The action is transitive. -/
  trans : ∀ t t' : T, ∃ f : M, f • t = t'
  /-- The trivialisations (`τ t i` is the coordinate of `t` in the trivialised `T_i`). -/
  τ : T → ι →₀ ℝ
  /-- The coordinates lie in `K_i^×/O^×_{K_i}`. -/
  τ_val : ∀ t i, τ t i ∈ valGrp K i
  /-- `τ_i(f·t) = β_i(f) + τ_i(t)`. -/
  τ_smul : ∀ (f : M) (t : T), τ (f • t) = divM M f + τ t

attribute [instance] TorObj.act

variable {M}

/-- **A morphism of `F^⊛_MOD`**: a Frobenius degree `n` and an integral elementary morphism
`T_1^{⊗n} → T_2`, i.e. an `n`-equivariant map, integral at every `i`. -/
@[ext]
structure TorHom (T₁ T₂ : TorObj M) where
  /-- The Frobenius degree. -/
  deg : ℕ+
  /-- The elementary morphism `T_1^{⊗n} → T_2`. -/
  ψ : T₁.T → T₂.T
  ψ_smul : ∀ (f : M) (t : T₁.T), ψ (f • t) = f ^ (deg : ℕ) • ψ t
  /-- Integrality at every `i` (`t_{1,i}^{⊗n}` goes into the `O^▷`-orbit of `t_{2,i}`). -/
  integral : ∀ (t : T₁.T) (i : ι), (deg : ℕ) * T₁.τ t i ≤ T₂.τ (ψ t) i

variable (M) in
/-- **The category `F^⊛_MOD`** of IUT III, Example 3.6 (i), built from `M`. -/
abbrev TorFrob : Type 1 := TorObj M

instance : Category (TorFrob M) where
  Hom := TorHom
  id T := ⟨1, id, fun f t => by simp, fun t _ => by simp⟩
  comp φ ψ := ⟨ψ.deg * φ.deg, ψ.ψ ∘ φ.ψ, fun f t => by
      simp only [Function.comp_apply, φ.ψ_smul, ψ.ψ_smul, PNat.mul_coe, pow_mul'],
    fun t i => by
      have h1 := φ.integral t i
      have h2 := ψ.integral (φ.ψ t) i
      have hm : (0 : ℝ) ≤ (ψ.deg : ℕ) := Nat.cast_nonneg _
      simp only [Function.comp_apply, PNat.mul_coe, Nat.cast_mul]
      calc ((ψ.deg : ℕ) : ℝ) * (φ.deg : ℕ) * _ = (ψ.deg : ℕ) * ((φ.deg : ℕ) * _) := by ring
        _ ≤ (ψ.deg : ℕ) * _ := mul_le_mul_of_nonneg_left h1 hm
        _ ≤ _ := h2⟩
  id_comp φ := TorHom.ext (mul_one _) rfl
  comp_id φ := TorHom.ext (one_mul _) rfl
  assoc φ ψ χ := TorHom.ext (mul_assoc _ _ _).symm rfl

namespace TorFrob

@[ext] lemma hom_ext {T₁ T₂ : TorFrob M} {φ ψ : T₁ ⟶ T₂} (h₁ : φ.deg = ψ.deg)
    (h₂ : φ.ψ = ψ.ψ) : φ = ψ :=
  TorHom.ext h₁ h₂

@[simp] lemma id_deg (T : TorFrob M) : TorHom.deg (𝟙 T) = 1 := rfl
@[simp] lemma id_ψ (T : TorFrob M) : TorHom.ψ (𝟙 T) = id := rfl
@[simp] lemma comp_deg {T₁ T₂ T₃ : TorFrob M} (φ : T₁ ⟶ T₂) (ψ : T₂ ⟶ T₃) :
    TorHom.deg (φ ≫ ψ) = ψ.deg * φ.deg := rfl
@[simp] lemma comp_ψ {T₁ T₂ T₃ : TorFrob M} (φ : T₁ ⟶ T₂) (ψ : T₂ ⟶ T₃) :
    TorHom.ψ (φ ≫ ψ) = ψ.ψ ∘ φ.ψ := rfl

end TorFrob

lemma TorObj.smul_left_injective (T : TorObj M) (t : T.T) :
    Function.Injective fun f : M => f • t := fun f g h => by
  have := T.free (g⁻¹ * f) t (by rw [mul_smul]; simp only at h; rw [h, inv_smul_smul])
  rw [inv_mul_eq_one] at this
  exact this.symm

/-! ### `F^⊛_mod`: the local fractional ideal version (Example 3.6 (ii)) -/

variable (K) in
/-- **An object of `F^⊛_mod`** (IUT III, Example 3.6 (ii)): local fractional ideals
`J_i = x_i · O_{K_i} ⊆ K_i` (`O_{K_i} = {λ | ‖λ‖ ≤ 1}`), equal to `O_{K_i}` for almost all `i`. -/
structure IdObj where
  /-- The local fractional ideals. -/
  J : ∀ i, Set (K i)
  /-- `J_i = x_i · O_{K_i}` for some `x_i ∈ K_i^×`. -/
  principal : ∀ i, ∃ x : (K i)ˣ, J i = (x : K i) • closedBall (0 : K i) 1
  /-- `J_i = O_{K_i}` for almost all `i`. -/
  almost : {i | J i ≠ closedBall (0 : K i) 1}.Finite

namespace IdObj

variable (J : IdObj K)

/-- The radius `r_i(J) = ‖x_i‖` of `J_i = x_i · O_{K_i}`. -/
def rad (i : ι) : ℝ := ‖((J.principal i).choose : K i)‖

lemma rad_pos (i : ι) : 0 < J.rad i := norm_units_pos _

lemma eq_closedBall (i : ι) : J.J i = closedBall 0 (J.rad i) := by
  rw [(J.principal i).choose_spec, smul_unitClosedBall]
  rfl

lemma mem_iff {i : ι} (y : K i) : y ∈ J.J i ↔ ‖y‖ ≤ J.rad i := by
  rw [eq_closedBall, mem_closedBall_zero_iff]

lemma gen_mem (i : ι) : ((J.principal i).choose : K i) ∈ J.J i := (J.mem_iff _).2 le_rfl

lemma rad_eq_norm {i : ι} (x : (K i)ˣ) (h : J.J i = (x : K i) • closedBall (0 : K i) 1) :
    J.rad i = ‖(x : K i)‖ := by
  rw [smul_unitClosedBall, eq_closedBall] at h
  have h1 : (x : K i) ∈ closedBall (0 : K i) (J.rad i) := by
    rw [h, mem_closedBall_zero_iff]
  have h2 : ((J.principal i).choose : K i) ∈ closedBall (0 : K i) ‖(x : K i)‖ := by
    rw [← h, mem_closedBall_zero_iff]
    rfl
  rw [mem_closedBall_zero_iff] at h1 h2
  exact le_antisymm h2 h1

lemma rad_eq_one_of {i : ι} (h : J.J i = closedBall (0 : K i) 1) : J.rad i = 1 :=
  (J.rad_eq_norm 1 (by rw [h, Units.val_one, one_smul])).trans norm_one

lemma log_rad_mem_valGrp (i : ι) : Real.log (J.rad i) ∈ valGrp K i :=
  ⟨((J.principal i).choose)⁻¹, by
    simp only [nlog, Units.val_inv_eq_inv_val, norm_inv, Real.log_inv, neg_neg]
    rfl⟩

lemma finite_rad : {i | Real.log (J.rad i) ≠ 0}.Finite :=
  J.almost.subset fun i hi h => hi (by rw [J.rad_eq_one_of h, Real.log_one])

/-- `(log r_i(J))_i`, the divisor of `J` (finitely supported). -/
def logRad : ι →₀ ℝ := Finsupp.ofSupportFinite (fun i => Real.log (J.rad i)) J.finite_rad

lemma logRad_apply (i : ι) : J.logRad i = Real.log (J.rad i) := rfl

end IdObj

variable (M) in
/-- **Integrality of `f ∈ M` with respect to `J_1^{⊗n}` and `J_2`**: `f · y_1 ⋯ y_n ∈ J_{2,i}` for
all `y_k ∈ J_{1,i}`, at every `i`. -/
def IdObj.Integral (J₁ J₂ : IdObj K) (n : ℕ) (f : M) : Prop :=
  ∀ (i : ι) (y : Fin n → K i), (∀ k, y k ∈ J₁.J i) → (coord M f i : K i) * ∏ k, y k ∈ J₂.J i

/-- **Integrality in terms of the radii**: `f · J_1^{⊗n} ⊆ J_2` iff `‖f_i‖ r_i(J_1)ⁿ ≤ r_i(J_2)`. -/
theorem IdObj.integral_iff (J₁ J₂ : IdObj K) (n : ℕ) (f : M) :
    J₁.Integral M J₂ n f ↔ ∀ i, ‖(coord M f i : K i)‖ * J₁.rad i ^ n ≤ J₂.rad i := by
  constructor
  · intro h i
    have := h i (fun _ => ((J₁.principal i).choose : K i)) (fun _ => J₁.gen_mem i)
    rw [J₂.mem_iff, norm_mul, Finset.prod_const, norm_pow, Finset.card_univ,
      Fintype.card_fin] at this
    exact this
  · intro h i y hy
    rw [J₂.mem_iff, norm_mul, norm_prod]
    refine le_trans ?_ (h i)
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∏ k, ‖y k‖ ≤ ∏ _k : Fin n, J₁.rad i :=
          Finset.prod_le_prod (fun k _ => norm_nonneg _) fun k _ => by
            exact (J₁.mem_iff _).1 (hy k)
      _ = J₁.rad i ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **A morphism of `F^⊛_mod`**: a Frobenius degree `n` and an element `f ∈ M` integral with
respect to `J_1^{⊗n}` and `J_2`. -/
@[ext]
structure IdHom (J₁ J₂ : IdObj K) where
  /-- The Frobenius degree. -/
  deg : ℕ+
  /-- The rational function. -/
  f : M
  /-- `f · J_1^{⊗n} ⊆ J_2`. -/
  integral : J₁.Integral M J₂ deg f

/-- **The category `F^⊛_mod`** of IUT III, Example 3.6 (ii), built from `M` (and the `K_i`). -/
@[nolint unusedArguments]
def IdFrob (_M : Subgroup (almostUnits K)) : Type := IdObj K

lemma IdObj.integral_comp {J₁ J₂ J₃ : IdObj K} {n m : ℕ} {f g : M} (hf : J₁.Integral M J₂ n f)
    (hg : J₂.Integral M J₃ m g) : J₁.Integral M J₃ (m * n) (g * f ^ m) := by
  rw [IdObj.integral_iff] at hf hg ⊢
  intro i
  have h1 := hf i
  have h2 := hg i
  have hpow : (‖(coord M f i : K i)‖ * J₁.rad i ^ n) ^ m ≤ J₂.rad i ^ m :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (pow_nonneg (J₁.rad_pos i).le _)) h1 m
  calc ‖(coord M (g * f ^ m) i : K i)‖ * J₁.rad i ^ (m * n)
      = ‖(coord M g i : K i)‖ * (‖(coord M f i : K i)‖ * J₁.rad i ^ n) ^ m := by
        simp only [coord_mul, coord_pow, Units.val_mul, Units.val_pow_eq_pow_val, norm_mul,
          norm_pow]
        ring
    _ ≤ ‖(coord M g i : K i)‖ * J₂.rad i ^ m := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ ≤ J₃.rad i := h2

instance : Category (IdFrob M) where
  Hom := IdHom
  id J := ⟨1, 1, (IdObj.integral_iff (M := M) J J 1 1).2 fun i => by simp⟩
  comp φ ψ := ⟨ψ.deg * φ.deg, ψ.f * φ.f ^ (ψ.deg : ℕ),
    IdObj.integral_comp (M := M) φ.integral ψ.integral⟩
  id_comp φ := IdHom.ext (mul_one _) (by simp)
  comp_id φ := IdHom.ext (one_mul _) (by simp)
  assoc φ ψ χ := IdHom.ext (mul_assoc _ _ _).symm (by
    simp only [PNat.mul_coe, mul_pow, ← pow_mul, mul_assoc]
    rw [Nat.mul_comm (ψ.deg : ℕ) (χ.deg : ℕ)])

namespace IdFrob

@[ext] lemma hom_ext {J₁ J₂ : IdFrob M} {φ ψ : J₁ ⟶ J₂} (h₁ : φ.deg = ψ.deg) (h₂ : φ.f = ψ.f) :
    φ = ψ :=
  IdHom.ext h₁ h₂

@[simp] lemma id_deg (J : IdFrob M) : IdHom.deg (𝟙 J) = 1 := rfl
@[simp] lemma id_f (J : IdFrob M) : IdHom.f (𝟙 J) = 1 := rfl
@[simp] lemma comp_deg {J₁ J₂ J₃ : IdFrob M} (φ : J₁ ⟶ J₂) (ψ : J₂ ⟶ J₃) :
    IdHom.deg (φ ≫ ψ) = ψ.deg * φ.deg := rfl
@[simp] lemma comp_f {J₁ J₂ J₃ : IdFrob M} (φ : J₁ ⟶ J₂) (ψ : J₂ ⟶ J₃) :
    IdHom.f (φ ≫ ψ) = ψ.f * φ.f ^ (ψ.deg : ℕ) := rfl

end IdFrob

/-! ### `F^⊛_mod ⥲ F^⊛_MOD` (Example 3.6 (iii)) -/

variable (M) in
/-- The trivial torsor `M` with `τ(g) = divM g + c`. -/
abbrev triv (c : ι →₀ ℝ) (hc : ∀ i, c i ∈ valGrp K i) : TorFrob M where
  T := M
  nonempty := ⟨1⟩
  free f t h := by simpa using h
  trans t t' := ⟨t' * t⁻¹, by simp⟩
  τ g := divM M g + c
  τ_val g i := (valGrp K i).add_mem (nlog_mem_valGrp _) (hc i)
  τ_smul f t := by
    change divM M (f * t) + c = divM M f + (divM M t + c)
    rw [divM_mul, add_assoc]

lemma triv_congr {c c' : ι →₀ ℝ} (h : c = c') (hc : ∀ i, c i ∈ valGrp K i)
    (hc' : ∀ i, c' i ∈ valGrp K i) : triv M c hc = triv M c' hc' := by
  subst h
  rfl

variable (M) in
/-- **`F^⊛_mod → F^⊛_MOD`** (IUT III, Example 3.6 (iii), in the generality of this file): `J ↦` the
trivial torsor `M` with `τ(g) = divM g + (log r_i(J))_i`; `(n, f) ↦ (n, g ↦ f · gⁿ)`. -/
def toTor : IdFrob M ⥤ TorFrob M where
  obj J := triv M (IdObj.logRad J) fun i => IdObj.log_rad_mem_valGrp J i
  map {J₁ J₂} φ := ⟨φ.deg, fun g : M => φ.f * g ^ (φ.deg : ℕ), fun f t => by
      change φ.f * (f * t) ^ (φ.deg : ℕ) = f ^ (φ.deg : ℕ) * (φ.f * t ^ (φ.deg : ℕ))
      rw [mul_pow, mul_left_comm],
    fun t i => by
      have h := (IdObj.integral_iff (M := M) J₁ J₂ _ φ.f).1 φ.integral i
      have h1 := J₁.rad_pos i
      have hlog := Real.log_le_log (mul_pos (norm_units_pos (coord M φ.f i)) (pow_pos h1 _)) h
      rw [Real.log_mul (norm_units_pos _).ne' (pow_pos h1 _).ne', Real.log_pow] at hlog
      change ((φ.deg : ℕ) : ℝ) * (divM M t i + J₁.logRad i) ≤
        divM M (φ.f * t ^ (φ.deg : ℕ)) i + J₂.logRad i
      rw [divM_mul, divM_pow, Finsupp.add_apply, Finsupp.smul_apply, divM_apply, divM_apply,
        IdObj.logRad_apply, IdObj.logRad_apply, nsmul_eq_mul]
      simp only [nlog] at hlog ⊢
      linarith⟩
  map_id J := TorFrob.hom_ext rfl (funext fun g => by
    change (1 : M) * g ^ 1 = g
    simp)
  map_comp {J₁ J₂ J₃} φ ψ := TorFrob.hom_ext rfl (funext fun g => by
    change (ψ.f * φ.f ^ (ψ.deg : ℕ)) * g ^ ((ψ.deg * φ.deg : ℕ+) : ℕ) =
      ψ.f * (φ.f * g ^ (φ.deg : ℕ)) ^ (ψ.deg : ℕ)
    rw [mul_pow, ← pow_mul, PNat.mul_coe, mul_comm (ψ.deg : ℕ), mul_assoc])

/-- **`toTor` preserves Frobenius degrees** (by definition). -/
@[simp] lemma toTor_map_deg {J₁ J₂ : IdFrob M} (φ : J₁ ⟶ J₂) :
    ((toTor M).map φ).deg = φ.deg := rfl

lemma toTor_map_ψ {J₁ J₂ : IdFrob M} (φ : J₁ ⟶ J₂) (g : M) :
    ((toTor M).map φ).ψ g = φ.f * g ^ (φ.deg : ℕ) := rfl

/-- **`toTor` induces the identity on `M`** (by definition): the image of `(n, f)` sends the base
point `1` of the trivial torsor to `f`. -/
@[simp] lemma toTor_map_one {J₁ J₂ : IdFrob M} (φ : J₁ ⟶ J₂) :
    ((toTor M).map φ).ψ (1 : M) = φ.f := by
  rw [toTor_map_ψ, one_pow, mul_one]

instance : (toTor M).Faithful where
  map_injective {J₁ J₂} φ ψ h := by
    have h1 : φ.deg = ψ.deg := congrArg TorHom.deg h
    have h2 := congrFun (congrArg TorHom.ψ h) (1 : M)
    rw [toTor_map_one, toTor_map_one] at h2
    exact IdFrob.hom_ext h1 h2

instance : (toTor M).Full where
  map_surjective {J₁ J₂} χ := by
    let f : M := χ.ψ (1 : M)
    have hψ : ∀ g : M, χ.ψ g = (f * g ^ (χ.deg : ℕ) : M) := fun g =>
      (congrArg χ.ψ (mul_one g).symm).trans
        ((χ.ψ_smul g (1 : M)).trans (mul_comm (g ^ (χ.deg : ℕ) : M) f))
    have hint : J₁.Integral M J₂ χ.deg f := by
      rw [IdObj.integral_iff]
      intro i
      have h := χ.integral (1 : M) i
      change ((χ.deg : ℕ) : ℝ) * (divM M 1 i + J₁.logRad i) ≤ divM M f i + J₂.logRad i at h
      rw [divM_one, Finsupp.zero_apply, zero_add, divM_apply, IdObj.logRad_apply,
        IdObj.logRad_apply] at h
      simp only [nlog] at h
      have h1 := J₁.rad_pos i
      rw [← Real.log_le_log_iff (mul_pos (norm_units_pos _) (pow_pos h1 _)) (J₂.rad_pos i),
        Real.log_mul (norm_units_pos _).ne' (pow_pos h1 _).ne', Real.log_pow]
      linarith
    exact ⟨⟨χ.deg, f, hint⟩, TorFrob.hom_ext rfl (funext fun g => (hψ g).symm)⟩

/-- The object of `F^⊛_mod` with divisor `c` (`J_i = u_i⁻¹ · O_{K_i}`, `nlog u_i = c_i`). -/
def IdObj.ofDiv (c : ι →₀ ℝ) (hc : ∀ i, c i ∈ valGrp K i) : IdObj K where
  J i := (((hc i).choose⁻¹ : (K i)ˣ) : K i) • closedBall (0 : K i) 1
  principal i := ⟨_, rfl⟩
  almost := c.support.finite_toSet.subset fun i hi => by
    rw [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h0
    apply hi
    have h1 : nlog (hc i).choose = 0 := (hc i).choose_spec.trans h0
    rw [smul_unitClosedBall, Units.val_inv_eq_inv_val, norm_inv,
      (nlog_eq_zero_iff _).1 h1, inv_one]

lemma IdObj.logRad_ofDiv (c : ι →₀ ℝ) (hc : ∀ i, c i ∈ valGrp K i) :
    (IdObj.ofDiv c hc).logRad = c := Finsupp.ext fun i => by
  rw [IdObj.logRad_apply, IdObj.rad_eq_norm _ _ rfl, Units.val_inv_eq_inv_val, norm_inv,
    Real.log_inv]
  exact (hc i).choose_spec

/-- Every object of `F^⊛_MOD` is isomorphic to a trivial one: `T ≅ triv (τ t₀)` via
`f ↦ f·t₀`. -/
def isoTriv (T : TorFrob M) (t₀ : T.T) : triv M (T.τ t₀) (T.τ_val t₀) ≅ T where
  hom := ⟨1, fun f => f • t₀, fun f g => by
      change (f * g) • t₀ = f ^ 1 • g • t₀
      rw [pow_one, mul_smul],
    fun f i => by
      change ((1 : ℕ) : ℝ) * (divM M f i + T.τ t₀ i) ≤ T.τ (f • t₀) i
      rw [T.τ_smul, Nat.cast_one, one_mul]
      rfl⟩
  inv := ⟨1, fun t => (T.trans t₀ t).choose, fun f t => by
      apply TorObj.smul_left_injective T t₀
      change (T.trans t₀ (f • t)).choose • t₀ = (f ^ 1 * (T.trans t₀ t).choose) • t₀
      rw [(T.trans t₀ (f • t)).choose_spec, pow_one, mul_smul, (T.trans t₀ t).choose_spec],
    fun t i => by
      have hτ : T.τ t = divM M (T.trans t₀ t).choose + T.τ t₀ := by
        conv_lhs => rw [← (T.trans t₀ t).choose_spec]
        exact T.τ_smul _ _
      change ((1 : ℕ) : ℝ) * T.τ t i ≤ divM M (T.trans t₀ t).choose i + T.τ t₀ i
      rw [hτ, Nat.cast_one, one_mul]
      rfl⟩
  hom_inv_id := TorFrob.hom_ext rfl (funext fun f => by
    apply TorObj.smul_left_injective T t₀
    exact (T.trans t₀ (f • t₀)).choose_spec)
  inv_hom_id := TorFrob.hom_ext rfl (funext fun t => (T.trans t₀ t).choose_spec)

instance : (toTor M).EssSurj where
  mem_essImage T := by
    obtain ⟨t₀⟩ := T.nonempty
    refine ⟨IdObj.ofDiv (T.τ t₀) (T.τ_val t₀), ⟨?_⟩⟩
    have h : (toTor M).obj (IdObj.ofDiv (T.τ t₀) (T.τ_val t₀)) =
        triv M (T.τ t₀) (T.τ_val t₀) :=
      triv_congr (IdObj.logRad_ofDiv _ _) (fun i => IdObj.log_rad_mem_valGrp _ i) (T.τ_val t₀)
    exact eqToIso h ≪≫ isoTriv T t₀

instance : (toTor M).IsEquivalence where

variable (M) in
/-- **IUT III, Example 3.6 (iii)** (for any `M ⊆ ∏ K_i^×` as in this file): the equivalence
`F^⊛_mod ≌ F^⊛_MOD`; it preserves Frobenius degrees (`toTor_map_deg`) and induces the identity on
`M` (`toTor_map_one`). -/
def idTorEquiv : IdFrob M ≌ TorFrob M := (toTor M).asEquivalence

/-! ### Global degrees -/

variable (w : ι → ℝ)

/-- **The global degree of an object of `F^⊛_mod`** for the weights `w`: `Σ_i w_i log r_i(J)`. -/
def IdObj.deg (J : IdObj K) : ℝ := J.logRad.sum fun i a => w i * a

variable (M) in
/-- **The product formula for `M`** with weights `w`: `Σ_i w_i β_i(m) = 0` for all `m ∈ M`. -/
def ProductFormula : Prop := ∀ m : M, (divM M m).sum (fun i a => w i * a) = 0

/-- **The global degree of an object of `F^⊛_MOD`** for the weights `w`, read at a point `t` of
the torsor: `Σ_i w_i τ_i(t)`. -/
def TorObj.degAt (T : TorObj M) (t : T.T) : ℝ := (T.τ t).sum fun i a => w i * a

lemma sum_weight_add (a b : ι →₀ ℝ) :
    (a + b).sum (fun i x => w i * x) = a.sum (fun i x => w i * x) + b.sum fun i x => w i * x :=
  Finsupp.sum_add_index' (fun _ => mul_zero _) fun _ _ _ => mul_add _ _ _

lemma sum_weight_smul (n : ℕ) (a : ι →₀ ℝ) :
    (n • a).sum (fun i x => w i * x) = n * a.sum fun i x => w i * x := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, sum_weight_add, ih]; push_cast; ring

/-- **Given the product formula, the degree of a torsor does not depend on the point.** -/
theorem TorObj.degAt_eq (hP : ProductFormula M w) (T : TorObj M) (t t' : T.T) :
    T.degAt w t = T.degAt w t' := by
  obtain ⟨f, rfl⟩ := T.trans t t'
  rw [TorObj.degAt, TorObj.degAt, T.τ_smul, sum_weight_add, hP f, zero_add]

/-- **`toTor` preserves global degrees** (given the product formula): the degree of `toTor J` at
any point is `deg J`. -/
theorem degAt_toTor (hP : ProductFormula M w) (J : IdFrob M) (g : M) :
    ((toTor M).obj J).degAt w g = J.deg w := by
  change (divM M g + J.logRad).sum (fun i a => w i * a) = _
  rw [sum_weight_add, hP g, zero_add, IdObj.deg]

lemma sum_weight_le (hw : ∀ i, 0 ≤ w i) {a b : ι →₀ ℝ} (h : ∀ i, a i ≤ b i) :
    a.sum (fun i x => w i * x) ≤ b.sum fun i x => w i * x := by
  have : (b - a).sum (fun i x => w i * x) =
      b.sum (fun i x => w i * x) - a.sum fun i x => w i * x := by
    rw [eq_sub_iff_add_eq, ← sum_weight_add, sub_add_cancel]
  have hnn : 0 ≤ (b - a).sum (fun i x => w i * x) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by rw [Finsupp.sub_apply]; linarith [h i])
  linarith

/-- **Degrees along morphisms of `F^⊛_MOD`**: for nonnegative weights, a morphism of Frobenius
degree `n` satisfies `n · deg T₁ ≤ deg T₂` (at corresponding points). -/
theorem TorObj.mul_degAt_le (hw : ∀ i, 0 ≤ w i) {T₁ T₂ : TorFrob M} (φ : T₁ ⟶ T₂) (t : T₁.T) :
    ((φ.deg : ℕ) : ℝ) * T₁.degAt w t ≤ T₂.degAt w (φ.ψ t) := by
  rw [TorObj.degAt, TorObj.degAt, ← sum_weight_smul]
  exact sum_weight_le w hw fun i => by
    rw [Finsupp.smul_apply, nsmul_eq_mul]
    exact φ.integral t i

/-- **Degrees along morphisms of `F^⊛_mod`**: given the product formula and nonnegative weights,
a morphism of Frobenius degree `n` satisfies `n · deg J₁ ≤ deg J₂`. -/
theorem IdObj.mul_deg_le (hP : ProductFormula M w) (hw : ∀ i, 0 ≤ w i) {J₁ J₂ : IdFrob M}
    (φ : J₁ ⟶ J₂) : ((φ.deg : ℕ) : ℝ) * IdObj.deg w J₁ ≤ IdObj.deg w J₂ := by
  have h := TorObj.mul_degAt_le w hw ((toTor M).map φ) (1 : M)
  rw [degAt_toTor w hP, degAt_toTor w hP] at h
  exact h

/-- **Isomorphic objects of `F^⊛_MOD` have the same degree** (product formula, nonnegative
weights). -/
theorem TorObj.degAt_eq_of_iso (hP : ProductFormula M w) (hw : ∀ i, 0 ≤ w i) {T₁ T₂ : TorFrob M}
    (e : T₁ ≅ T₂) (t₁ : T₁.T) (t₂ : T₂.T) : T₁.degAt w t₁ = T₂.degAt w t₂ := by
  have hdeg : ∀ {A B : TorFrob M} (φ : A ⟶ B) (ψ : B ⟶ A), φ ≫ ψ = 𝟙 A → φ.deg = 1 := by
    intro A B φ ψ h
    have := congrArg TorHom.deg h
    rw [TorFrob.comp_deg, TorFrob.id_deg] at this
    have h' : (ψ.deg : ℕ) * (φ.deg : ℕ) = 1 := by rw [← PNat.mul_coe, this]; rfl
    exact PNat.coe_eq_one_iff.1 (Nat.eq_one_of_mul_eq_one_left h')
  have h1 := TorObj.mul_degAt_le w hw e.hom t₁
  have h2 := TorObj.mul_degAt_le w hw e.inv t₂
  rw [hdeg e.hom e.inv e.hom_inv_id, PNat.one_coe, Nat.cast_one, one_mul,
    T₂.degAt_eq w hP _ t₂] at h1
  rw [hdeg e.inv e.hom e.inv_hom_id, PNat.one_coe, Nat.cast_one, one_mul,
    T₁.degAt_eq w hP _ t₁] at h2
  exact le_antisymm h1 h2

end Iut.Multiradial.ModFrob
