/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.ModFrob.Basic
import Iut.Multiradial.Raw

/-!
# `F^⊛_MOD ≅ F^⊛_mod` of the datum (c) of IUT III, Theorem 3.11 (i) (MR30 WP-MOD)

IUT III, Theorem 3.11 (i)(c) (`references/iut3.txt` l.8990–9010): "for `j ∈ F^⋇_l`, the number
field `M^⊛_MOD(n,∘HT^{D-Θ±ellNF})_j = M^⊛_mod(n,∘HT^{D-Θ±ellNF})_j ⊆ I^ℚ(S^±_{j+1}; n,∘D⊢_{V_ℚ})`
[...], together with natural isomorphisms between the associated global non-realified/realified
Frobenioids `F^⊛_MOD(n,∘HT^{D-Θ±ellNF})_j ⥲ F^⊛_mod(n,∘HT^{D-Θ±ellNF})_j`,
`F^{⊛ℝ}_MOD(n,∘HT^{D-Θ±ellNF})_j ⥲ F^{⊛ℝ}_mod(n,∘HT^{D-Θ±ellNF})_j` [cf. Proposition 3.10, (i)],
whose associated "global degrees" may be computed by means of the log-volumes of (a) [cf.
Proposition 3.9, (iii)]."

This file applies the generic constructions of `ModFrob/Basic.lean` to the **datum (c) of the raw
output** `Raw.modRun D P ⊆ ∏_{v ∈ V^non} K_v × ∏_{v ∈ V^arc} K_v` (WP-C2's `Global.MMODk` at the
tautological `∘D^⊚`, i.e. `M^⊛_MOD(∘D^⊚)`).

* `VPl D = V^non ⊔ V^arc` (the places of `F_mod`, identified with `V` by the section of IUT I,
  Def 3.1 (e)), `KV D v` the local field `K_v` (`Kfin`, `Karc`), `loc D` the reading of
  `ModAmbient D` as a family indexed by `VPl D`.
* `diagU D : F_mod^× →* almostUnits (KV D)`, the local components of `x ∈ F_mod^×` (almost all of
  norm `1`: `norm_emb_algebraMap_eq_one_iff`, Mathlib's `FinitePlace.hasFiniteMulSupport`).
* **`MD D P`**: the subgroup of `∏_v K_v^×` whose elements are the elements of the datum
  `Raw.modRun D P`. That it is a subgroup is **proved** from `MMODk_eq` (the datum is the image of
  `F_mod^×`, unconditional). **Inputs:** `MD D P` depends on `P` only through the datum
  `Raw.modRun D P`, which does not depend on `P` (`Raw.modF_map_run`, by construction), so
  `MD D P = MD D Q` holds by `rfl` (`MD_eq`).
* **Deviation from Prop 3.7 (ii)** (concerns `FrobMod`): the paper builds `(†F^⊛_mod)_α` from
  `Ψ_log(^{A,α}F_v)`, with `J_v ⊆ I^ℚ(^{A,α}F_v)`. Here `FrobMod` is instead the Ex 3.6 (ii)
  category on the completions `K_v` (with `O_{K_v}`); it carries no log-Kummer structure.
* **`FrobMOD D P j := TorFrob (MD D P)`** and **`FrobMod D P j := IdFrob (MD D P)`** for every
  label `j` (the copies labelled by `j ∈ F^⋇_l` are, by definition, the same category; labels
  only), and **`thm311_i_c D P j : FrobMod D P j ≌ FrobMOD D P j`**, IUT III, Example 3.6 (iii) /
  Proposition 3.7 (i), (ii) for the datum (c): the generic `idTorEquiv`, a **proved**
  equivalence; it preserves Frobenius degrees and induces the identity on `M^⊛_MOD` (both **by
  definition**).
* **The product formula for the datum (c)** (`productFormula_MD`), **proved** from Mathlib's
  product formula for `F_mod` (`NumberField.prod_abs_eq_one`) and the exact valuation transfer
  along `v ∣ w` (`log_norm_embedding_algebraMap`, from Mathlib's `valuation_liesOver`), with the
  weights `weight D v = log N(w) / (e(v|w) · log N(v))` at `v ∈ V^non` over `w ∈ V_mod^non` and
  `mult(w)` at `V^arc`. Hence the **global degrees** (`IdObj.deg (weight D)`) of the objects of
  `F^⊛_mod` and `F^⊛_MOD` agree under `thm311_i_c`, isomorphic objects have equal degree, and a
  morphism of Frobenius degree `n` satisfies `n · deg J₁ ≤ deg J₂` (`deg_le_of_hom`).

**Elsewhere.** The realified Frobenioids: `ModFrob/Rlf.lean`; the global degree by Haar
log-volumes of the local fractional ideals at `V^non` (Prop 3.9 (iii)): `ModFrob/Haar.lean`; the
Kummer isomorphisms at the vertices and Theorem 3.11 (ii)(c): `ModFrob/Lattice.lean`.
-/

noncomputable section

namespace Iut.Multiradial.ModFrob

open NumberField CategoryTheory IsDedekindDomain Iut.HodgeTheater Iut.Multiradial.Global
  Iut.Multiradial.Theater Iut.LogLink

/-! ### Exact valuation transfer along `v ∣ w` -/

section Transfer

lemma toNNReal_eq_zpow_log {e : NNReal} (he : e ≠ 0) {a : WithZero (Multiplicative ℤ)}
    (ha : a ≠ 0) : WithZeroMulInt.toNNReal he a = e ^ WithZero.log a := by
  obtain ⟨n, rfl⟩ : ∃ n, a = WithZero.exp n := ⟨WithZero.log a, (WithZero.exp_log ha).symm⟩
  rw [WithZeroMulInt.toNNReal_neg_apply he ha, WithZero.log_exp]
  rfl

variable {k K : Type*} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

/-- `log ‖x‖_v = ord_v(x) · log N(v)` on the completion at a finite place. -/
lemma log_norm_embedding (v : FinitePlace k) {x : k} (hx : x ≠ 0) :
    Real.log ‖FinitePlace.embedding v.maximalIdeal x‖ =
      ((WithZero.log (v.maximalIdeal.valuation k x) : ℤ) : ℝ) *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  have ha : v.maximalIdeal.valuation k x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [FinitePlace.norm_embedding, NumberField.HeightOneSpectrum.adicAbv_def,
    toNNReal_eq_zpow_log _ ha, NNReal.coe_zpow, Real.log_zpow]
  rfl

/-- **Exact valuation transfer**: for `w ∣ v` and `x ∈ k^×`,
`log ‖x‖_w · log N(v) = e(w|v) · log N(w) · log ‖x‖_v` (Mathlib's `valuation_liesOver`). -/
lemma log_norm_embedding_algebraMap {w : FinitePlace K} {v : FinitePlace k}
    (hwv : Iut.FinitePlace.LiesOver w v) {x : k} (hx : x ≠ 0) :
    Real.log ‖FinitePlace.embedding w.maximalIdeal (algebraMap k K x)‖ *
        Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) =
      (v.maximalIdeal.asIdeal.ramificationIdx' w.maximalIdeal.asIdeal : ℝ) *
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) *
        Real.log ‖FinitePlace.embedding v.maximalIdeal x‖ := by
  have hx' : algebraMap k K x ≠ 0 := (map_ne_zero _).2 hx
  rw [log_norm_embedding w hx', log_norm_embedding v hx, Iut.valuation_algebraMap_eq_pow hwv,
    WithZero.log_pow, nsmul_eq_mul]
  simp only [Int.cast_mul, Int.cast_natCast]
  ring

lemma log_absNorm_pos (v : FinitePlace k) :
    0 < Real.log (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) :=
  Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal)

end Transfer

/-! ### The places `V` and the local fields `K_v` -/

variable (D : InitialThetaData.{0})

/-- **`V = V^non ⊔ V^arc`**, indexed by the places of `F_mod` (IUT I, Def 3.1 (e)). -/
abbrev VPl : Type := FinitePlace (Fmod D) ⊕ InfinitePlace (Fmod D)

/-- The local field `K_v`, `v ∈ V`. -/
def KV : VPl D → Type
  | .inl w => Kfin D w
  | .inr w => Karc D w

instance instNormedFieldKV : ∀ v : VPl D, NormedField (KV D v)
  | .inl w => inferInstanceAs (NormedField (Kfin D w))
  | .inr w => inferInstanceAs (NormedField (Karc D w))

/-- Reading `∏_{V^non} K_v × ∏_{V^arc} K_v` as a family indexed by `V`. -/
def loc (y : Raw.ModAmbient D) : ∀ v : VPl D, KV D v
  | .inl w => y.1 w
  | .inr w => y.2 w

variable {D}

lemma embFin_ne_zero (w : FinitePlace (Fmod D)) {x : Fmod D} (hx : x ≠ 0) : embFin D w x ≠ 0 :=
  (map_ne_zero _).2 ((map_ne_zero _).2 hx)

lemma embArc_ne_zero (w : InfinitePlace (Fmod D)) {x : Fmod D} (hx : x ≠ 0) :
    embArc D w x ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_embArc]
  exact (w.pos_iff.2 hx).ne'

lemma loc_locMod_ne_zero (x : (Fmod D)ˣ) : ∀ v, loc D (locMod D (x : Fmod D)) v ≠ 0
  | .inl w => embFin_ne_zero w x.ne_zero
  | .inr w => embArc_ne_zero w x.ne_zero

/-- The local component at `v ∈ V^non` over `w`: `‖x‖_v = 1` iff `|x|_w = 1`. -/
lemma norm_embFin_eq_one_iff (w : FinitePlace (Fmod D)) (x : Fmod D) :
    ‖embFin D w x‖ = 1 ↔ w x = 1 := by
  rw [embFin, Iut.norm_emb_algebraMap_eq_one_iff (D.V.sectFin_liesOver w),
    FinitePlace.norm_embedding_eq]

/-- The local units of `x ∈ F_mod^×` at the places of `V`. -/
def diagUnit (x : (Fmod D)ˣ) (v : VPl D) : (KV D v)ˣ :=
  Units.mk0 (loc D (locMod D (x : Fmod D)) v) (loc_locMod_ne_zero x v)

lemma coe_diagUnit (x : (Fmod D)ˣ) (v : VPl D) :
    (diagUnit x v : KV D v) = loc D (locMod D (x : Fmod D)) v := rfl

lemma diagUnit_mem_almostUnits (x : (Fmod D)ˣ) : diagUnit x ∈ almostUnits (KV D) := by
  have hfin := (FinitePlace.hasFiniteMulSupport x.ne_zero)
  refine ((hfin.image Sum.inl).union
    (Set.finite_range (Sum.inr (α := FinitePlace (Fmod D))))).subset ?_
  rintro (w | w) hw
  · refine Or.inl ⟨w, ?_, rfl⟩
    intro h
    apply hw
    change ‖embFin D w x‖ = 1
    exact (norm_embFin_eq_one_iff w x).2 h
  · exact Or.inr ⟨w, rfl⟩

variable (D) in
/-- **`F_mod^× → ∏_{v ∈ V} K_v^×`** (almost units). -/
def diagU : (Fmod D)ˣ →* almostUnits (KV D) where
  toFun x := ⟨diagUnit x, diagUnit_mem_almostUnits x⟩
  map_one' := Subtype.ext (funext fun v => Units.ext (by
    rcases v with w | w
    · exact map_one (FinitePlace.embedding _ |>.comp (algebraMap (Fmod D) D.Kt))
    · change ((algebraMap (Fmod D) D.Kt 1 : D.Kt) : (D.V.sectInf w).Completion) = 1
      rw [map_one, InfinitePlace.Completion.coe_one]))
  map_mul' x y := Subtype.ext (funext fun v => Units.ext (by
    rcases v with w | w
    · exact map_mul (FinitePlace.embedding _ |>.comp (algebraMap (Fmod D) D.Kt)) _ _
    · change ((algebraMap (Fmod D) D.Kt ((x : Fmod D) * y) : D.Kt) :
          (D.V.sectInf w).Completion) = _
      rw [map_mul, InfinitePlace.Completion.coe_mul]
      rfl))

lemma coord_diagU (x : (Fmod D)ˣ) (v : VPl D) :
    (((diagU D x : almostUnits (KV D)) : ∀ v, (KV D v)ˣ) v : KV D v) =
      loc D (locMod D (x : Fmod D)) v := rfl

/-! ### `M^⊛_MOD` from the datum (c) -/

/-- The elements of `∏_v K_v^×` whose components form an element of the set `S ⊆ ∏_v K_v`. -/
def unitsOf (S : Set (Raw.ModAmbient D)) : Set (almostUnits (KV D)) :=
  {u | ∃ y ∈ S, ∀ v, (((u : ∀ v, (KV D v)ˣ) v : (KV D v)ˣ) : KV D v) = loc D y v}

lemma loc_injective : Function.Injective (loc D) := by
  intro y y' h
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · exact congrFun h (.inl w)
  · exact congrFun h (.inr w)

/-- **If `S` is the image of `F_mod^×`, its units are the image of `diagU`.** -/
lemma unitsOf_eq_range {S : Set (Raw.ModAmbient D)}
    (hS : S = Set.range fun x : (Fmod D)ˣ => locMod D (x : Fmod D)) :
    unitsOf S = ((diagU D).range : Set (almostUnits (KV D))) := by
  subst hS
  ext u
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, hu⟩
    exact ⟨x, Subtype.ext (funext fun v => Units.ext (hu v).symm)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, fun v => rfl⟩

variable (D) in
/-- The datum (c) of `raw D` at the input `P`, as a subset of `ModAmbient D`. -/
def datum (P : Input D) : Set (Raw.ModAmbient D) := Raw.modRun D P

variable (D) in
/-- **`M^⊛_MOD(∘D^⊚)` as a subgroup of `∏_{v ∈ V} K_v^×`, read from the datum (c)**
`Raw.modRun D P`: its elements are the families of units forming an element of the datum. It is
a subgroup because the datum is the image of `F_mod^×` (`MMODk_eq`, proved, unconditional). -/
def MD (P : Input D) : Subgroup (almostUnits (KV D)) :=
  (diagU D).range.copy (unitsOf (datum D P))
    (unitsOf_eq_range (MMODk_eq (DCircCat.ofThetaData D)))

lemma mem_MD {P : Input D} (u : almostUnits (KV D)) :
    u ∈ MD D P ↔ ∃ y ∈ datum D P, ∀ v, (((u : ∀ v, (KV D v)ˣ) v : (KV D v)ˣ) : KV D v) =
      loc D y v := Iff.rfl

lemma mem_MD_iff_range {P : Input D} (u : almostUnits (KV D)) :
    u ∈ MD D P ↔ ∃ x : (Fmod D)ˣ, diagU D x = u := by
  change u ∈ unitsOf (datum D P) ↔ _
  exact (Set.ext_iff.1 (unitsOf_eq_range (S := datum D P)
    (MMODk_eq (DCircCat.ofThetaData D))) u).trans MonoidHom.mem_range

/-- **`M^⊛_MOD` does not depend on the input**: by construction (the datum (c) is the same for
every input, `Raw.modF_map_run`). Not a proof of the coricity of IUT III, Prop 3.10 (i). -/
theorem MD_eq (P Q : Input D) : MD D P = MD D Q := rfl

/-! ### The Frobenioids `F^⊛_MOD`, `F^⊛_mod` of the datum (c) -/

variable (D) in
/-- **`F^⊛_MOD(∘HT)_j`** (IUT III, Ex 3.6 (i), Prop 3.7 (i)) for the label `j`: the torsor
Frobenioid of `M^⊛_MOD` read from the datum (c). The copies for different `j` are, by
definition, the same category (the label is not used). -/
@[nolint unusedArguments]
abbrev FrobMOD (P : Input D) (_j : Fin (lstar D)) : Type 1 := TorFrob (MD D P)

variable (D) in
/-- **`F^⊛_mod(∘HT)_j`** (IUT III, Ex 3.6 (ii), Prop 3.7 (ii)) for the label `j`: the local
fractional ideal Frobenioid of `M^⊛_MOD` and the local fields `K_v`, `v ∈ V`. The copies for
different `j` are, by definition, the same category. **Deviation from Prop 3.7 (ii):** in the paper
`(†F^⊛_mod)_α` is built from `Ψ_log(^{A,α}F_v)`, with `J_v ⊆ I^ℚ(^{A,α}F_v)`; here we use the
Ex 3.6 (ii) category on the completions `K_v` (with `O_{K_v}`), the same for every label. -/
@[nolint unusedArguments]
abbrev FrobMod (P : Input D) (_j : Fin (lstar D)) : Type := IdFrob (MD D P)

variable (D) in
/-- **IUT III, Theorem 3.11 (i)(c), the natural isomorphism `F^⊛_mod ⥲ F^⊛_MOD` of the
non-realified Frobenioids** (Ex 3.6 (iii), Prop 3.7 (i), (ii)) for the datum (c) of `raw D` at the
input `P` and the label `j`: the generic equivalence `idTorEquiv` (**proved**: full, faithful,
essentially surjective). -/
def thm311_i_c (P : Input D) (j : Fin (lstar D)) : FrobMod D P j ≌ FrobMOD D P j :=
  idTorEquiv (MD D P)

/-- `thm311_i_c` preserves Frobenius degrees (by definition of `toTor`). -/
theorem thm311_i_c_deg (P : Input D) (j : Fin (lstar D)) {J₁ J₂ : FrobMod D P j} (φ : J₁ ⟶ J₂) :
    ((thm311_i_c D P j).functor.map φ).deg = φ.deg := rfl

/-- `thm311_i_c` induces the identity on the rational functions `M^⊛_MOD` (by definition of
`toTor`: the image of `(n, f)` sends the base point `1` to `f`). -/
theorem thm311_i_c_one (P : Input D) (j : Fin (lstar D)) {J₁ J₂ : FrobMod D P j} (φ : J₁ ⟶ J₂) :
    ((thm311_i_c D P j).functor.map φ).ψ (1 : MD D P) = φ.f :=
  toTor_map_one φ

/-! ### Weights and the product formula -/

variable (D) in
/-- **The weights of the global degree**: `log N(w) / (e(v|w) · log N(v))` at `v ∈ V^non` over
`w ∈ V_mod^non` (so that `weight · (−log ‖x‖_v) = −log |x|_w` for `x ∈ F_mod`), and `mult(w)` at
`V^arc`. -/
def weight : VPl D → ℝ
  | .inl w => Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) /
      ((w.maximalIdeal.asIdeal.ramificationIdx' (D.V.sectFin w).maximalIdeal.asIdeal : ℝ) *
        Real.log (Ideal.absNorm (D.V.sectFin w).maximalIdeal.asIdeal : ℝ))
  | .inr w => w.mult

lemma weight_nonneg : ∀ v : VPl D, 0 ≤ weight D v
  | .inl w => div_nonneg (log_absNorm_pos w).le
      (mul_nonneg (Nat.cast_nonneg _) (log_absNorm_pos _).le)
  | .inr _ => Nat.cast_nonneg _

lemma weight_mul_nlog_inl (w : FinitePlace (Fmod D)) (x : (Fmod D)ˣ) :
    weight D (.inl w) * nlog (diagUnit x (.inl w)) = -Real.log (w (x : Fmod D)) := by
  have hwv := D.V.sectFin_liesOver w
  have h := log_norm_embedding_algebraMap hwv x.ne_zero
  have he : ((w.maximalIdeal.asIdeal.ramificationIdx' (D.V.sectFin w).maximalIdeal.asIdeal : ℕ) :
      ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Iut.ramificationIdx'_ne_zero hwv)
  have hN := (log_absNorm_pos (D.V.sectFin w)).ne'
  rw [← FinitePlace.norm_embedding_eq w]
  change _ * -Real.log ‖embFin D w x‖ = _
  rw [embFin, weight, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero he hN)]
  linear_combination (-1 : ℝ) * h

lemma weight_mul_nlog_inr (w : InfinitePlace (Fmod D)) (x : (Fmod D)ˣ) :
    weight D (.inr w) * nlog (diagUnit x (.inr w)) = -(w.mult * Real.log (w (x : Fmod D))) := by
  change (w.mult : ℝ) * -Real.log ‖embArc D w x‖ = _
  rw [norm_embArc]
  ring

/-- **The product formula for `M^⊛_MOD` of the datum (c)**, with the weights `weight D`: proved
from Mathlib's product formula for `F_mod` (`NumberField.prod_abs_eq_one`) and the exact valuation
transfer (`log_norm_embedding_algebraMap`). -/
theorem productFormula_MD (P : Input D) : ProductFormula (MD D P) (weight D) := by
  rintro ⟨u, hu⟩
  obtain ⟨x, rfl⟩ := (mem_MD_iff_range u).1 hu
  have hfin := FinitePlace.hasFiniteMulSupport x.ne_zero
  set S : Finset (FinitePlace (Fmod D)) := hfin.toFinset
  have hsupp : (divM (MD D P) ⟨diagU D x, hu⟩).support ⊆ S.disjSum Finset.univ := by
    rintro (w | w) hw
    · rw [Finset.inl_mem_disjSum, Set.Finite.mem_toFinset]
      intro h1
      apply Finsupp.mem_support_iff.1 hw
      rw [divM_apply, nlog_eq_zero_iff]
      exact (norm_embFin_eq_one_iff w x).2 h1
    · exact Finset.inr_mem_disjSum.2 (Finset.mem_univ _)
  rw [Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ => mul_zero _), Finset.sum_disjSum]
  simp only [divM_apply]
  change ∑ w ∈ S, weight D (.inl w) * nlog (diagUnit x (.inl w)) +
    ∑ w ∈ Finset.univ, weight D (.inr w) * nlog (diagUnit x (.inr w)) = 0
  simp only [weight_mul_nlog_inl, weight_mul_nlog_inr]
  have hpf := prod_abs_eq_one x.ne_zero
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (by
    intro w hw
    exact hfin.mem_toFinset.2 hw)] at hpf
  have hpos : ∀ w : FinitePlace (Fmod D), w (x : Fmod D) ≠ 0 := fun w =>
    (FinitePlace.pos_iff.2 x.ne_zero).ne'
  have hpos' : ∀ w : InfinitePlace (Fmod D), w (x : Fmod D) ^ w.mult ≠ 0 := fun w =>
    pow_ne_zero _ (w.pos_iff.2 x.ne_zero).ne'
  have hlog := congrArg Real.log hpf
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => hpos' w)
    (Finset.prod_ne_zero_iff.2 fun w _ => hpos w), Real.log_prod (fun w _ => hpos' w),
    Real.log_prod (fun w _ => hpos w)] at hlog
  simp only [Real.log_pow] at hlog
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  linarith

/-- **Degrees along morphisms of `F^⊛_mod` of the datum (c)**: a morphism of Frobenius degree `n`
satisfies `n · deg J₁ ≤ deg J₂` (from the product formula; Frobenioid-theoretic content of the
global degree, cf. IUT III, Prop 3.9 (iii)). -/
theorem deg_le_of_hom (P : Input D) (j : Fin (lstar D)) {J₁ J₂ : FrobMod D P j} (φ : J₁ ⟶ J₂) :
    ((φ.deg : ℕ) : ℝ) * IdObj.deg (weight D) J₁ ≤ IdObj.deg (weight D) J₂ :=
  IdObj.mul_deg_le (weight D) (productFormula_MD P) weight_nonneg φ

/-- **`thm311_i_c` preserves global degrees**: the degree of the image of `J` in `F^⊛_MOD`, at any
point of the torsor, is `deg J` (from the product formula). -/
theorem thm311_i_c_degree (P : Input D) (j : Fin (lstar D)) (J : FrobMod D P j) (g : MD D P) :
    ((thm311_i_c D P j).functor.obj J).degAt (weight D) g = IdObj.deg (weight D) J :=
  degAt_toTor (weight D) (productFormula_MD P) J g

/-- **Isomorphic objects of `F^⊛_MOD` of the datum (c) have the same global degree.** -/
theorem degAt_eq_of_iso (P : Input D) (j : Fin (lstar D)) {T₁ T₂ : FrobMOD D P j} (e : T₁ ≅ T₂)
    (t₁ : T₁.T) (t₂ : T₂.T) : T₁.degAt (weight D) t₁ = T₂.degAt (weight D) t₂ :=
  TorObj.degAt_eq_of_iso (weight D) (productFormula_MD P) weight_nonneg e t₁ t₂

end Iut.Multiradial.ModFrob
