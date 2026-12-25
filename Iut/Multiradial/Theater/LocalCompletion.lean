/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.Local
import Iut.Multiradial.PrimeStrip.QbarContinuity
import Iut.Multiradial.Theater.GenuineBaseChange
import Mathlib.FieldTheory.Galois.Profinite

/-!
# Completions of fixed fields of `\bar{ℚ}` inside `\bar{ℚ}_p` (MR30 Phase I, WP-H2f)

Generic Galois theory for the localisations `F^⊚|δ` of IUT I, Example 5.4 (iv)
(`references/iut1.txt`, l.9051–9075): "at a nonarchimedean `δ`-valuation `v`, this follows by
considering the `p_v`-adic Frobenioids […] associated to the restrictions to suitable open
subgroups of `Π_{p₀}` […] of the pairs `Π_{p₀} ↷ O^▷_{F̄_{p₀}}`". The field-theoretic content is
that the completion of a fixed field `F̄^{ρ(U)}` at the place `p₀` is the fixed field of the
corresponding subgroup of the local Galois group. In this file `L ⊆ \bar{ℚ}_p` is any intermediate
field of `\bar{ℚ}_p / ℚ_p` (for IUT: `L_v = ι(K_v)`), `G_L = Gal(\bar{ℚ}_p / L)`, and
`\bar{ℚ} = qbar p` is the algebraic closure of `ℚ` in `\bar{ℚ}_p`.

## Main results

* **`resQbar`**: the restriction `G_L → Gal(\bar{ℚ} / ℚ)`, `σ ↦ σ|_{\bar{ℚ}}`; continuous
  (`continuous_resQbar`) and injective (`resQbar_injective`: `\bar{ℚ}` is dense in `\bar{ℚ}_p`,
  `dense_qbar`, and `σ` is continuous, `continuous_algEquiv`).
* **`adjoin_qbar_inter_fixedField`**: for **every** subgroup `H ≤ G_L`,
  `L(\bar{ℚ} ∩ \bar{ℚ}_p^H) = \bar{ℚ}_p^H`. So the fixed field of `H` is generated over `L` by its
  algebraic numbers. Proof: an element `σ` of `G_L` fixing the left side restricts to an element
  of `Gal(\bar{ℚ}/ℚ)` fixing `\bar{ℚ}^{H}`, hence (infinite Galois theory of `\bar{ℚ}/ℚ`, Mathlib's
  `InfiniteGalois.fixingSubgroup_fixedField`) lying in the closure of the image of `H`. Since
  `G_L` is compact and the restriction is continuous and injective, `σ` lies in the closure of
  `H`. Then infinite Galois theory of `\bar{ℚ}_p / L` (`InfiniteGalois.fixedField_fixingSubgroup`)
  gives the equality. All inputs are Mathlib theorems and the repository's `dense_qbar`,
  `continuous_algEquiv`; no named hypotheses.
* **`range_eq_qbar`**: every ring embedding `ι : F̄ → \bar{ℚ}_p` of an algebraically closed field
  algebraic over `ℚ` has image `\bar{ℚ}`.
* **`locField ι ρ U`** `= L(ι(F̄^{ρ(U)}))`: the completion, along `ι`, of the fixed field of
  `ρ(U)`, as the compositum with `L` (for `L = L_v` and `F̄^{ρ(U)} ⊇ K`, this compositum is the
  closure of `ι(F̄^{ρ(U)})`, a finite extension of `ℚ_p`; this identification with the topological
  closure is *not* formalised here, the compositum is the definition).
* **`locField_eq_fixedField`**: if `ι` is equivariant for `ρ : Π → Aut(F̄)` and `π : Π → G_L`
  (`ι(ρ(g) y) = π(g) ι(y)`), then `locField ι ρ U = \bar{ℚ}_p^{π(U)}` for every subgroup `U ≤ Π`:
  **the completion of the fixed field of `ρ(U)` is the fixed field of `π(U)`**. This is the
  field-level identification of the localisation of `F^⊚` with `C_v` of IUT I, Example 5.4 (iv)
  (`C_v` has rational functions `(\bar{ℚ}_p^×)^{π(U)}` at level `Π/U`). No hypothesis on `π`
  (surjectivity, open images) is needed.
-/

noncomputable section

namespace Iut.Multiradial.Theater

open IntermediateField PrimeStrip

variable {p : ℕ} [Fact p.Prime] {L : IntermediateField ℚ_[p] (PadicAlgCl p)}

/-! ### The restriction `G_L → Gal(\bar{ℚ}/ℚ)` -/

instance isGalois_padicAlgCl (L : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    IsGalois L (PadicAlgCl p) where

instance isAlgebraic_qbar : Algebra.IsAlgebraic ℚ (qbar p) :=
  algebraicClosure.isAlgebraic (F := ℚ) (E := PadicAlgCl p)

instance isAlgClosure_qbar : IsAlgClosure ℚ (qbar p) :=
  algebraicClosure.isAlgClosure (F := ℚ) (E := PadicAlgCl p)

instance isAlgebraic_qbar : Algebra.IsAlgebraic ℚ (qbar p) :=
  algebraicClosure.isAlgebraic (F := ℚ) (E := PadicAlgCl p)

instance isAlgClosure_qbar : IsAlgClosure ℚ (qbar p) :=
  algebraicClosure.isAlgClosure (F := ℚ) (E := PadicAlgCl p)

instance isGalois_qbar : IsGalois ℚ (qbar p) where
  to_isSeparable := Algebra.IsAlgebraic.isSeparable_of_perfectField
  to_normal := IsAlgClosure.normal ℚ (qbar p)
  to_normal := IsAlgClosure.normal ℚ (qbar p)

variable (L) in
/-- **The restriction `G_L → Gal(\bar{ℚ}/ℚ)`**, `σ ↦ σ|_{\bar{ℚ}}`. -/
def resQbar : (PadicAlgCl p ≃ₐ[L] PadicAlgCl p) →* (qbar p ≃ₐ[ℚ] qbar p) where
  toFun g := AlgEquiv.ofRingEquiv (f := galQbar g) fun q => map_ratCast _ q
  map_one' := AlgEquiv.ext fun _ => rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => rfl

@[simp]
lemma coe_resQbar (g : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (x : qbar p) :
    ((resQbar L g x : qbar p) : PadicAlgCl p) = g x := rfl

lemma continuous_resQbar : Continuous (resQbar L) :=
  GaloisPi1Map.continuous_of_comm (qbar p).val.toRingHom (resQbar L) fun _ _ => rfl

lemma resQbar_injective : Function.Injective (resQbar L) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  ext y
  have h := Continuous.ext_on dense_qbar (continuous_algEquiv g) continuous_id
    (fun x hx => by
      have := congrArg (fun τ : qbar p ≃ₐ[ℚ] qbar p => ((τ ⟨x, hx⟩ : qbar p) : PadicAlgCl p)) hg
      simpa using this)
  exact congrFun h y

/-! ### Fixed fields are generated by their algebraic numbers -/

/-- Elements fixed by `H` are fixed by the closure of `H`. -/
lemma fixedField_le_fixedField_closure (H : Subgroup (PadicAlgCl p ≃ₐ[L] PadicAlgCl p)) :
    fixedField H ≤ fixedField H.topologicalClosure := by
  intro x hx
  have hle : H ≤ (L⟮x⟯).fixingSubgroup :=
    (IntermediateField.le_iff_le H (L⟮x⟯)).mp (adjoin_simple_le_iff.mpr hx)
  have hcl := InfiniteGalois.fixingSubgroup_isClosed (k := L) (K := PadicAlgCl p) (L⟮x⟯)
  rw [mem_fixedField_iff]
  intro σ hσ
  have : σ ∈ (L⟮x⟯).fixingSubgroup := Subgroup.topologicalClosure_minimal _ hle hcl hσ
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp this x (mem_adjoin_simple_self L x)

/-- **Fixed fields are generated by their algebraic numbers**: for every subgroup `H ≤ G_L`,
`L(\bar{ℚ} ∩ \bar{ℚ}_p^H) = \bar{ℚ}_p^H`. See the module docstring for the proof. -/
theorem adjoin_qbar_inter_fixedField (H : Subgroup (PadicAlgCl p ≃ₐ[L] PadicAlgCl p)) :
    adjoin L ((qbar p : Set (PadicAlgCl p)) ∩ fixedField H) = fixedField H := by
  set K := adjoin L ((qbar p : Set (PadicAlgCl p)) ∩ fixedField H) with hK
  refine le_antisymm (adjoin_le_iff.mpr Set.inter_subset_right) ?_
  -- every `σ` fixing `K` lies in the closure of `H`
  have hfix : K.fixingSubgroup ≤ H.topologicalClosure := by
    intro σ hσ
    let Hq : ClosedSubgroup (qbar p ≃ₐ[ℚ] qbar p) :=
      ⟨(H.map (resQbar L)).topologicalClosure, Subgroup.isClosed_topologicalClosure _⟩
    have h1 : resQbar L σ ∈ (H.map (resQbar L)).topologicalClosure := by
      have e := InfiniteGalois.fixingSubgroup_fixedField Hq
      change resQbar L σ ∈ Hq.1
      rw [← e, IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      rw [mem_fixedField_iff] at hz
      have hzH : (z : PadicAlgCl p) ∈ fixedField H := by
        rw [mem_fixedField_iff]
        intro h hh
        have := hz (resQbar L h) (Subgroup.le_topologicalClosure _ ⟨h, hh, rfl⟩)
        exact congrArg Subtype.val this
      have hzK : (z : PadicAlgCl p) ∈ K := subset_adjoin _ _ ⟨z.2, hzH⟩
      exact Subtype.ext ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ hzK)
    have hcomp : IsCompact (resQbar L '' (H.topologicalClosure : Set _)) :=
      (Subgroup.isClosed_topologicalClosure H).isCompact.image continuous_resQbar
    have h3 : ((H.map (resQbar L)).topologicalClosure : Set _) ⊆
        resQbar L '' (H.topologicalClosure : Set _) := by
      rw [Subgroup.topologicalClosure_coe]
      refine closure_minimal ?_ hcomp.isClosed
      rintro _ ⟨h, hh, rfl⟩
      exact ⟨h, Subgroup.le_topologicalClosure _ hh, rfl⟩
    obtain ⟨τ, hτ, hτσ⟩ := h3 h1
    rwa [resQbar_injective hτσ] at hτ
  intro x hx
  have hx' := fixedField_le_fixedField_closure H hx
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, mem_fixedField_iff]
  intro σ hσ
  exact (mem_fixedField_iff _ _).mp hx' σ (hfix hσ)

/-! ### Embeddings of `F̄` and completions of its fixed fields -/

section Emb

variable {Fb : Type} [Field Fb] [IsAlgClosed Fb] [CharZero Fb] [Algebra.IsAlgebraic ℚ Fb]

/-- **The image of `ι : F̄ → \bar{ℚ}_p` is `\bar{ℚ}`** (`F̄` algebraically closed and algebraic
over `ℚ`). -/
theorem range_eq_qbar (ι : Fb →+* PadicAlgCl p) :
    Set.range ι = (qbar p : Set (PadicAlgCl p)) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact mem_algebraicClosure_iff.mpr
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom ι.toRatAlgHom)
  · intro hy
    letI := ι.toAlgebra
    haveI : IsScalarTower ℚ Fb (PadicAlgCl p) :=
      IsScalarTower.of_algebraMap_eq fun q => by
        change _ = ι (algebraMap ℚ Fb q)
        simp
    have hint : IsIntegral Fb y :=
      (mem_algebraicClosure_iff'.mp hy).tower_top
    have hdeg := IsAlgClosed.degree_eq_one_of_irreducible Fb (minpoly.irreducible hint)
    obtain ⟨x, hx⟩ := minpoly.mem_range_of_degree_eq_one Fb y hdeg
    exact ⟨x, hx⟩

variable {k : Type} [Field k] [Algebra k Fb] {P : Type} [Group P]

/-- `F̄^{ρ(U)}`: the elements of `F̄` fixed by `ρ(U)`. -/
def fixedPts (ρ : P →*  (Fb ≃ₐ[k] Fb)) (U : Subgroup P) : Set Fb := {y | ∀ g ∈ U, ρ g y = y}

variable (L) in
/-- **The completion of `F̄^{ρ(U)}` along `ι`**: the compositum `L(ι(F̄^{ρ(U)})) ⊆ \bar{ℚ}_p` (see
the module docstring for why this is the completion when `L = L_v`; the identification with the
topological closure is not formalised). -/
def locField (ι : Fb →+* PadicAlgCl p) (ρ : P →*  (Fb ≃ₐ[k] Fb)) (U : Subgroup P) :
    IntermediateField L (PadicAlgCl p) :=
  adjoin L (ι '' fixedPts ρ U)

/-- Under an equivariant `ι`, `ι(F̄^{ρ(U)}) = \bar{ℚ} ∩ \bar{ℚ}_p^{π(U)}`. -/
theorem image_fixedPts {ι : Fb →+* PadicAlgCl p} {ρ : P →*  (Fb ≃ₐ[k] Fb)}
    {π : P →*  (PadicAlgCl p ≃ₐ[L] PadicAlgCl p)} (hι : ∀ g y, ι (ρ g y) = π g (ι y))
    (U : Subgroup P) :
    ι '' fixedPts ρ U = (qbar p : Set (PadicAlgCl p)) ∩ fixedField (U.map π) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨range_eq_qbar ι ▸ ⟨y, rfl⟩, ?_⟩
    rw [SetLike.mem_coe, mem_fixedField_iff]
    rintro _ ⟨g, hg, rfl⟩
    rw [← hι, hy g hg]
  · rintro ⟨hz, hfix⟩
    rw [← range_eq_qbar ι] at hz
    obtain ⟨y, rfl⟩ := hz
    refine ⟨y, fun g hg => ι.injective ?_, rfl⟩
    rw [hι]
    exact (mem_fixedField_iff _ _).mp hfix _ ⟨g, hg, rfl⟩

/-- **The completion of the fixed field of `ρ(U)` is the fixed field of `π(U)`**: for an
equivariant embedding `ι` (`ι(ρ(g) y) = π(g) ι(y)`) and every subgroup `U ≤ Π`,
`L(ι(F̄^{ρ(U)})) = \bar{ℚ}_p^{π(U)}`. -/
theorem locField_eq_fixedField {ι : Fb →+* PadicAlgCl p} {ρ : P →*  (Fb ≃ₐ[k] Fb)}
    {π : P →*  (PadicAlgCl p ≃ₐ[L] PadicAlgCl p)} (hι : ∀ g y, ι (ρ g y) = π g (ι y))
    (U : Subgroup P) :
    locField L ι ρ U = fixedField (U.map π) := by
  rw [locField, image_fixedPts hι, adjoin_qbar_inter_fixedField]

end Emb

/-! ### The completion `L(ι(F̄))` as a `P`-module -/

section Module

variable {Fb : Type} [Field Fb] [IsAlgClosed Fb] [CharZero Fb] [Algebra.IsAlgebraic ℚ Fb]

variable (L) in
/-- **The completion of `F̄` along `ι`**: `L(ι(F̄)) ⊆ \bar{ℚ}_p`, the union of the completions
`locField L ι ρ U` of the fixed fields. -/
def locUnion (ι : Fb →+* PadicAlgCl p) : IntermediateField L (PadicAlgCl p) :=
  adjoin L (Set.range ι)

/-- **`L(ι(F̄)) = \bar{ℚ}_p`** (`adjoin_qbar_inter_fixedField` for `H = ⊥`). -/
theorem locUnion_eq_top (ι : Fb →+* PadicAlgCl p) : locUnion L ι = ⊤ := by
  have h := adjoin_qbar_inter_fixedField (L := L) ⊥
  rw [IntermediateField.fixedField_bot, IntermediateField.coe_top, Set.inter_univ] at h
  rw [locUnion, range_eq_qbar, h]

lemma mem_locUnion (ι : Fb →+* PadicAlgCl p) (x : PadicAlgCl p) : x ∈ locUnion L ι := by
  rw [locUnion_eq_top]; trivial

variable (L) in
/-- The units of `L(ι(F̄))` inside `\bar{ℚ}_p^×` (written additively). -/
def locMul (ι : Fb →+* PadicAlgCl p) : AddSubgroup (PAdicGalois.Mul p) where
  carrier := {x | ((Additive.toMul x : (PadicAlgCl p)ˣ) : PadicAlgCl p) ∈ locUnion L ι}
  add_mem' {a b} ha hb := by
    change ((Additive.toMul a * Additive.toMul b : (PadicAlgCl p)ˣ) : PadicAlgCl p) ∈ _
    rw [Units.val_mul]
    exact mul_mem ha hb
  zero_mem' := by
    change ((1 : (PadicAlgCl p)ˣ) : PadicAlgCl p) ∈ _
    rw [Units.val_one]
    exact one_mem _
  neg_mem' {a} ha := by
    change (((Additive.toMul a)⁻¹ : (PadicAlgCl p)ˣ) : PadicAlgCl p) ∈ _
    rw [Units.val_inv_eq_inv_val]
    exact inv_mem ha

variable {P : Type} [Group P]

variable (L) in
/-- **The `P`-module `L(ι(F̄))^×`**, `P` acting through `π : Π → G_L`. -/
def LocMul (_π : P →*  (PadicAlgCl p ≃ₐ[L] PadicAlgCl p)) (ι : Fb →+* PadicAlgCl p) : Type :=
  locMul L ι

namespace LocMul

variable {π : P →*  (PadicAlgCl p ≃ₐ[L] PadicAlgCl p)} {ι : Fb →+* PadicAlgCl p}

instance : AddCommGroup (LocMul L π ι) := inferInstanceAs (AddCommGroup (locMul L ι))

/-- The underlying element of `\bar{ℚ}_p^×`. -/
def val (x : LocMul L π ι) : PAdicGalois.Mul p := (show locMul L ι from x).1

lemma val_mem (x : LocMul L π ι) : x.val ∈ locMul L ι := (show locMul L ι from x).2

/-- The element given by a unit of `L(ι(F̄))`. -/
def mk (m : PAdicGalois.Mul p) (hm : m ∈ locMul L ι) : LocMul L π ι :=
  (⟨m, hm⟩ : locMul L ι)

@[simp] lemma val_mk (m : PAdicGalois.Mul p) (hm : m ∈ locMul L ι) :
    (mk (π := π) m hm).val = m := rfl

lemma val_injective : Function.Injective (val (π := π) (ι := ι)) :=
  fun _ _ h => Subtype.ext h

@[simp] lemma val_add (x y : LocMul L π ι) : (x + y).val = x.val + y.val := rfl

@[simp] lemma val_zero : (0 : LocMul L π ι).val = 0 := rfl

/-- `σ ∈ G_L` maps `L(ι(F̄))` into itself. -/
lemma smul_mem (σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p) (m : PAdicGalois.Mul p)
    (_hm : m ∈ locMul L ι) : σ • m ∈ locMul L ι :=
  mem_locUnion ι _

instance : DistribMulAction P (LocMul L π ι) where
  smul g x := mk (π g • x.val) (smul_mem _ _ x.val_mem)
  one_smul x := val_injective (by change π 1 • x.val = x.val; rw [map_one, one_smul])
  mul_smul g h x := val_injective (by
    change π (g * h) • x.val = π g • (π h • x.val); rw [map_mul, mul_smul])
  smul_zero g := val_injective (by change π g • (0 : PAdicGalois.Mul p) = 0; rw [smul_zero])
  smul_add g x y := val_injective (by
    change π g • (x.val + y.val) = π g • x.val + π g • y.val; rw [smul_add])

@[simp] lemma val_smul (g : P) (x : LocMul L π ι) : (g • x).val = π g • x.val := rfl

variable (π ι) in
/-- `ord` on `L(ι(F̄))^×`. -/
def ord : LocMul L π ι →+ ℝ where
  toFun x := PAdicGalois.ord p x.val
  map_zero' := map_zero _
  map_add' x y := map_add (PAdicGalois.ord p) x.val y.val

lemma ord_smul (g : P) (x : LocMul L π ι) : ord π ι (g • x) = ord π ι x :=
  PAdicGalois.ord_smul p L (π g) x.val

variable (π ι) in
/-- **`L(ι(F̄))^× = \bar{ℚ}_p^×`** as `P`-modules (`locUnion_eq_top`). -/
def equiv : LocMul L π ι ≃+ PAdicGalois.Mul p :=
  AddEquiv.ofBijective ⟨⟨val, val_zero⟩, val_add⟩
    ⟨val_injective, fun m => ⟨mk m (mem_locUnion ι _), rfl⟩⟩

@[simp] lemma equiv_apply (x : LocMul L π ι) : equiv π ι x = x.val := rfl

/-- **The level `Π/U` of `L(ι(F̄))^×` is the completion of the fixed field `F̄^{ρ(U)}`**: an element
is fixed by `U` iff it lies in `locField L ι ρ U` (for an equivariant `ι`;
`locField_eq_fixedField`). -/
theorem fixed_iff_mem_locField {k : Type} [Field k] [Algebra k Fb] {ρ : P →*  (Fb ≃ₐ[k] Fb)}
    (hι : ∀ g y, ι (ρ g y) = π g (ι y)) (U : Subgroup P) (x : LocMul L π ι) :
    (∀ g ∈ U, g • x = x) ↔
      ((Additive.toMul x.val : (PadicAlgCl p)ˣ) : PadicAlgCl p) ∈ locField L ι ρ U := by
  rw [locField_eq_fixedField hι, mem_fixedField_iff]
  constructor
  · rintro h _ ⟨g, hg, rfl⟩
    have := congrArg (fun y : LocMul L π ι =>
      ((Additive.toMul y.val : (PadicAlgCl p)ˣ) : PadicAlgCl p)) (h g hg)
    exact this
  · intro h g hg
    refine val_injective (congrArg Additive.ofMul (Units.ext ?_))
    exact h (π g) ⟨g, hg, rfl⟩

end LocMul

end Module

end Iut.Multiradial.Theater
