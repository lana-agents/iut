/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Frobenioid.Tempered.EllB

/-!
# Tempered Frobenioid data from a field with a group action and prime orders (WP-H2d)

[EtTh] = S. Mochizuki, *The étale theta function and its Frobenioid-theoretic manifestations*,
Publ. RIMS 45 (2009), Definition 3.3 (iii) (`references/etth.txt`, l.3880–3890):

> "Φ₀(Y^log) = lim→ Div₊(Z^log_∞)^{Gal(Z^log_∞/Y^log)},
> B₀(Y^log) = lim→ Mero(Z^log_∞)^{Gal(Z^log_∞/Y^log)}
> — where the inductive limits range over the Δ^fil-closures Z^log_∞ → Y^log of Y^log → X^log;
> the superscript Galois groups denote the submonoids of elements fixed by the Galois group in
> question."

This file gives the generic shape of such data when all the coverings live in **one field `M`
with an action of `G`** (the tempered fundamental group): the rational functions of the covering
`G/H` are the `H`-fixed admissible elements of `M`, and the divisors are the `G`-invariant
`ℚ`-valued functions on `(G/H) × P` for a `G`-set `P` of primes with `G`-equivariant orders
`ord_p : Mˣ → ℚ`. Unlike `radData` (`EllB.lean`), nothing here passes through the group
`GalDeck t = Deck ⋊ Gal` of the Tate curve; the action of `G` on `M` is an arbitrary input. In
the genuine instance (`PrimeStrip/FaithfulTempFrob.lean`) it is the action of `Π_v` on the function
field of all finite étale coverings of `X̲_v`.

## Inputs (`FieldPrimes G M`)

* `U ≤ Mˣ`, a `G`-stable subgroup (the admissible, e.g. log-meromorphic, functions);
* a `G`-set `P` and orders `ord p : Mˣ → ℚ`, additive (`ord_mul`) and `G`-equivariant
  (`ord_smul : ord (g • p) (g • u) = ord p u`).

These are data, not hypotheses about IUT objects: every consumer constructs them.

## Main definitions

* `FieldPrimes.sub F H`: the `H`-fixed elements of `U`;
* `FieldPrimes.B F : GrpOn (OrbitObj G)`: `B(G/H) = sub F H` (written additively), pull-back
  along `G/H → G/H'`, `gH ↦ g g₀ H'`, is `u ↦ g₀ • u`;
* `FieldPrimes.div F : DivHom F.B (PrimeDiv.divMonoid G F.P ℚ).toGrpOn`,
  `div(u)(gH, p) = ord_{g⁻¹ p}(u)`;
* `FieldPrimes.data F : TemperedFrobenioidData G` and `data_isFrobenioid` (from
  `TemperedFrobenioidData.isFrobenioid`, i.e. [FrdI] Theorem 5.2 for the model Frobenioid).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Frobenioid

open CategoryTheory

universe u

/-- **A field with a group action, admissible functions and prime orders**: the input of the
tempered Frobenioid data `FieldPrimes.data` (see the module docstring). -/
structure FieldPrimes (G : Type u) [Group G] (M : Type u) [Field M] [MulSemiringAction G M] where
  /-- The admissible functions. -/
  U : Subgroup Mˣ
  /-- `U` is `G`-stable. -/
  smul_mem : ∀ (g : G) (u : Mˣ), u ∈ U →
    Units.map (MulSemiringAction.toRingHom G M g).toMonoidHom u ∈ U
  /-- The primes. -/
  P : Type u
  /-- The action of `G` on the primes. -/
  [act : MulAction G P]
  /-- The orders `ord_p : Mˣ → ℚ`. -/
  ord : P → Mˣ → ℚ
  /-- The orders are additive. -/
  ord_mul : ∀ (p : P) (u v : Mˣ), ord p (u * v) = ord p u + ord p v
  /-- The orders are `G`-equivariant. -/
  ord_smul : ∀ (g : G) (p : P) (u : Mˣ),
    ord (g • p) (Units.map (MulSemiringAction.toRingHom G M g).toMonoidHom u) = ord p u

attribute [instance] FieldPrimes.act

namespace FieldPrimes

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type u} [Field M] [MulSemiringAction G M] (F : FieldPrimes G M)

/-- The action of `g` on `Mˣ`. -/
abbrev uact (g : G) : Mˣ →* Mˣ := Units.map (MulSemiringAction.toRingHom G M g).toMonoidHom

@[simp] lemma coe_uact (g : G) (u : Mˣ) : ((uact g u : Mˣ) : M) = g • (u : M) := rfl

lemma ord_one (p : F.P) : F.ord p 1 = 0 := by
  have h := F.ord_mul p 1 1
  rw [mul_one] at h
  linarith

lemma ord_inv (p : F.P) (u : Mˣ) : F.ord p u⁻¹ = -F.ord p u := by
  have h := F.ord_mul p u u⁻¹
  rw [mul_inv_cancel, ord_one] at h
  linarith

/-- **`B(G/H)`**: the admissible functions fixed by `H`. -/
def sub (H : Subgroup G) : Subgroup Mˣ where
  carrier := {u | u ∈ F.U ∧ ∀ h ∈ H, h • (u : M) = u}
  one_mem' := ⟨F.U.one_mem, fun h _ => smul_one h⟩
  mul_mem' {_ _} hu hv := ⟨F.U.mul_mem hu.1 hv.1,
    fun h hh => by rw [Units.val_mul, smul_mul', hu.2 h hh, hv.2 h hh]⟩
  inv_mem' {u} hu := ⟨F.U.inv_mem hu.1,
    fun h hh => by rw [Units.val_inv_eq_inv_val, smul_inv'', hu.2 h hh]⟩

/-- `a • y = b • y` for `y` fixed by `H` and `aH = bH`. -/
lemma smul_eq_of_mk_eq {H : Subgroup G} {y : M} (hy : ∀ h ∈ H, h • y = y) {a b : G}
    (hab : (QuotientGroup.mk a : G ⧸ H) = QuotientGroup.mk b) : a • y = b • y := by
  have hm : a⁻¹ * b ∈ H := QuotientGroup.eq.mp hab
  rw [show b = a * (a⁻¹ * b) by group, mul_smul, hy _ hm]

lemma smul_rep_fix {A B : OrbitObj G} (f : A ⟶ B) {y : M} (hy : ∀ h ∈ B.H, h • y = y) :
    ∀ h ∈ A.H, h • (BAn.rep f • y) = BAn.rep f • y := fun h hh => by
  rw [← mul_smul, show h * BAn.rep f = BAn.rep f * ((BAn.rep f)⁻¹ * h * BAn.rep f) by group,
    mul_smul, hy _ (BAn.conj_rep_mem f hh)]

/-- The pull-back `B(G/H') → B(G/H)`, `u ↦ g₀ • u`. -/
def pbHom {A B : OrbitObj G} (f : A ⟶ B) : F.sub B.H →* F.sub A.H where
  toFun u := ⟨uact (BAn.rep f) u, F.smul_mem _ _ u.2.1, smul_rep_fix f u.2.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

/-- The underlying element of `M` of an element of `B(G/H)`. -/
abbrev fv {H : Subgroup G} (x : Additive (F.sub H)) : M :=
  (((Additive.toMul x : F.sub H) : Mˣ) : M)

/-- The underlying unit of an element of `B(G/H)`. -/
abbrev fu {H : Subgroup G} (x : Additive (F.sub H)) : Mˣ := ((Additive.toMul x : F.sub H) : Mˣ)

lemma fv_fix {H : Subgroup G} (x : Additive (F.sub H)) : ∀ h ∈ H, h • F.fv x = F.fv x :=
  (Additive.toMul x : F.sub H).2.2

lemma fv_injective {H : Subgroup G} : Function.Injective (F.fv (H := H)) :=
  fun _ _ h => Additive.toMul.injective (Subtype.ext (Units.ext h))

lemma fu_injective {H : Subgroup G} : Function.Injective (F.fu (H := H)) :=
  fun _ _ h => Additive.toMul.injective (Subtype.ext h)

lemma fu_add {H : Subgroup G} (x y : Additive (F.sub H)) : F.fu (x + y) = F.fu x * F.fu y := rfl

lemma fu_neg {H : Subgroup G} (x : Additive (F.sub H)) : F.fu (-x) = (F.fu x)⁻¹ := rfl

lemma fu_zero {H : Subgroup G} : F.fu (0 : Additive (F.sub H)) = 1 := rfl

/-- **The group-like monoid `B`** on `B^temp(G)⁰` (written additively). -/
def B : GrpOn.{u} (OrbitObj G) where
  obj A := Additive (F.sub A.H)
  pb f := (F.pbHom f).toAdditive
  pb_id A x := by
    apply F.fv_injective
    change BAn.rep (𝟙 A) • F.fv x = _
    refine (smul_eq_of_mk_eq (F.fv_fix x) ?_).trans (one_smul _ _)
    rw [BAn.mk_rep]; rfl
  pb_comp f g x := by
    apply F.fv_injective
    change BAn.rep (f ≫ g) • F.fv x = BAn.rep f • BAn.rep g • F.fv x
    rw [← mul_smul]
    refine smul_eq_of_mk_eq (F.fv_fix x) ?_
    rw [BAn.mk_rep, OrbitHom.comp_toFun, Function.comp_apply, ← BAn.mk_rep f, BAn.apply_mk_rep]
  pb_injective f x y h := by
    have h' : BAn.rep f • F.fv x = BAn.rep f • F.fv y := congrArg F.fv h
    exact F.fv_injective (smul_left_cancel _ h')
  pb_bijective_of_fsm {A B} f hf := by
    refine ⟨fun x y h => ?_, fun y => ?_⟩
    · have h' : BAn.rep f • F.fv x = BAn.rep f • F.fv y := congrArg F.fv h
      exact F.fv_injective (smul_left_cancel _ h')
    · have hb := OrbitHom.bijective_of_isFSM hf
      have hmem : ∀ b ∈ B.H, BAn.rep f * b * (BAn.rep f)⁻¹ ∈ A.H := fun b hb' => by
        have e : f.toFun (QuotientGroup.mk (BAn.rep f * b * (BAn.rep f)⁻¹)) =
            f.toFun (QuotientGroup.mk 1) := by
          rw [BAn.apply_mk_rep, BAn.apply_mk_rep, one_mul, inv_mul_cancel_right]
          refine QuotientGroup.eq.mpr ?_
          rw [mul_inv_rev, inv_mul_cancel_right]
          exact B.H.inv_mem hb'
        have := QuotientGroup.eq.mp (hb.1 e)
        simpa using A.H.inv_mem this
      refine ⟨Additive.ofMul ⟨uact (BAn.rep f)⁻¹ (F.fu y), F.smul_mem _ _ (Additive.toMul y).2.1,
        fun b hb' => ?_⟩, ?_⟩
      · change b • ((BAn.rep f)⁻¹ • F.fv y) = (BAn.rep f)⁻¹ • F.fv y
        rw [← mul_smul, show b * (BAn.rep f)⁻¹ = (BAn.rep f)⁻¹ * (BAn.rep f * b * (BAn.rep f)⁻¹)
          by group, mul_smul, F.fv_fix y _ (hmem b hb')]
      · apply F.fv_injective
        change BAn.rep f • (BAn.rep f)⁻¹ • F.fv y = F.fv y
        rw [smul_inv_smul]

lemma fv_pb {A A' : OrbitObj G} (f : A ⟶ A') (x : F.B.obj A') :
    F.fv (F.B.pb f x) = BAn.rep f • F.fv (H := A'.H) x := rfl

lemma fu_pb {A A' : OrbitObj G} (f : A ⟶ A') (x : F.B.obj A') :
    F.fu (F.B.pb f x) = uact (BAn.rep f) (F.fu (H := A'.H) x) := rfl

/-! ### The divisor map -/

lemma ord_smul_of_fix {H : Subgroup G} {u : Mˣ} (hfix : ∀ h ∈ H, h • (u : M) = u) {h : G}
    (hh : h ∈ H) (p : F.P) : F.ord (h • p) u = F.ord p u := by
  have e : uact h u = u := Units.ext (hfix h hh)
  have := F.ord_smul h p u
  rwa [e] at this

/-- The divisor of `u` as a function on `(G/H) × P`: `(gH, p) ↦ ord_{g⁻¹ • p}(u)`. -/
def divFun (H : Subgroup G) (u : Mˣ) : (G ⧸ H) × F.P → ℚ :=
  fun z => F.ord ((Quotient.out z.1)⁻¹ • z.2) u

lemma divFun_mk {H : Subgroup G} {u : Mˣ} (hfix : ∀ h ∈ H, h • (u : M) = u) (g : G) (p : F.P) :
    F.divFun H u (QuotientGroup.mk g, p) = F.ord (g⁻¹ • p) u := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
  change F.ord ((Quotient.out (QuotientGroup.mk g : G ⧸ H))⁻¹ • p) u = _
  rw [hh, mul_inv_rev, mul_smul]
  exact F.ord_smul_of_fix hfix (H.inv_mem h.2) _

lemma divFun_smul_eq {H : Subgroup G} {u : Mˣ} (hfix : ∀ h ∈ H, h • (u : M) = u) (g : G)
    (z : (G ⧸ H) × F.P) : F.divFun H u (g • z) = F.divFun H u z := by
  obtain ⟨x, p⟩ := z
  induction x using QuotientGroup.induction_on with
  | H g' =>
    change F.divFun H u (QuotientGroup.mk (g * g'), g • p) = _
    rw [F.divFun_mk hfix, F.divFun_mk hfix, mul_inv_rev, mul_smul, inv_smul_smul]

/-- **The divisor map `B → Φ^gp`**, into `PrimeDiv.divMonoid G P ℚ`. -/
def div : DivHom F.B (PrimeDiv.divMonoid G F.P ℚ).toGrpOn where
  app A := AddMonoidHom.mk' (fun x => ⟨F.divFun A.H (F.fu x),
    fun g z => F.divFun_smul_eq (F.fv_fix x) g z⟩)
    (fun x y => by
      apply Subtype.ext
      funext z
      change F.ord _ (F.fu x * F.fu y) = F.ord _ (F.fu x) + F.ord _ (F.fu y)
      exact F.ord_mul _ _ _)
  natural {A B} f x := by
    apply Subtype.ext
    funext ⟨z, p⟩
    induction z using QuotientGroup.induction_on with
    | H g =>
      change F.divFun A.H (uact (BAn.rep f) (F.fu x)) (QuotientGroup.mk g, p) =
        F.divFun B.H (F.fu x) (f.toFun (QuotientGroup.mk g), p)
      rw [F.divFun_mk (smul_rep_fix f (F.fv_fix x)), BAn.apply_mk_rep, F.divFun_mk (F.fv_fix x),
        mul_inv_rev, mul_smul, ← F.ord_smul (BAn.rep f) ((BAn.rep f)⁻¹ • g⁻¹ • p), smul_inv_smul]

lemma div_apply {A : OrbitObj G} (x : F.B.obj A) (g : G) (p : F.P) :
    (F.div.app A x).1 (QuotientGroup.mk g, p) = F.ord (g⁻¹ • p) (F.fu (H := A.H) x) :=
  F.divFun_mk (F.fv_fix x) g p

/-- **The tempered Frobenioid data of `F`**: `Φ₀` the `ℚ`-divisors on `P`, `B₀` the fixed
admissible functions, `div₀ = F.div`. -/
def data : TemperedFrobenioidData G where
  Φ₀ := PrimeDiv.divMonoid G F.P ℚ
  B₀ := F.B
  div₀ := F.div

/-- **It is a Frobenioid** ([FrdI], Theorem 5.2; `TemperedFrobenioidData.isFrobenioid`). -/
theorem data_isFrobenioid :
    IsFrobenioid (Model.toElem F.data.Φ₀ F.data.B₀ F.data.div₀) :=
  F.data.isFrobenioid

/-- **The kernel of the divisor map** on `B(G/H)`: the fixed admissible functions all of whose
orders vanish. -/
lemma div_eq_zero_iff {A : OrbitObj G} (x : F.B.obj A) :
    F.div.app A x = 0 ↔ ∀ p : F.P, F.ord p (F.fu (H := A.H) x) = 0 := by
  constructor
  · intro h p
    have := (F.div_apply x 1 p).symm.trans
      (congrArg (fun y : (PrimeDiv.divMonoid G F.P ℚ).obj A => y.1 (QuotientGroup.mk 1, p)) h)
    rw [inv_one, one_smul] at this
    exact this
  · intro h
    apply Subtype.ext
    funext ⟨z, p⟩
    induction z using QuotientGroup.induction_on with
    | H g => exact (F.div_apply x g p).trans (h _)

end FieldPrimes

end Iut.Frobenioid
