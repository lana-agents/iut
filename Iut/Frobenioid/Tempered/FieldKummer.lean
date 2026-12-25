/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Frobenioid.Tempered.FieldFrob

/-!
# Kummer rigidity of the rational functions of `FieldPrimes.data` (WP-H2d)

IUT I, Corollary 5.3 (iv), proof (`references/iut1.txt`, l.8872–8877):

> "the fact that α induces the identity on the rational function monoid follows immediately from
> the naturality of the Kummer map [...], which is injective by [EtTh], Proposition 3.2, (iii)".

This file proves a generic form of this step for the tempered Frobenioid data `F.data` of a field
`M` with a `G`-action (`FieldFrob.lean`): **a natural automorphism `θ` of the rational function
monoid `B` which preserves divisors is the identity**, given four properties of `F`
(`KummerInputs F`), stated and verified separately for each instance:

* `ons`: every open subgroup contains an open normal subgroup;
* `roots`: every element of `B(G/H)` has an `N`-th root in `B(G/H')` for some open normal
  `H' ≤ H` (the Kummer coverings exist among the coverings);
* `geom`: every root of unity `ζ ∈ U` is a *geometric* Kummer value: `ζ = τ(y)/y` for some `y` of
  a level `H'' ≤ H₀` and some `τ ∈ G` acting trivially on the constants of that level;
* `nodiv`: an element of the constants of a level `H` that is an `N`-th power of such an element
  for every `N > 0` is `1` (for `p`-adic fields of constants: `⋂_N (L^×)^N = 1`).

Here the *constants* are the admissible functions all of whose orders vanish (`IsConst`), i.e. the
elements of the kernel of the divisor map.

## The argument (`eq_self_of_kummer`)

Let `θ` be natural (compatible with all pull-backs of `B^temp(G)⁰`) and `div ∘ θ = div`. Then
`c(x) = θ(x)/x` lies in the constants for every `x`.

1. **Cyclotomic rigidity** (`fix_torsion`): `θ(ζ) = ζ` for roots of unity `ζ`. Write `ζ = τ(y)/y`
   with `τ` trivial on the constants of the level of `y` (`geom`); then
   `θ(ζ) = τ(θ y)/θ(y) = τ(y c(y))/(y c(y)) = ζ`. (IUT I uses the cyclotomic rigidity of
   [EtTh], Proposition 5.5 / Theorem 5.6, from the theta function; here the geometric Kummer
   coverings play this role. This works because `θ` already preserves divisors.)
2. **Kummer** (`eq_self_of_kummer`): for `x ∈ B(G/H)` and an `N`-th root `y` (`roots`),
   `σ(θ y)/θ(y) = θ(σ(y)/y) = σ(y)/y` for all `σ ∈ H` (naturality and step 1), so `c(y)` is a
   member of the constants of level `H` and `c(x) = c(y)^N`. This holds for every `N`, so
   `c(x) = 1` (`nodiv`).

This is a theorem about `F.data` for any `F` satisfying the inputs; it is not a statement about
IUT's `F_v` unless `F` is the genuine data (see `PrimeStrip/FaithfulTempFrob.lean`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Frobenioid

open CategoryTheory

universe u

namespace FieldPrimes

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {M : Type u} [Field M] [MulSemiringAction G M] (F : FieldPrimes G M)

/-! ### Two kinds of morphisms of `B^temp(G)⁰` -/

/-- The orbit object `G/H` of an open subgroup. -/
abbrev obj (H : Subgroup G) (hH : IsOpen (H : Set G)) : OrbitObj G := ⟨H, hH⟩

/-- **The projection `G/H' → G/H`** for `H' ≤ H`. -/
def proj {A A' : OrbitObj G} (h : A'.H ≤ A.H) : A' ⟶ A :=
  pointHom A' A (QuotientGroup.mk 1) fun x hx => by
    rw [MulAction.mem_stabilizer_iff, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    exact QuotientGroup.eq.mpr (by simpa using A.H.inv_mem (h hx))

/-- **The automorphism `gH ↦ gσH`** of `G/H` for `H` normal. -/
def rmul {A : OrbitObj G} (hN : A.H.Normal) (σ : G) : A ⟶ A :=
  pointHom A A (QuotientGroup.mk σ) fun x hx => by
    rw [MulAction.mem_stabilizer_iff, MulAction.Quotient.smul_mk, smul_eq_mul]
    refine QuotientGroup.eq.mpr ?_
    have := hN.conj_mem _ (A.H.inv_mem hx) σ⁻¹
    simpa [mul_assoc] using this

lemma fv_pb_pointHom {C A : OrbitObj G} (σ : G)
    (h : C.H ≤ MulAction.stabilizer G (QuotientGroup.mk σ : G ⧸ A.H)) (x : F.B.obj A) :
    F.fv (F.B.pb (pointHom C A (QuotientGroup.mk σ) h) x) = σ • F.fv (H := A.H) x := by
  rw [fv_pb]
  refine smul_eq_of_mk_eq (F.fv_fix x) ?_
  rw [BAn.mk_rep, pointHom_mk, one_smul]

lemma fuB_add {A : OrbitObj G} (x y : F.B.obj A) :
    F.fu (H := A.H) (x + y) = F.fu (H := A.H) x * F.fu (H := A.H) y := rfl

lemma fuB_neg {A : OrbitObj G} (x : F.B.obj A) : F.fu (H := A.H) (-x) = (F.fu (H := A.H) x)⁻¹ :=
  rfl

lemma fuB_sub {A : OrbitObj G} (x y : F.B.obj A) :
    F.fu (H := A.H) (x - y) = F.fu (H := A.H) x * (F.fu (H := A.H) y)⁻¹ := by
  rw [sub_eq_add_neg, fuB_add, fuB_neg]

lemma fuB_nsmul {A : OrbitObj G} (n : ℕ) (x : F.B.obj A) :
    F.fu (H := A.H) (n • x) = F.fu (H := A.H) x ^ n := rfl

lemma fuB_zero {A : OrbitObj G} : F.fu (H := A.H) (0 : F.B.obj A) = 1 := rfl

lemma fu_pb_proj {A A' : OrbitObj G} (h : A'.H ≤ A.H) (x : F.B.obj A) :
    F.fu (F.B.pb (proj h) x) = F.fu (H := A.H) x :=
  Units.ext ((F.fv_pb_pointHom 1 _ x).trans (one_smul _ _))

lemma fu_pb_rmul {A : OrbitObj G} (hN : A.H.Normal) (σ : G) (x : F.B.obj A) :
    F.fu (F.B.pb (rmul hN σ) x) = uact σ (F.fu (H := A.H) x) :=
  Units.ext (F.fv_pb_pointHom σ _ x)

/-! ### Constants and the inputs -/

/-- **Constants**: admissible functions with all orders `0` (the kernel of the divisor map). -/
def IsConst (u : Mˣ) : Prop := u ∈ F.U ∧ ∀ p : F.P, F.ord p u = 0

lemma isConst_one : F.IsConst 1 := ⟨F.U.one_mem, fun p => F.ord_one p⟩

lemma IsConst.mul {u v : Mˣ} (hu : F.IsConst u) (hv : F.IsConst v) : F.IsConst (u * v) :=
  ⟨F.U.mul_mem hu.1 hv.1, fun p => by rw [F.ord_mul, hu.2, hv.2, add_zero]⟩

lemma IsConst.inv {u : Mˣ} (hu : F.IsConst u) : F.IsConst u⁻¹ :=
  ⟨F.U.inv_mem hu.1, fun p => by rw [F.ord_inv, hu.2, neg_zero]⟩

lemma isConst_of_pow_eq_one {u : Mˣ} (hu : u ∈ F.U) {N : ℕ} (hN : 0 < N) (h : u ^ N = 1) :
    F.IsConst u := by
  refine ⟨hu, fun p => ?_⟩
  have e : ∀ n : ℕ, F.ord p (u ^ n) = n * F.ord p u := fun n => by
    induction n with
    | zero => rw [pow_zero, F.ord_one, Nat.cast_zero, zero_mul]
    | succ n ih => rw [pow_succ, F.ord_mul, ih]; push_cast; ring
  have := e N
  rw [h, F.ord_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (by exact_mod_cast hN.ne')

lemma isConst_fu_iff {A : OrbitObj G} (x : F.B.obj A) :
    F.IsConst (F.fu (H := A.H) x) ↔ F.div.app A x = 0 := by
  rw [div_eq_zero_iff]
  exact ⟨fun h => h.2, fun h => ⟨(Additive.toMul x).2.1, h⟩⟩

variable (G) in
/-- **Input `ons`**: open subgroups contain open normal subgroups. -/
def Ons : Prop :=
  ∀ H : Subgroup G, IsOpen (H : Set G) → ∃ H' : Subgroup G, IsOpen (H' : Set G) ∧ H'.Normal ∧ H' ≤ H

/-- **Input `roots`**: `N`-th roots exist at some open normal level. -/
def Roots : Prop :=
  ∀ (H : Subgroup G), IsOpen (H : Set G) → ∀ u ∈ F.sub H, ∀ N : ℕ, 0 < N →
    ∃ H' : Subgroup G, IsOpen (H' : Set G) ∧ H'.Normal ∧ H' ≤ H ∧ ∃ y ∈ F.sub H', y ^ N = u

/-- **Input `geom`**: roots of unity are geometric Kummer values: `ζ = τ(y)/y` with `τ` trivial on
the constants of the level of `y`. -/
def Geom : Prop :=
  ∀ (ζ : Mˣ) (N : ℕ), 0 < N → ζ ^ N = 1 → ζ ∈ F.U →
    ∀ H₀ : Subgroup G, IsOpen (H₀ : Set G) → H₀.Normal →
    ∃ H'' : Subgroup G, IsOpen (H'' : Set G) ∧ H''.Normal ∧ H'' ≤ H₀ ∧
      ∃ y ∈ F.sub H'', ∃ τ : G, uact τ y = ζ * y ∧
        ∀ c ∈ F.sub H'', F.IsConst c → uact τ c = c

/-- **Input `nodiv`**: constants of a level have no nontrivial divisible elements at that level. -/
def NoDiv : Prop :=
  ∀ (H : Subgroup G), IsOpen (H : Set G) → ∀ c ∈ F.sub H, F.IsConst c →
    (∀ N : ℕ, 0 < N → ∃ d ∈ F.sub H, F.IsConst d ∧ d ^ N = c) → c = 1

/-- **The inputs of the Kummer argument** (see the module docstring):
`ons ∧ roots ∧ geom ∧ nodiv`. -/
def KummerInputs : Prop := Ons G ∧ F.Roots ∧ F.Geom ∧ F.NoDiv

/-! ### The theorem -/

variable {F}
variable (θ : ∀ A : OrbitObj G, F.B.obj A →+ F.B.obj A)
  (hnat : ∀ {A A' : OrbitObj G} (f : A ⟶ A') (x : F.B.obj A'),
    θ A (F.B.pb f x) = F.B.pb f (θ A' x))
  (hdiv : ∀ (A : OrbitObj G) (x : F.B.obj A), F.div.app A (θ A x) = F.div.app A x)

include hdiv in
/-- `θ(x) − x` lies in the constants. -/
lemma isConst_sub (A : OrbitObj G) (x : F.B.obj A) : F.IsConst (F.fu (H := A.H) (θ A x - x)) := by
  rw [isConst_fu_iff, map_sub, hdiv, sub_self]

/-- An element of `B(G/H)` from a unit. -/
abbrev mkB {A : OrbitObj G} (y : Mˣ) (hy : y ∈ F.sub A.H) : F.B.obj A := Additive.ofMul ⟨y, hy⟩

include hnat in
/-- `θ` commutes with pull-backs along projections (as maps of units). -/
lemma theta_pb_proj {A A' : OrbitObj G} (h : A'.H ≤ A.H) (x : F.B.obj A) :
    F.fu (θ A' (F.B.pb (proj h) x)) = F.fu (H := A.H) (θ A x) := by
  rw [hnat, fu_pb_proj]

include hnat in
/-- `θ` fixes `x` iff it fixes a pull-back of `x`. -/
lemma theta_eq_iff_pb {A A' : OrbitObj G} (h : A'.H ≤ A.H) (x : F.B.obj A) :
    θ A x = x ↔ θ A' (F.B.pb (proj h) x) = F.B.pb (proj h) x := by
  rw [hnat]
  exact ⟨fun e => by rw [e], fun e => F.B.pb_injective _ e⟩

include hnat hdiv in
/-- **Cyclotomic rigidity from geometric Kummer coverings**: `θ` fixes roots of unity. -/
theorem fix_torsion (hK : F.KummerInputs) (A : OrbitObj G) (z : F.B.obj A) {N : ℕ} (hN : 0 < N)
    (hz : F.fu (H := A.H) z ^ N = 1) : θ A z = z := by
  obtain ⟨H₀, hH₀o, hH₀n, hH₀le⟩ := hK.1 A.H A.isOpen
  obtain ⟨H'', hH''o, hH''n, hH''le, y, hy, τ, hτy, hτc⟩ :=
    hK.2.2.1 (F.fu z) N hN hz (Additive.toMul z).2.1 H₀ hH₀o hH₀n
  let A'' : OrbitObj G := obj H'' hH''o
  have hle : A''.H ≤ A.H := hH''le.trans hH₀le
  rw [theta_eq_iff_pb θ hnat hle]
  let Y : F.B.obj A'' := mkB y hy
  let TY : F.B.obj A'' := F.B.pb (rmul hH''n τ) Y
  have hz' : F.B.pb (proj hle) z = TY - Y := by
    apply F.fu_injective
    rw [fu_pb_proj, fuB_sub, fu_pb_rmul]
    change F.fu z = uact τ y * y⁻¹
    rw [hτy, mul_inv_cancel_right]
  have hc := isConst_sub θ hdiv A'' Y
  have hcfix : F.B.pb (rmul hH''n τ) (θ A'' Y - Y) = θ A'' Y - Y := by
    apply F.fu_injective
    rw [fu_pb_rmul]
    exact hτc _ (Additive.toMul (θ A'' Y - Y)).2 hc
  rw [hz', map_sub, hnat]
  have e : θ A'' Y = Y + (θ A'' Y - Y) := by abel
  rw [e, map_add, hcfix]
  abel

include hnat hdiv in
/-- **Kummer rigidity**: a natural, divisor-preserving automorphism `θ` of `B` is the identity
(see the module docstring for the argument). -/
theorem eq_self_of_kummer (hK : F.KummerInputs) (A : OrbitObj G) (x : F.B.obj A) : θ A x = x := by
  have hc := isConst_sub θ hdiv A x
  -- `c(x)` is an `N`-th power of an element of the constants of level `H`, for every `N`
  have hpow : ∀ N : ℕ, 0 < N → ∃ d ∈ F.sub A.H, F.IsConst d ∧ d ^ N = F.fu (θ A x - x) := by
    intro N hN
    obtain ⟨H', hH'o, hH'n, hH'le, y, hy, hyN⟩ :=
      hK.2.1 A.H A.isOpen (F.fu x) (Additive.toMul x).2 N hN
    let A' : OrbitObj G := obj H' hH'o
    let Y : F.B.obj A' := mkB y hy
    have hYN : N • Y = F.B.pb (proj hH'le) x := by
      apply F.fu_injective
      rw [fu_pb_proj]
      change F.fu Y ^ N = F.fu x
      exact hyN
    set c : F.B.obj A' := θ A' Y - Y with hcdef
    have hcc : F.IsConst (F.fu c) := isConst_sub θ hdiv A' Y
    -- `c` is fixed by `H`
    have hcfix : ∀ σ ∈ A.H, σ • F.fv c = F.fv c := by
      intro σ hσ
      have hζ : (F.fu (F.B.pb (rmul hH'n σ) Y - Y)) ^ N = 1 := by
        rw [fuB_sub, fu_pb_rmul, mul_pow, inv_pow, ← map_pow, ← fuB_nsmul, hYN, fu_pb_proj]
        have : uact σ (F.fu (H := A.H) x) = F.fu x := Units.ext (F.fv_fix x σ hσ)
        rw [this, mul_inv_cancel]
      have h1 := fix_torsion θ hnat hdiv hK A' _ hN hζ
      rw [map_sub, hnat] at h1
      -- `σ(θ Y) − θ Y = σ Y − Y`, hence `σ c = c`
      have h2 : F.B.pb (rmul hH'n σ) c = c := by
        rw [hcdef, map_sub]
        exact sub_eq_sub_iff_sub_eq_sub.mp h1
      have := congrArg F.fu h2
      rw [fu_pb_rmul] at this
      exact congrArg Units.val this
    refine ⟨F.fu c, ⟨(Additive.toMul c).2.1, hcfix⟩, hcc, ?_⟩
    -- `c(x) = c^N`
    have e : N • c = F.B.pb (proj hH'le) (θ A x - x) := by
      rw [hcdef, smul_sub, ← map_nsmul, hYN, hnat, map_sub]
    have := congrArg F.fu e
    rw [fu_pb_proj] at this
    rw [← this]
    rfl
  have h1 := hK.2.2.2 A.H A.isOpen _ (Additive.toMul (θ A x - x)).2 hc hpow
  have h2 : θ A x - x = 0 := F.fu_injective (h1.trans (fuB_zero (F := F)).symm)
  exact sub_eq_zero.1 h2

end FieldPrimes

end Iut.Frobenioid
