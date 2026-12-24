/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.PivTateFrob
import Iut.Multiradial.PrimeStrip.ModelAutRigid
import Iut.Multiradial.PrimeStrip.Transport

/-!
# A deck translation of `tempFrobV` over the identity of `D_v` (P-Cor53iv)

IUT I, Corollary 5.3 (iv) (`references/iut1.txt`; MR18 T10) says that for `v ∈ V^bad` the map
`Aut(F_v) → Aut(D_v)` is bijective. WP-H2a (`Multiradial/Theater/HT.lean`, `cor53iv_tempSlotV`)
reduced the named input `Cor53iv` for the slot `tempSlotV` to `AutRigid` (injectivity) and
`TempAutLift` (surjectivity) of the model `tempFrobV` (`PrimeStrip/PivTateFrob.lean`).

This file shows that **`AutRigid` fails for the model `tempFrobV` as it is defined in this
repository**, under one hypothesis on `Π_v` (`IdNatTrivial`, see below). So `Cor53iv` for
`tempSlotV` cannot be proved as stated. This is a defect of the model, not a statement about
IUT I.

## Why

`tempFrobV = radDataL …` (`Frobenioid/Tempered/EllDescent.lean`) is built from the action
`γ = galDeckV : Π_v → GalDeck = Deck ⋊ IsoAut` on `Mero 𝕂_v` and on the elliptic prime set
`P = ℤ ⊕ Cusps` of `Ÿ_∞ = 𝔾_m^an`. Its rational functions `B₀(Π_v/H)` are the `γ(H)`-fixed
log-meromorphic functions **defined over `K_v`**, and its divisors `Φ₀(Π_v/H)` are the
`H`-invariant `ℚ`-valued functions on `(Π_v/H) × P`. The Galois part of `γ` fixes `K_v`, so `Π_v`
acts on both monoids through the deck part only, in the abelian group `Deck = ±s^ℤ`.

Let `c₀ ∈ Deck` lie in `K_v^×` (for example `c₀ = s_v`, `q_v = s_v²`). Then `x₀ = (c₀, 1)`
commutes with the image of `γ` (`deckElt_comm`). Acting by `x₀` on functions and on `P`
commutes with all pull-backs. This gives **`deckTransIso`**, an automorphism of the model
Frobenioid whose base equivalence is the identity of `B^temp(Π_v)⁰`. On divisors it is the
translation `ρ_{c₀}` (`(z, p) ↦ (z, x₀⁻¹ • p)`, `PrimeDiv.transl`).

A 2-isomorphism `deckTransIso ⟹ id` (`FrobCat.Iso.Rel`, IUT I §0) would contain a natural
automorphism `β` of the identity functor of `B^temp(Π_v)⁰` with `β^* = ρ_{c₀}` on every
`Φ₀(A)` (`exists_natAut_of_rel`). If `β` is the identity, then `ρ_{c₀} = id`. But `ρ_{c₀}` moves
the prime divisor of an orbit that `c₀` does not preserve. At `tempFrobV` with `c₀ = s_v`, take
`H = χ_v⁻¹(2ℤ)` and the component `0`: it goes to the component `-1`, which is not in its
`H`-orbit (`not_mem_orbit_tempFrobV`).

## The hypothesis `IdNatTrivial`

`IdNatTrivial G`: every natural automorphism of the identity functor of `B^temp(G)⁰` is the
identity. For a group that is complete for its open normal subgroups (as `Π_v` is,
`tempRecon_of_countable`), such automorphisms correspond to central elements of `G`. So
`IdNatTrivial Π_v` should follow from the triviality of the centre of `Π_v`. That in turn should
follow from the temp-slimness of `π₁^temp(X̲_v)`: [SemiAnbd] (= [Mzk14], Publ. RIMS 42 (2006)),
Example 3.10, last sentence, the same source as the debt `TempSlimPiX`. **This file does not
prove that derivation.** `IdNatTrivial` is an explicit hypothesis of the refutation below. It is
not an input of any positive result, and is not added to `scripts/debts.txt`.

## Main results

* `PrimeDiv.transl τ`: the automorphism `x ↦ x ∘ (id × τ)` of `Φ^gp` for a permutation `τ` of
  `P` that commutes with `G`. It preserves effectivity and commutes with pull-backs.
* `deckElt_comm`: `x₀ = (c₀, 1)` commutes with `γ(G)` if `c₀ ∈ φ(L)`.
* `deckB`: `y ↦ x₀ • y` on `B_L(A)`, compatible with pull-backs and with `div` (`deckB_div`).
* `deckTransIso`: the automorphism of `modelFrob (radDataL …)` over `Equivalence.refl`. It is
  built by `FrobCat.Iso.ofTransport`; its existence is a construction, not a theorem of IUT.
* `exists_natAut_of_rel`: what a 2-isomorphism `deckTransIso ⟹ id` would give.
* **`not_autRigid_radDataL`**: if `IdNatTrivial G` holds and `x₀` moves some `G`-orbit of
  `(G/H) × P` off itself, then `(modelFrob (radDataL …)).AutRigid` is false.
* **`not_autRigid_tempFrobV`**: `¬ (tempFrob (tempDataV D) v hv).AutRigid`, given
  `IdNatTrivial (Piv D v)`.
* **`not_cor53iv_tempSlotV`** (in `Multiradial/Theater/HT.lean`): `¬ (tempSlotV D).Cor53iv`,
  given `IdNatTrivial Π_v` at some `v ∈ V^bad`.

What this means: `Cor53iv` for `tempSlotV` (and `AutRigid` of `tempFrobV`) is **false**, given
`IdNatTrivial` at one `v ∈ V^bad`. The genuine `F_v` of IUT I, Example 3.2 has functions over the
fields of constants of all tempered coverings, and `Π_v` acts on them faithfully. The model sees
`Π_v` only through `Deck × Gal(𝕂_v/K_v)`, which acts on `K_v`-rational data through `Deck`. A
model for which Corollary 5.3 (iv) can hold needs the radical layers and the constant extensions
(`ROADMAP.md` §MR18, "Open: a lift to radical layers").
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut

namespace Frobenioid

/-! ### Translations of the divisor monoid of a set of primes -/

namespace PrimeDiv

open CategoryTheory

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {P : Type}
  [MulAction G P]

/-- **The translation `x ↦ x ∘ (id × τ)` of `Φ^gp(A)`** for a permutation `τ` of `P` that commutes
with the action of `G`. -/
def transl (τ : P ≃ P) (hτ : ∀ (g : G) (p : P), τ (g • p) = g • τ p) (A : OrbitObj G) :
    (divMonoid G P ℚ).obj A ≃+ (divMonoid G P ℚ).obj A where
  toFun x := ⟨fun z => x.1 (z.1, τ z.2), fun g z => by
    change x.1 (g • z.1, τ (g • z.2)) = x.1 (z.1, τ z.2)
    rw [hτ]
    exact x.2 g (z.1, τ z.2)⟩
  invFun x := ⟨fun z => x.1 (z.1, τ.symm z.2), fun g z => by
    have h : τ.symm (g • z.2) = g • τ.symm z.2 :=
      τ.injective (by rw [hτ, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    change x.1 (g • z.1, τ.symm (g • z.2)) = x.1 (z.1, τ.symm z.2)
    rw [h]
    exact x.2 g (z.1, τ.symm z.2)⟩
  left_inv x := Subtype.ext (funext fun z => by
    change x.1 (z.1, τ (τ.symm z.2)) = x.1 z
    rw [Equiv.apply_symm_apply])
  right_inv x := Subtype.ext (funext fun z => by
    change x.1 (z.1, τ.symm (τ z.2)) = x.1 z
    rw [Equiv.symm_apply_apply])
  map_add' _ _ := rfl

lemma transl_apply (τ : P ≃ P) (hτ : ∀ (g : G) (p : P), τ (g • p) = g • τ p) {A : OrbitObj G}
    (x : (divMonoid G P ℚ).obj A) (z : (G ⧸ A.H) × P) :
    (transl τ hτ A x).1 z = x.1 (z.1, τ z.2) := rfl

lemma transl_pos (τ : P ≃ P) (hτ : ∀ (g : G) (p : P), τ (g • p) = g • τ p) (A : OrbitObj G)
    (x : (divMonoid G P ℚ).obj A) :
    x ∈ (divMonoid G P ℚ).pos A ↔ transl τ hτ A x ∈ (divMonoid G P ℚ).pos A := by
  refine ⟨fun h z => h _, fun h z => ?_⟩
  have := h (z.1, τ.symm z.2)
  rwa [transl_apply, Equiv.apply_symm_apply] at this

lemma transl_pb (τ : P ≃ P) (hτ : ∀ (g : G) (p : P), τ (g • p) = g • τ p) {A A' : OrbitObj G}
    (f : A ⟶ A') (x : (divMonoid G P ℚ).obj A') :
    transl τ hτ A ((divMonoid G P ℚ).pb f x) = (divMonoid G P ℚ).pb f (transl τ hτ A' x) := rfl

/-- `τ⁻¹` commutes with `G` if `τ` does. -/
lemma symm_comm (τ : P ≃ P) (hτ : ∀ (g : G) (p : P), τ (g • p) = g • τ p) (g : G) (p : P) :
    τ.symm (g • p) = g • τ.symm p :=
  τ.injective (by rw [hτ, Equiv.apply_symm_apply, Equiv.apply_symm_apply])

/-- **A translation that moves an orbit off itself is not the identity**: if `(z.1, τ z.2)` is
not in the `G`-orbit of `z`, then `transl τ` does not fix the prime divisor `ind z`. -/
lemma transl_ind_ne (τ : P ≃ P) (hτ : ∀ (g : G) (p : P), τ (g • p) = g • τ p) {A : OrbitObj G}
    (z : (G ⧸ A.H) × P) (hz : ((z.1, τ z.2) : (G ⧸ A.H) × P) ∉ MulAction.orbit G z) :
    transl τ hτ A (ind (Λ := ℚ) z) ≠ ind z := by
  intro h
  have e := congrArg (fun x : (divMonoid G P ℚ).obj A => x.1 z) h
  simp only [transl_apply, ind_apply, if_neg hz, if_pos (MulAction.mem_orbit_self z)] at e
  exact zero_ne_one e

end PrimeDiv

/-! ### The deck translation `x₀ = (c₀, 1)` of `radDataL` -/

namespace BAn

open CategoryTheory TateCurvesTheta

variable {L : Type} [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
  {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {t : TateParameter K} {φ : L →+* K} {hφ : ∀ x, ‖φ x‖ = ‖x‖}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {γ : G →* GalDeck t}
  {s : Kˣ} {hval : ValueGroupRat t} {hs : (s : K) ^ 2 = t.q}

/-- `x₀ = (c₀, 1) ∈ Deck ⋊ IsoAut`. -/
abbrev deckElt (c₀ : Deck t) : GalDeck t := SemidirectProduct.inl c₀

/-- **`x₀ = (c₀, 1)` commutes with every `γ(g)`** if the Galois parts of `γ` fix `c₀`. -/
lemma deckElt_comm {c₀ : Deck t} (hc₀ : ∀ g : G, galOnDeck t (γ g).right c₀ = c₀) (g : G) :
    deckElt c₀ * γ g = γ g * deckElt c₀ := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.inl_left,
      SemidirectProduct.inl_right, map_one, MulAut.one_apply, hc₀, mul_comm]
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.inl_right,
      one_mul, mul_one]

/-- The Galois parts of an `L`-rational action fix every `c₀ ∈ φ(L)^×`. -/
lemma galOnDeck_fix (hγ : IsLRat φ γ) {c₀ : Deck t} (hc₀ : ∃ c : Lˣ,
    Units.map φ.toMonoidHom c = (c₀ : Kˣ)) (g : G) : galOnDeck t (γ g).right c₀ = c₀ := by
  obtain ⟨c, hc⟩ := hc₀
  refine Subtype.ext (Units.ext ?_)
  rw [galOnDeck_apply, Deck.coe_gal, IsoAut.coe_u, ← hc]
  exact (hγ g).1.2 c

/-- The action of `x₀` on `Mero K` commutes with that of `γ(g)`. -/
lemma galDeckHom_comm {c₀ : Deck t} (hc₀ : ∀ g : G, galOnDeck t (γ g).right c₀ = c₀) (g : G)
    (y : Mero K) :
    galDeckHom t (γ g) (galDeckHom t (deckElt c₀) y) =
      galDeckHom t (deckElt c₀) (galDeckHom t (γ g) y) := by
  change (galDeckHom t (γ g) * galDeckHom t (deckElt c₀)) y =
    (galDeckHom t (deckElt c₀) * galDeckHom t (γ g)) y
  rw [← map_mul, ← map_mul, deckElt_comm hc₀ g]

/-- `x₀⁻¹` commutes with every `γ(g)`. -/
lemma deckElt_inv_comm {c₀ : Deck t} (hc₀ : ∀ g : G, galOnDeck t (γ g).right c₀ = c₀) (g : G) :
    (deckElt c₀)⁻¹ * γ g = γ g * (deckElt c₀)⁻¹ := by
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← deckElt_comm hc₀ g, mul_assoc, mul_inv_cancel,
    mul_one]

variable (γ) in
/-- **The permutation `p ↦ x₀⁻¹ • p` of the elliptic prime set** (`PrimeAct`, the `G`-set of
`radDataL`). -/
def deckPerm (c₀ : Deck t) : PrimeAct ((galDeckPerm t).comp γ) ≃ PrimeAct ((galDeckPerm t).comp γ) :=
  MulAction.toPerm (α := GalDeck t) (β := EllPrime t) (deckElt c₀)⁻¹

lemma deckPerm_apply (c₀ : Deck t) (p : PrimeAct ((galDeckPerm t).comp γ)) :
    deckPerm γ c₀ p = (show PrimeAct ((galDeckPerm t).comp γ) from
      ((deckElt c₀)⁻¹ • (show EllPrime t from p) : EllPrime t)) := rfl

lemma deckPerm_comm {c₀ : Deck t} (hc₀ : ∀ g : G, galOnDeck t (γ g).right c₀ = c₀) (g : G)
    (p : PrimeAct ((galDeckPerm t).comp γ)) : deckPerm γ c₀ (g • p) = g • deckPerm γ c₀ p := by
  change (deckElt c₀)⁻¹ • (γ g • (show EllPrime t from p)) =
    γ g • ((deckElt c₀)⁻¹ • (show EllPrime t from p))
  rw [← mul_smul, ← mul_smul, deckElt_inv_comm hc₀ g]

/-! #### `x₀` on the rational functions `B_L` -/

variable (γ) in
/-- `x₀` as a ring automorphism of `GalDeckMero γ` (`= Mero K`). -/
abbrev deckAut (c₀ : Deck t) : GalDeckMero γ ≃+* GalDeckMero γ := galDeckHom t (deckElt c₀)

include hval hs in
/-- `x₀` maps nonzero log-meromorphic radicals to such, and `div(x₀ • y) = div(y) ∘ x₀⁻¹`
(`actCompat_galDeck` for the identity of `GalDeck t`). -/
lemma deckAut_actCompat (c₀ : Deck t) {y : GalDeckMero γ} (hy0 : y ≠ 0) (hr : Mero.IsRad K y)
    (hl : IsLogRad t y) :
    Mero.IsRad K (deckAut γ c₀ y) ∧ IsLogRad t (deckAut γ c₀ y) ∧
      ∀ p : EllPrime t, rEllDiv t s (deckAut γ c₀ y) p = rEllDiv t s y ((deckElt c₀)⁻¹ • p) :=
  actCompat_galDeck (MonoidHom.id (GalDeck t)) hval hs (deckElt c₀)
    (show GalDeckMero (MonoidHom.id (GalDeck t)) from y) hy0 hr hl

/-- `x₀` maps the functions defined over `L` to such, for `c₀ ∈ φ(L)^×`. -/
lemma deckAut_map_mem {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    (z : Mero L) : ∃ z' : Mero L, deckAut γ c₀ (Mero.map φ hφ z) = Mero.map φ hφ z' := by
  obtain ⟨c, hc⟩ := hc₀
  refine ⟨Mero.scale c⁻¹ z, ?_⟩
  change galDeckHom t (deckElt c₀) (Mero.map φ hφ z) = _
  rw [galDeckHom_apply, SemidirectProduct.inl_right, SemidirectProduct.inl_left,
    Mero.gal_map_of_fix φ hφ _ (one_mem _), Mero.map_scale, map_inv, hc, Subgroup.coe_inv]

variable (hγ : IsLRat φ γ)

include hγ in
/-- The element `x₀ • y` of `radSub` for `y ∈ radSub`. -/
lemma deckAut_mem_radSub {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    {H : Subgroup G} (u : radSub t (R := GalDeckMero γ) H) :
    Units.map (deckAut γ c₀ : GalDeckMero γ →* GalDeckMero γ) (u : (GalDeckMero γ)ˣ) ∈
      radSub t (R := GalDeckMero γ) H := by
  obtain ⟨h1, h2, -⟩ := deckAut_actCompat (hval := hval) (hs := hs) c₀ (u : (GalDeckMero γ)ˣ).ne_zero
    u.2.1 u.2.2.1
  refine ⟨h1, h2, fun g hg => ?_⟩
  change galDeckHom t (γ g) (galDeckHom t (deckElt c₀) ((u : (GalDeckMero γ)ˣ) : Mero K)) =
    galDeckHom t (deckElt c₀) ((u : (GalDeckMero γ)ˣ) : Mero K)
  rw [galDeckHom_comm (galOnDeck_fix hγ hc₀) g]
  exact congrArg (galDeckHom t (deckElt c₀)) (u.2.2.2 g hg)

variable (φ hφ γ s hval hs hγ) in
/-- **`x₀` on `B_L(A)`**: `y ↦ x₀ • y`, for `c₀ ∈ φ(L)^×`. -/
def deckB {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ)) (A : OrbitObj G) :
    (radBL φ hφ γ s hval hs hγ).obj A →+ (radBL φ hφ γ s hval hs hγ).obj A where
  toFun x := ⟨Additive.ofMul ⟨_, deckAut_mem_radSub (hval := hval) (hs := hs) hγ hc₀
      (Additive.toMul x.1)⟩, by
    obtain ⟨z, hz⟩ := x.2
    obtain ⟨z', hz'⟩ := deckAut_map_mem (hφ := hφ) (γ := γ) hc₀ z
    refine ⟨z', ?_⟩
    change deckAut γ c₀ (rv x.1) = _
    rw [hz]
    exact hz'⟩
  map_zero' := Subtype.ext (rv_injective (map_one (deckAut γ c₀)))
  map_add' x y := Subtype.ext (rv_injective (map_mul (deckAut γ c₀) (rv x.1) (rv y.1)))

lemma rv_deckB {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    {A : OrbitObj G} (x : (radBL φ hφ γ s hval hs hγ).obj A) :
    rv (deckB φ hφ γ s hval hs hγ hc₀ A x).1 = deckAut γ c₀ (rv x.1) := rfl

lemma rv_radBL_pb {A A' : OrbitObj G} (f : A ⟶ A') (x : (radBL φ hφ γ s hval hs hγ).obj A') :
    rv ((radBL φ hφ γ s hval hs hγ).pb f x).1 = galDeckHom t (γ (rep f)) (rv x.1) := rfl

/-- `deckB` commutes with the pull-backs of `B_L`. -/
lemma deckB_pb {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    {A A' : OrbitObj G} (f : A ⟶ A') (x : (radBL φ hφ γ s hval hs hγ).obj A') :
    deckB φ hφ γ s hval hs hγ hc₀ A ((radBL φ hφ γ s hval hs hγ).pb f x) =
      (radBL φ hφ γ s hval hs hγ).pb f (deckB φ hφ γ s hval hs hγ hc₀ A' x) :=
  Subtype.ext (rv_injective (galDeckHom_comm (galOnDeck_fix hγ hc₀) (rep f) (rv x.1)).symm)

/-- `deckB` for `c₀⁻¹` inverts `deckB` for `c₀`. -/
lemma deckB_inv {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    (hc₀' : ∃ c : Lˣ, Units.map φ.toMonoidHom c = ((c₀⁻¹ : Deck t) : Kˣ))
    {A : OrbitObj G} (x : (radBL φ hφ γ s hval hs hγ).obj A) :
    deckB φ hφ γ s hval hs hγ hc₀ A (deckB φ hφ γ s hval hs hγ hc₀' A x) = x := by
  refine Subtype.ext (rv_injective ?_)
  change (galDeckHom t (deckElt c₀) * galDeckHom t (deckElt c₀⁻¹)) (rv x.1) = rv x.1
  rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  rfl

lemma deckB_inv' {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    (hc₀' : ∃ c : Lˣ, Units.map φ.toMonoidHom c = ((c₀⁻¹ : Deck t) : Kˣ))
    {A : OrbitObj G} (x : (radBL φ hφ γ s hval hs hγ).obj A) :
    deckB φ hφ γ s hval hs hγ hc₀' A (deckB φ hφ γ s hval hs hγ hc₀ A x) = x := by
  refine Subtype.ext (rv_injective ?_)
  change (galDeckHom t (deckElt c₀⁻¹) * galDeckHom t (deckElt c₀)) (rv x.1) = rv x.1
  rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  rfl

/-- **`deckB` is compatible with the divisor map**: `div(x₀ • y) = ρ_{c₀}(div y)`. -/
lemma deckB_div {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    {A : OrbitObj G} (x : (radBL φ hφ γ s hval hs hγ).obj A) :
    (radDataL φ hφ γ s hval hs hγ).div₀.app A (deckB φ hφ γ s hval hs hγ hc₀ A x) =
      PrimeDiv.transl (deckPerm γ c₀) (deckPerm_comm (galOnDeck_fix hγ hc₀)) A
        ((radDataL φ hφ γ s hval hs hγ).div₀.app A x) := by
  refine Subtype.ext (funext fun z => ?_)
  obtain ⟨-, -, h3⟩ := deckAut_actCompat (hval := hval) (hs := hs) c₀ (rv_ne_zero x.1)
    (rv_isRad x.1) (rv_isLogRad x.1)
  change rEllDiv t s (deckAut γ c₀ (rv x.1)) _ =
    rEllDiv t s (rv x.1) (show EllPrime t from (Quotient.out z.1)⁻¹ • deckPerm γ c₀ z.2)
  rw [h3, ← deckPerm_comm (galOnDeck_fix hγ hc₀)]
  rfl

end BAn

end Frobenioid

/-! ### The automorphism `deckTransIso` and the failure of `AutRigid` -/

namespace Multiradial

namespace PrimeStrip

open CategoryTheory Iut.Frobenioid Iut.Frobenioid.BAn TateCurvesTheta

/-- **Natural automorphisms of the identity of `B^temp(G)⁰` are trivial** (explicit hypothesis of
the refutation `not_autRigid_radDataL`; see the module docstring: for a group complete for its
open normal subgroups this should follow from the triviality of the centre, which for `Π_v` should
follow from [SemiAnbd], Example 3.10; neither step is proved here). -/
def IdNatTrivial (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (β : 𝟭 (OrbitObj G) ≅ 𝟭 (OrbitObj G)) (A : OrbitObj G), β.hom.app A = 𝟙 A

variable {L : Type} [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
  {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {t : TateParameter K} (φ : L →+* K) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (γ : G →* GalDeck t)
  (s : Kˣ) (hval : ValueGroupRat t) (hs : (s : K) ^ 2 = t.q) (hγ : IsLRat φ γ)
  {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
  (hc₀' : ∃ c : Lˣ, Units.map φ.toMonoidHom c = ((c₀⁻¹ : Deck t) : Kˣ))

/-- The model Frobenioid of `radDataL`. -/
abbrev radFrob : FrobCat :=
  modelFrob (radDataL φ hφ γ s hval hs hγ).Φ₀ (radDataL φ hφ γ s hval hs hγ).B₀
    (radDataL φ hφ γ s hval hs hγ).div₀

/-- **The deck translation by `c₀ ∈ Deck ∩ φ(L)^×` as an automorphism of the model Frobenioid of
`radDataL`** (a construction, `FrobCat.Iso.ofTransport`): base equivalence the identity of
`B^temp(G)⁰`, `ρ_{c₀} = PrimeDiv.transl (deckPerm γ c₀)` on `Φ₀`, `y ↦ x₀ • y` on `B₀`. -/
def deckTransIso : (radFrob φ hφ γ s hval hs hγ).Iso (radFrob φ hφ γ s hval hs hγ) :=
  FrobCat.Iso.ofTransport CategoryTheory.Equivalence.refl
    (PrimeDiv.transl (deckPerm γ c₀) (deckPerm_comm (galOnDeck_fix hγ hc₀)))
    (PrimeDiv.transl_pos _ _) (fun f x => PrimeDiv.transl_pb _ _ f x)
    (deckB φ hφ γ s hval hs hγ hc₀) (fun f x => deckB_pb φ hφ γ s hval hs hγ hc₀ f x)
    (fun A x => deckB_div φ hφ γ s hval hs hγ hc₀ x)
    (fun A => (PrimeDiv.transl (deckPerm γ c₀) (deckPerm_comm (galOnDeck_fix hγ hc₀)) A).symm)
    (fun A x => by
      rw [PrimeDiv.transl_pos (deckPerm γ c₀) (deckPerm_comm (galOnDeck_fix hγ hc₀)) A,
        AddEquiv.apply_symm_apply])
    (fun f x => by
      rw [AddEquiv.symm_apply_eq]
      change _ = (radDataL φ hφ γ s hval hs hγ).Φ₀.pb f _
      rw [← PrimeDiv.transl_pb, AddEquiv.apply_symm_apply])
    (deckB φ hφ γ s hval hs hγ hc₀')
    (fun f x => deckB_pb φ hφ γ s hval hs hγ hc₀' f x)
    (fun A x => by
      rw [AddEquiv.eq_symm_apply, ← deckB_div φ hφ γ s hval hs hγ hc₀,
        deckB_inv φ hφ γ s hval hs hγ hc₀ hc₀'])
    (fun A x => AddEquiv.symm_apply_apply _ x)
    (fun A x => (GrpOn.pb_id' _ _ _).trans (deckB_inv' φ hφ γ s hval hs hγ hc₀ hc₀' x))
    (fun A x => AddEquiv.apply_symm_apply _ x)
    (fun A x => (GrpOn.pb_id' _ _ _).trans (deckB_inv φ hφ γ s hval hs hγ hc₀ hc₀' x))

/-- The base equivalence of `deckTransIso` is the identity. -/
lemma deckTransIso_D :
    (deckTransIso φ hφ γ s hval hs hγ hc₀ hc₀').D = CategoryTheory.Equivalence.refl := rfl

/-- The divisor-monoid isomorphism of `deckTransIso` is the translation `ρ_{c₀}`. -/
lemma deckTransIso_phi (A : OrbitObj G) (x : (radDataL φ hφ γ s hval hs hγ).Φ₀.obj A) :
    (deckTransIso φ hφ γ s hval hs hγ hc₀ hc₀').phi A x =
      PrimeDiv.transl (deckPerm γ c₀) (deckPerm_comm (galOnDeck_fix hγ hc₀)) A x := rfl

/-- **What a 2-isomorphism `deckTransIso ⟹ id` would give** (IUT I §0; `Hom2`): a natural
automorphism `β` of the identity functor of `B^temp(G)⁰` whose pull-backs are `ρ_{c₀}` on every
`Φ₀(A)`. -/
theorem exists_natAut_of_rel
    (h : FrobCat.Iso.Rel (deckTransIso φ hφ γ s hval hs hγ hc₀ hc₀') (FrobCat.Iso.refl _)) :
    ∃ β : 𝟭 (OrbitObj G) ≅ 𝟭 (OrbitObj G), ∀ (A : OrbitObj G)
      (x : (radDataL φ hφ γ s hval hs hγ).Φ₀.obj A),
      (radDataL φ hφ γ s hval hs hγ).Φ₀.pb (β.hom.app A) x =
        PrimeDiv.transl (deckPerm γ c₀) (deckPerm_comm (galOnDeck_fix hγ hc₀)) A x := by
  obtain ⟨m⟩ := h
  exact ⟨m.β, fun A x => m.phi_compat A x⟩

/-- **`AutRigid` fails for the model Frobenioid of `radDataL`** if natural automorphisms of the
identity of `B^temp(G)⁰` are trivial (`IdNatTrivial G`) and the translation by `c₀` moves some
`G`-orbit of `(G/H) × P` off itself: `deckTransIso` lies over the identity of the base but is not
2-isomorphic to the identity. -/
theorem not_autRigid_radDataL (hid : IdNatTrivial G) {A : OrbitObj G}
    (z : (G ⧸ A.H) × PrimeAct ((galDeckPerm t).comp γ))
    (hz : ((z.1, deckPerm γ c₀ z.2) : (G ⧸ A.H) × PrimeAct ((galDeckPerm t).comp γ)) ∉
      MulAction.orbit G z) :
    ¬ (radFrob φ hφ γ s hval hs hγ).AutRigid := by
  intro hR
  obtain ⟨β, hβ⟩ := exists_natAut_of_rel φ hφ γ s hval hs hγ hc₀ hc₀'
    (hR (deckTransIso φ hφ γ s hval hs hγ hc₀ hc₀') ⟨CategoryTheory.Iso.refl _⟩)
  refine PrimeDiv.transl_ind_ne (deckPerm γ c₀) (deckPerm_comm (galOnDeck_fix hγ hc₀)) z hz ?_
  rw [← hβ, hid β A]
  rfl

end PrimeStrip

end Multiradial

end Iut
