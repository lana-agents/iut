/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.PivTateFrob
import Iut.Multiradial.PrimeStrip.PivTemp
import Iut.Multiradial.PrimeStrip.ModelAutRigid
import Iut.Multiradial.PrimeStrip.Transport
import Iut.HodgeTheater.TempSlotModel

/-!
# A deck translation of `tempFrobV` over the identity of `D_v` (PR #67)

IUT I, Corollary 5.3 (iv) (`references/iut1.txt`, l.8833–8837):

> "(iv) Let v ∈ V^bad. Recall the category F_v of Example 3.2, (i). Thus, F_v is equipped with a
> natural Frobenioid structure [cf. [FrdI], Corollary 4.11; [EtTh], Proposition 5.1], with base
> category D_v. Then the natural homomorphism Aut(F_v) → Aut(D_v) [cf. Example 3.2, (vi), (d)]
> is bijective."

The proof of injectivity (l.8872–8877) rests on Kummer theory: "the fact that α induces the
identity on the rational function monoid follows immediately from the naturality of the Kummer map
[...], which is injective by [EtTh], Proposition 3.2, (iii)". WP-H2a (`Multiradial/Theater/HT.lean`,
`cor53iv_tempSlotV`) reduced the named input (Corollary 5.3 (iv)) for the slot at `tempFrobV`
(then called `tempSlotV`, now `tempSlotDeck`) to `AutRigid` (injectivity) and `TempAutLift`
(surjectivity) of the model `tempFrobV` (`PrimeStrip/PivTateFrob.lean`).

This file shows that **`AutRigid` fails for the model `tempFrobV` as it is defined in this
repository**, under one hypothesis on `Π_v` (trivial centre, see below). So Corollary 5.3 (iv) for
the slot at `tempFrobV` cannot be proved as stated. This is a defect of the model, not a statement
about IUT I.

## Why

`tempFrobV = radDataL …` (`Frobenioid/Tempered/EllDescent.lean`) is built from the action
`γ = galDeckV : Π_v → GalDeck = Deck ⋊ IsoAut` on `Mero 𝕂_v` and on the elliptic prime set
`P = ℤ ⊕ Cusps` of `Ÿ_∞ = 𝔾_m^an`. Its rational functions `B₀(Π_v/H)` are the `γ(H)`-fixed
log-meromorphic functions **defined over `K_v`**, and its divisors `Φ₀(Π_v/H)` are the
`H`-invariant `ℚ`-valued functions on `(Π_v/H) × P`.

Let `c₀ ∈ Deck` lie in `K_v^×` (for example `c₀ = s_v`, `q_v = s_v²`). The Galois parts of `γ` fix
`K_v`, hence `c₀`, and `Deck` is abelian. So `x₀ = (c₀, 1)` commutes with the image of `γ` in
`Deck ⋊ IsoAut` (`deckElt_comm`). This is all the proof uses about `γ`. Acting by `x₀` on
functions and on `P` commutes with all pull-backs. This gives **`deckTransIso`**, an
automorphism of the model Frobenioid whose base equivalence is the identity of `B^temp(Π_v)⁰`. On
divisors it is the translation `ρ_{c₀}` (`(z, p) ↦ (z, x₀⁻¹ • p)`, `PrimeDiv.transl`).

A 2-isomorphism `deckTransIso ⟹ id` (`FrobCat.Iso.Rel`, IUT I §0) would contain a natural
automorphism `β` of the identity functor of `B^temp(Π_v)⁰` with `β^* = ρ_{c₀}` on every
`Φ₀(A)` (`exists_natAut_of_rel`). If `β` is the identity, then `ρ_{c₀} = id`. But `ρ_{c₀}` moves
the prime divisor of an orbit that `c₀` does not preserve. At `tempFrobV` with `c₀ = s_v`, take
`H = χ_v⁻¹(2ℤ)` and the component `0`: it goes to the component `-1`, which is not in its
`H`-orbit (`not_mem_orbit_tempFrobV`).

## The hypothesis

`IdNatTrivial G`: every natural automorphism of the identity functor of `B^temp(G)⁰` is the
identity. **`idNatTrivial_of_center`** (proved) derives it from `Subgroup.center G = ⊥` when `G` is
Hausdorff, has a basis of open normal subgroups and is complete for them. At `Π_v` these three
properties hold (`piv_temp`, proved), so `idNatTrivial_piv` needs only `Subgroup.center Π_v = ⊥`.
**This triviality of the centre is not proved here.** It is expected from the temp-slimness of
`π₁^temp(X̲_v)`: [SemiAnbd] (= [Mzk14], Semi-graphs of anabelioids, Publ. RIMS 42 (2006)),
Example 3.10 (`references/semianbd.txt`, l.2184–2185: "we thus conclude that both Δ and Π are
temp-slim", `Π` the tempered fundamental group of a hyperbolic curve over a `p`-adic field), the
source of the debt on the temp-slimness of `Π^tp_X`. Temp-slim implies trivial centre (take the
open subgroup `Π` itself). The repository has neither temp-slimness nor the trivial centre for
`Π_v`. The hypothesis appears only in the refutations below, not as an input of a positive result,
so it gets no `scripts/debts.txt` line.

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
* `idNatTrivial_of_center`, `idNatTrivial_piv`: see above.
* **`not_autRigid_tempFrobV`**, `not_autRigid_tempFrobV_of_center`:
  `¬ (tempFrob (tempDataV D) v hv).AutRigid`, given `IdNatTrivial (Piv D v)`, resp. a trivial
  centre of `Π_v` (`c₀ = s_v`, `H = χ_v⁻¹(2ℤ)`, `not_mem_orbit_tempFrobV`).
* `not_cor53iv_tempSlot_of_not_autRigid` (no inputs): `¬ AutRigid` of `tempFrob T v` at one
  `v ∈ V^bad` refutes Corollary 5.3 (iv) for `tempSlot T`. The classes of the bad automorphism
  and of the identity have the same hull class, since `tempHullClass` depends only on the base
  class (by definition).
* **`not_cor53iv_tempSlotDeck(_of_center)`** (in `Multiradial/Theater/HT.lean`):
  Corollary 5.3 (iv) for `tempSlotDeck D` (the slot at `tempFrobV`) is false, given
  `IdNatTrivial Π_v`, resp. a trivial centre of `Π_v`, at some `v ∈ V^bad`.

What this means: Corollary 5.3 (iv) for `tempSlotDeck` (and `AutRigid` of `tempFrobV`) is **false**,
given a trivial centre of `Π_v` at one `v ∈ V^bad`. The genuine `F_v` of IUT I, Example 3.2 has
the functions of all tempered coverings, over their fields of constants. The model has only the
`K_v`-rational functions on `𝔾_m^an`, and the element `x₀`, which commutes with the action of
`Π_v`, acts on them over the identity of `D_v`. A model for which Corollary 5.3 (iv) can hold needs
at least the radical layers and the extensions of the constants (`ROADMAP.md` §MR18, "Open: a
lift to radical layers"). **WP-H2d** builds such a model, `PrimeStrip.tempFrobVF`
(`FaithfulTempFrob.lean`: all finite étale coverings, `Π_v` acting faithfully given `TempToEtInjV`),
and the genuine slot `tempSlotV` of `Theater/HT.lean` now uses it.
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

lemma transl_symm_apply (τ : P ≃ P) (hτ : ∀ (g : G) (p : P), τ (g • p) = g • τ p)
    {A : OrbitObj G} (x : (divMonoid G P ℚ).obj A) (z : (G ⧸ A.H) × P) :
    ((transl τ hτ A).symm x).1 z = x.1 (z.1, τ.symm z.2) := rfl

lemma transl_symm_pos (τ : P ≃ P) (hτ : ∀ (g : G) (p : P), τ (g • p) = g • τ p) (A : OrbitObj G)
    (x : (divMonoid G P ℚ).obj A) :
    x ∈ (divMonoid G P ℚ).pos A ↔ (transl τ hτ A).symm x ∈ (divMonoid G P ℚ).pos A := by
  refine ⟨fun h z => h _, fun h z => ?_⟩
  have := h (z.1, τ z.2)
  rwa [transl_symm_apply, Equiv.symm_apply_apply] at this

lemma transl_symm_pb (τ : P ≃ P) (hτ : ∀ (g : G) (p : P), τ (g • p) = g • τ p)
    {A A' : OrbitObj G} (f : A ⟶ A') (x : (divMonoid G P ℚ).obj A') :
    (transl τ hτ A).symm ((divMonoid G P ℚ).pb f x) =
      (divMonoid G P ℚ).pb f ((transl τ hτ A').symm x) := rfl

lemma pb_id_transl_symm_transl (τ : P ≃ P) (hτ : ∀ (g : G) (p : P), τ (g • p) = g • τ p)
    (A : OrbitObj G) (x : (divMonoid G P ℚ).obj A) :
    (divMonoid G P ℚ).pb (𝟙 A) ((transl τ hτ A).symm (transl τ hτ A x)) = x :=
  (transl τ hτ A).symm_apply_apply x

lemma pb_id_transl_transl_symm (τ : P ≃ P) (hτ : ∀ (g : G) (p : P), τ (g • p) = g • τ p)
    (A : OrbitObj G) (x : (divMonoid G P ℚ).obj A) :
    (divMonoid G P ℚ).pb (𝟙 A) (transl τ hτ A ((transl τ hτ A).symm x)) = x :=
  (transl τ hτ A).apply_symm_apply x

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
  change (ind (Λ := ℚ) z).1 (z.1, τ z.2) = (ind (Λ := ℚ) z).1 z at e
  rw [ind_apply, ind_apply, if_neg hz, if_pos (MulAction.mem_orbit_self z)] at e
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
  · rw [SemidirectProduct.mul_left, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, MulAut.one_apply, hc₀, mul_comm]
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.right_inl,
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
  rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, deckElt_comm hc₀ g, mul_inv_cancel_right]

variable (γ) in
/-- **The permutation `p ↦ x₀⁻¹ • p` of the elliptic prime set** (`PrimeAct`, the `G`-set of
`radDataL`). -/
def deckPerm (c₀ : Deck t) :
    PrimeAct ((galDeckPerm t).comp γ) ≃ PrimeAct ((galDeckPerm t).comp γ) :=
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

/-- `γ(g)` and `x₀` commute on `GalDeckMero γ`. -/
lemma smul_deckAut {c₀ : Deck t} (hc₀ : ∀ g : G, galOnDeck t (γ g).right c₀ = c₀) (g : G)
    (y : GalDeckMero γ) : g • deckAut γ c₀ y = deckAut γ c₀ (g • y) :=
  galDeckHom_comm hc₀ g y

lemma deckAut_deckAut_inv (c₀ : Deck t) (y : GalDeckMero γ) :
    deckAut γ c₀ (deckAut γ c₀⁻¹ y) = y := by
  change (galDeckHom t (deckElt c₀) * galDeckHom t (deckElt c₀⁻¹)) y = y
  rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  rfl

lemma deckAut_inv_deckAut (c₀ : Deck t) (y : GalDeckMero γ) :
    deckAut γ c₀⁻¹ (deckAut γ c₀ y) = y := by
  change (galDeckHom t (deckElt c₀⁻¹) * galDeckHom t (deckElt c₀)) y = y
  rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]
  rfl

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
  rw [galDeckHom_apply, SemidirectProduct.right_inl, SemidirectProduct.left_inl,
    Mero.gal_map_of_fix φ hφ _ (one_mem _), Mero.map_scale, map_inv, hc, Subgroup.coe_inv]

end BAn

/-! #### `x₀` on the rational functions `B_L` -/

namespace BAn

open CategoryTheory TateCurvesTheta

variable {L : Type} [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
  {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {t : TateParameter K} (φ : L →+* K) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (γ : G →* GalDeck t)
  (s : Kˣ) (hval : ValueGroupRat t) (hs : (s : K) ^ 2 = t.q) (hγ : IsLRat φ γ)

include hval hs hγ in
/-- The element `x₀ • y` of `radSub` for `y ∈ radSub`. -/
lemma deckAut_mem_radSub {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    {H : Subgroup G} (u : radSub t (R := GalDeckMero γ) H) :
    Units.map (deckAut γ c₀ : GalDeckMero γ →* GalDeckMero γ) (u : (GalDeckMero γ)ˣ) ∈
      radSub t (R := GalDeckMero γ) H := by
  obtain ⟨h1, h2, -⟩ := deckAut_actCompat (hval := hval) (hs := hs) c₀
    (u : (GalDeckMero γ)ˣ).ne_zero u.2.1 u.2.2.1
  refine ⟨h1, h2, fun g hg => ?_⟩
  change g • deckAut γ c₀ ((u : (GalDeckMero γ)ˣ) : GalDeckMero γ) =
    deckAut γ c₀ ((u : (GalDeckMero γ)ˣ) : GalDeckMero γ)
  rw [smul_deckAut (galOnDeck_fix hγ hc₀) g, u.2.2.2 g hg]

/-- **`x₀` on `B_L(A)`**: `y ↦ x₀ • y`, for `c₀ ∈ φ(L)^×`. -/
def deckB {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ)) (A : OrbitObj G) :
    (radBL φ hφ γ s hval hs hγ).obj A →+ (radBL φ hφ γ s hval hs hγ).obj A where
  toFun x := ⟨Additive.ofMul ⟨_, deckAut_mem_radSub φ γ s hval hs hγ hc₀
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

/-- `deckB` commutes with the pull-backs of `B_L`. -/
lemma deckB_pb {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    {A A' : OrbitObj G} (f : A ⟶ A') (x : (radBL φ hφ γ s hval hs hγ).obj A') :
    deckB φ hφ γ s hval hs hγ hc₀ A ((radBL φ hφ γ s hval hs hγ).pb f x) =
      (radBL φ hφ γ s hval hs hγ).pb f (deckB φ hφ γ s hval hs hγ hc₀ A' x) :=
  Subtype.ext (rv_injective (smul_deckAut (galOnDeck_fix hγ hc₀) (rep f) (rv x.1)).symm)

/-- `deckB` for `c₀⁻¹` inverts `deckB` for `c₀`. -/
lemma deckB_inv {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    (hc₀' : ∃ c : Lˣ, Units.map φ.toMonoidHom c = ((c₀⁻¹ : Deck t) : Kˣ))
    {A : OrbitObj G} (x : (radBL φ hφ γ s hval hs hγ).obj A) :
    deckB φ hφ γ s hval hs hγ hc₀ A (deckB φ hφ γ s hval hs hγ hc₀' A x) = x := by
  refine Subtype.ext (rv_injective ?_)
  exact deckAut_deckAut_inv c₀ (rv x.1)

lemma deckB_inv' {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    (hc₀' : ∃ c : Lˣ, Units.map φ.toMonoidHom c = ((c₀⁻¹ : Deck t) : Kˣ))
    {A : OrbitObj G} (x : (radBL φ hφ γ s hval hs hγ).obj A) :
    deckB φ hφ γ s hval hs hγ hc₀' A (deckB φ hφ γ s hval hs hγ hc₀ A x) = x := by
  refine Subtype.ext (rv_injective ?_)
  exact deckAut_inv_deckAut c₀ (rv x.1)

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

/-- `div(x₀⁻¹ • y) = ρ_{c₀}⁻¹(div y)`. -/
lemma deckB_div_inv {c₀ : Deck t} (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    (hc₀' : ∃ c : Lˣ, Units.map φ.toMonoidHom c = ((c₀⁻¹ : Deck t) : Kˣ))
    {A : OrbitObj G} (x : (radBL φ hφ γ s hval hs hγ).obj A) :
    (radDataL φ hφ γ s hval hs hγ).div₀.app A (deckB φ hφ γ s hval hs hγ hc₀' A x) =
      (PrimeDiv.transl (deckPerm γ c₀) (deckPerm_comm (galOnDeck_fix hγ hc₀)) A).symm
        ((radDataL φ hφ γ s hval hs hγ).div₀.app A x) := by
  refine (deckB_div φ hφ γ s hval hs hγ hc₀' x).trans (Subtype.ext (funext fun z => ?_))
  change ((radDataL φ hφ γ s hval hs hγ).div₀.app A x).1
      (z.1, ((deckElt c₀⁻¹)⁻¹ • (show EllPrime t from z.2) : EllPrime t)) =
    ((radDataL φ hφ γ s hval hs hγ).div₀.app A x).1
      (z.1, ((deckElt c₀)⁻¹)⁻¹ • (show EllPrime t from z.2))
  rw [deckElt, deckElt, map_inv]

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
  (s : Kˣ) (hval : ValueGroupRat t) (hs : (s : K) ^ 2 = t.q) (hγ : IsLRat φ γ) {c₀ : Deck t}

/-- The model Frobenioid of `radDataL`. -/
abbrev radFrob : FrobCat :=
  modelFrob (radDataL φ hφ γ s hval hs hγ).Φ₀ (radDataL φ hφ γ s hval hs hγ).B₀
    (radDataL φ hφ γ s hval hs hγ).div₀

/-- **The deck translation by `c₀ ∈ Deck ∩ φ(L)^×` as an automorphism of the model Frobenioid of
`radDataL`** (a construction, `FrobCat.Iso.ofTransport`): base equivalence the identity of
`B^temp(G)⁰`, `ρ_{c₀} = PrimeDiv.transl (deckPerm γ c₀)` on `Φ₀`, `y ↦ x₀ • y` on `B₀`. -/
def deckTransIso (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    (hc₀' : ∃ c : Lˣ, Units.map φ.toMonoidHom c = ((c₀⁻¹ : Deck t) : Kˣ)) :
    (radFrob φ hφ γ s hval hs hγ).Iso (radFrob φ hφ γ s hval hs hγ) :=
  FrobCat.Iso.ofTransport CategoryTheory.Equivalence.refl
    (PrimeDiv.transl (deckPerm γ c₀) (deckPerm_comm (galOnDeck_fix hγ hc₀)))
    (PrimeDiv.transl_pos _ _) (fun f x => PrimeDiv.transl_pb _ _ f x)
    (deckB φ hφ γ s hval hs hγ hc₀) (fun f x => deckB_pb φ hφ γ s hval hs hγ hc₀ f x)
    (fun _ x => deckB_div φ hφ γ s hval hs hγ hc₀ x)
    (fun A => (PrimeDiv.transl (deckPerm γ c₀) (deckPerm_comm (galOnDeck_fix hγ hc₀)) A).symm)
    (fun A x => PrimeDiv.transl_symm_pos _ _ A x)
    (fun f x => PrimeDiv.transl_symm_pb _ _ f x)
    (deckB φ hφ γ s hval hs hγ hc₀')
    (fun f x => deckB_pb φ hφ γ s hval hs hγ hc₀' f x)
    (fun _ x => deckB_div_inv φ hφ γ s hval hs hγ hc₀ hc₀' x)
    (fun A x => PrimeDiv.pb_id_transl_symm_transl _ _ A x)
    (fun _ x => (GrpOn.pb_id' _ _ _).trans (deckB_inv' φ hφ γ s hval hs hγ hc₀ hc₀' x))
    (fun A x => PrimeDiv.pb_id_transl_transl_symm _ _ A x)
    (fun _ x => (GrpOn.pb_id' _ _ _).trans (deckB_inv φ hφ γ s hval hs hγ hc₀ hc₀' x))

/-- The base equivalence of `deckTransIso` is the identity. -/
lemma deckTransIso_D (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    (hc₀' : ∃ c : Lˣ, Units.map φ.toMonoidHom c = ((c₀⁻¹ : Deck t) : Kˣ)) :
    (deckTransIso φ hφ γ s hval hs hγ hc₀ hc₀').D = CategoryTheory.Equivalence.refl := rfl

/-- The divisor-monoid isomorphism of `deckTransIso` is the translation `ρ_{c₀}`. -/
lemma deckTransIso_phi (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    (hc₀' : ∃ c : Lˣ, Units.map φ.toMonoidHom c = ((c₀⁻¹ : Deck t) : Kˣ)) (A : OrbitObj G)
    (x : (radDataL φ hφ γ s hval hs hγ).Φ₀.obj A) :
    (deckTransIso φ hφ γ s hval hs hγ hc₀ hc₀').phi A x =
      PrimeDiv.transl (deckPerm γ c₀) (deckPerm_comm (galOnDeck_fix hγ hc₀)) A x := rfl

/-- **What a 2-isomorphism `deckTransIso ⟹ id` would give** (IUT I §0; `Hom2`): a natural
automorphism `β` of the identity functor of `B^temp(G)⁰` whose pull-backs are `ρ_{c₀}` on every
`Φ₀(A)`. -/
theorem exists_natAut_of_rel (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    (hc₀' : ∃ c : Lˣ, Units.map φ.toMonoidHom c = ((c₀⁻¹ : Deck t) : Kˣ))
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
theorem not_autRigid_radDataL (hc₀ : ∃ c : Lˣ, Units.map φ.toMonoidHom c = (c₀ : Kˣ))
    (hc₀' : ∃ c : Lˣ, Units.map φ.toMonoidHom c = ((c₀⁻¹ : Deck t) : Kˣ)) (hid : IdNatTrivial G)
    {A : OrbitObj G}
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

/-! ### `IdNatTrivial` from the triviality of the centre -/

section IdNat

open Iut.Frobenioid.OrbitObj
open scoped Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The component `A ⟶ A` of an automorphism of the identity of `B^temp(G)⁰`. -/
def natAutAt (β : 𝟭 (OrbitObj G) ≅ 𝟭 (OrbitObj G)) (A : OrbitObj G) : A ⟶ A := β.hom.app A

/-- Naturality of an automorphism of the identity of `B^temp(G)⁰`, on points. -/
lemma natAut_apply (β : 𝟭 (OrbitObj G) ≅ 𝟭 (OrbitObj G)) {A B : OrbitObj G} (f : A ⟶ B)
    (x : G ⧸ A.H) :
    (natAutAt β B).toFun (f.toFun x) = f.toFun ((natAutAt β A).toFun x) :=
  congrArg (fun k : A ⟶ B => k.toFun x) (β.hom.naturality f)

/-- **Natural automorphisms of the identity of `B^temp(G)⁰` are trivial if the centre of `G` is**,
for `G` Hausdorff with a basis of open normal subgroups and complete for them (`IsONSComplete`).
Proof: `β` is given at `G/N` (`N` open normal) by right multiplication by some `n_N`, central
modulo `N` (naturality for `G/N → G/N`, `aN ↦ agN`) and compatible in `N` (naturality for the
projections); by completeness the cosets `n_N N` have a common point `z`, which is central, hence
`1`, so `n_N ∈ N` and `β = id`. -/
theorem idNatTrivial_of_center [T2Space G] (hb : HasONSBasis G) (hc : IsONSComplete G)
    (hz : Subgroup.center G = ⊥) : IdNatTrivial G := by
  intro β A
  obtain ⟨N₀, -⟩ := hb isOpen_univ (Set.mem_univ (1 : G))
  choose n hn using fun N : OpenNormalSubgroup G =>
    (QuotientGroup.mk_surjective ((natAutAt β (ofONS N)).toFun (QuotientGroup.mk 1))).imp
      fun _ h => h.symm
  -- compatibility in `N`
  have hcomp : ∀ {N M : OpenNormalSubgroup G} (h : N ≤ M), (n M)⁻¹ * n N ∈ M := by
    intro N M h
    have e := natAut_apply β (proj (ofONS M) (fun _ hx => h hx)) (QuotientGroup.mk 1)
    rw [proj_mk, hn, hn, proj_mk] at e
    exact QuotientGroup.eq.1 e
  -- `n_N` is central modulo `N`
  have hcen : ∀ (N : OpenNormalSubgroup G) (g : G), (g * n N)⁻¹ * (n N * g) ∈ N := by
    intro N g
    have e := natAut_apply β (rmul N g) (QuotientGroup.mk 1)
    rw [rmul_mk, one_mul, hn, rmul_mk, OrbitHom.apply_mk, hn, MulAction.Quotient.smul_mk,
      smul_eq_mul] at e
    exact QuotientGroup.eq.1 e
  -- a common point of the cosets `n_N N`
  obtain ⟨z, hzS⟩ := hc (Set.range fun N : OpenNormalSubgroup G => n N • (N : Set G))
    ⟨_, ⟨N₀, rfl⟩⟩
    (by
      rintro _ ⟨N, rfl⟩ _ ⟨M, rfl⟩
      refine ⟨_, ⟨N ⊓ M, rfl⟩, ?_, ?_⟩ <;>
      · rintro _ ⟨k, hk, rfl⟩
        first
          | refine ⟨(n N)⁻¹ * n (N ⊓ M) * k, ?_, by simp [mul_assoc]⟩
            exact (N : Subgroup G).mul_mem (hcomp inf_le_left) (inf_le_left (a := N) (b := M) hk)
          | refine ⟨(n M)⁻¹ * n (N ⊓ M) * k, ?_, by simp [mul_assoc]⟩
            exact (M : Subgroup G).mul_mem (hcomp inf_le_right) (inf_le_right (a := N) (b := M) hk))
    (by
      rintro _ ⟨N, rfl⟩
      exact ⟨⟨n N, 1, (N : Subgroup G).one_mem, mul_one _⟩,
        (OpenSubgroup.isClosed N.toOpenSubgroup).smul (n N)⟩)
    (fun N => ⟨_, ⟨N, rfl⟩, by
      rintro _ ⟨k, hk, rfl⟩ _ ⟨k', hk', rfl⟩
      change (n N * k)⁻¹ * (n N * k') ∈ (N : Subgroup G)
      rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
      exact (N : Subgroup G).mul_mem ((N : Subgroup G).inv_mem hk) hk'⟩)
  have hzN : ∀ N : OpenNormalSubgroup G, (n N)⁻¹ * z ∈ N := by
    intro N
    obtain ⟨k, hk, hkz⟩ := Set.mem_sInter.1 hzS _ ⟨N, rfl⟩
    rw [← hkz]
    change (n N)⁻¹ * (n N * k) ∈ (N : Subgroup G)
    rw [inv_mul_cancel_left]
    exact hk
  -- `z` is central, hence `1`
  have hz1 : z = 1 := by
    have hzc : z ∈ Subgroup.center G := Subgroup.mem_center_iff.2 fun g => by
      have h1 : (g * z)⁻¹ * (z * g) = 1 := eq_one_of_forall_mem_ons hb fun N => by
        have hq : (QuotientGroup.mk (g * z) : G ⧸ (N : Subgroup G)) = QuotientGroup.mk (z * g) := by
          have e1 : (QuotientGroup.mk z : G ⧸ (N : Subgroup G)) = QuotientGroup.mk (n N) :=
            (QuotientGroup.eq.2 (hzN N)).symm
          have e2 : (QuotientGroup.mk (g * n N) : G ⧸ (N : Subgroup G)) =
              QuotientGroup.mk (n N * g) := QuotientGroup.eq.2 (hcen N g)
          rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, e1, ← QuotientGroup.mk_mul,
            ← QuotientGroup.mk_mul, e2]
        exact QuotientGroup.eq.1 hq
      rw [inv_mul_eq_one] at h1
      exact h1
    rw [hz] at hzc
    exact hzc
  -- `β` is the identity at `A`
  obtain ⟨N, hN⟩ := hb A.isOpen A.H.one_mem
  have hNA : (N : Subgroup G) ≤ A.H := fun _ hx => hN hx
  change natAutAt β A = 𝟙 A
  refine OrbitHom.ext_of_mk_one ?_
  have e := natAut_apply β (proj A hNA) (QuotientGroup.mk 1)
  rw [proj_mk, hn, proj_mk] at e
  rw [e]
  refine QuotientGroup.eq.2 ?_
  have h := hzN N
  rw [hz1, mul_one] at h
  simpa using hNA h

end IdNat

/-! ### Actions `galDeckOfChar` with a character `χ` that is even on an open subgroup -/

section GalDeckOfChar

variable {L : Type} [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L]
  {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {t : TateParameter K} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {s : Kˣ} (hs : (s : K) ^ 2 = t.q) (ψ : G →* Multiplicative ℤ × Multiplicative (ZMod 2))
  (σ : G →* IsoAut t) (hσ : ∀ g, ((σ g : IsoAut t) : RingAut K) s = s)

/-- **The translation by `s` moves the component `0` off its `H`-orbit** if `χ` is even on `H`:
`g ∈ G` moves the components by `-χ(g)` (`idx_tateDeckOfChar`), `s` by `1`. -/
theorem not_mem_orbit_galDeckOfChar (H : Subgroup G)
    (hH : ∀ g ∈ H, Even (Multiplicative.toAdd (ψ g).1)) :
    (((QuotientGroup.mk 1 : G ⧸ H),
      deckPerm (galDeckOfChar hs ψ σ hσ) (Deck.gen t hs) (Sum.inl 0 : EllPrime t)) :
      (G ⧸ H) × PrimeAct ((galDeckPerm t).comp (galDeckOfChar hs ψ σ hσ))) ∉
      MulAction.orbit G (((QuotientGroup.mk 1 : G ⧸ H), (Sum.inl 0 : EllPrime t)) :
        (G ⧸ H) × PrimeAct ((galDeckPerm t).comp (galDeckOfChar hs ψ σ hσ))) := by
  rintro ⟨g, hg⟩
  have h1 : (QuotientGroup.mk (g * 1) : G ⧸ H) = QuotientGroup.mk 1 := congrArg Prod.fst hg
  have h2 := congrArg Prod.snd hg
  have hgH : g ∈ H := by
    have := QuotientGroup.eq.1 h1
    rw [mul_one, mul_one] at this
    simpa using H.inv_mem this
  change (Sum.inl (0 + Deck.idx (galDeckOfChar hs ψ σ hσ g).left) : EllPrime t) =
    Sum.inl (0 + Deck.idx ((deckElt (Deck.gen t hs))⁻¹).left) at h2
  have e2 : ((deckElt (Deck.gen t hs))⁻¹).left = (Deck.gen t hs)⁻¹ := by
    rw [deckElt, ← map_inv, SemidirectProduct.left_inl]
  rw [galDeckOfChar_left, e2, idx_tateDeckOfChar, Deck.idx_inv, Deck.idx_gen] at h2
  have h3 : Multiplicative.toAdd (ψ g).1 = 1 := by
    have := Sum.inl.inj h2
    omega
  have h4 := hH g hgH
  rw [h3] at h4
  exact Int.not_even_one h4

variable (φ : L →+* K) (hφ : ∀ x, ‖φ x‖ = ‖x‖) (hval : ValueGroupRat t)
  (hγ : IsLRat φ (galDeckOfChar hs ψ σ hσ))

/-- **`AutRigid` fails for `radDataL` of an action `galDeckOfChar`** if `IdNatTrivial G` holds,
`s ∈ φ(L)^×` and `χ` is even on some open subgroup `H` (`c₀ = s`). -/
theorem not_autRigid_galDeckOfChar (hid : IdNatTrivial G) (s₀ : Lˣ)
    (hs₀ : Units.map φ.toMonoidHom s₀ = s) (H : Subgroup G) (hHo : IsOpen (H : Set G))
    (hH : ∀ g ∈ H, Even (Multiplicative.toAdd (ψ g).1)) :
    ¬ (radFrob φ hφ (galDeckOfChar hs ψ σ hσ) s hval hs hγ).AutRigid :=
  not_autRigid_radDataL (A := ⟨H, hHo⟩) φ hφ _ s hval hs hγ (c₀ := Deck.gen t hs) ⟨s₀, hs₀⟩
    ⟨s₀⁻¹, by rw [map_inv, hs₀]; rfl⟩ hid _ (not_mem_orbit_galDeckOfChar hs ψ σ hσ H hH)

end GalDeckOfChar

/-! ### At the genuine `tempFrobV` -/

section TempFrobV

open NumberField Iut.HodgeTheater TemperedFundamentalGroups Pi1.Orbifold Iut.Anabelian
  KummerTheory.Curve
open scoped Valued

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-- **`H_v = χ_v⁻¹(2ℤ)`**: the elements of `Π_v` whose graph character `χ_v` is even. -/
def evenChiSub : Subgroup (Piv D v).carrier where
  carrier := {g | Even (Multiplicative.toAdd (psiV hv g).1)}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change Even (Multiplicative.toAdd (psiV hv (a * b)).1)
    rw [map_mul, Prod.fst_mul, toAdd_mul]
    exact Even.add ha hb
  inv_mem' {a} ha := by
    change Even (Multiplicative.toAdd (psiV hv a⁻¹).1)
    rw [map_inv, Prod.fst_inv, toAdd_inv]
    exact Even.neg ha

lemma isOpen_evenChiSub : IsOpen (evenChiSub hv : Set (Piv D v).carrier) :=
  Subgroup.isOpen_mono (fun g hg => by
    change Even (Multiplicative.toAdd (psiV hv g).1)
    rw [MonoidHom.mem_ker.1 hg]
    exact ⟨0, rfl⟩) (isOpen_ker_psiV hv)

/-- **`AutRigid` fails for the genuine model `tempFrobV`** (`v ∈ V^bad`), given `IdNatTrivial Π_v`:
the deck translation by `s_v` (`deckTransIso`, `c₀ = s_v ∈ K_v^×`) lies over the identity of
`B^temp(Π_v)⁰` and is not 2-isomorphic to the identity (`not_autRigid_galDeckOfChar` with
`H = χ_v⁻¹(2ℤ)`). -/
theorem not_autRigid_tempFrobV (hid : IdNatTrivial (Piv D v).carrier) :
    ¬ (tempFrob (fun _ hv' => tempFrobV hv') v hv).AutRigid :=
  not_autRigid_galDeckOfChar (svK_sq hv (CKv D v)) (psiV hv)
    (sigmaV hv (denseRange_kbarToCompl (Kv D v) (Genuine.Ω (Xv D v).E)))
    (sigmaV_s hv _) (algebraMap (Kv D v) (CKv D v)) norm_algebraMap_k (valueGroupRat_CKv hv)
    (isLRat_galDeckV hv _) hid (sv hv) rfl (evenChiSub hv) (isOpen_evenChiSub hv)
    (fun _ hg => hg)

include hv in
/-- **`IdNatTrivial Π_v` from the triviality of the centre of `Π_v`** (`v ∈ V^bad`): `Π_v` is
Hausdorff, has a basis of open normal subgroups and is complete for them (`piv_temp`, proved), so
`idNatTrivial_of_center` applies. The triviality of the centre is the hypothesis `hz` (not
proved here; expected from the temp-slimness of `π₁^temp(X̲_v)`, [SemiAnbd] Example 3.10). -/
theorem idNatTrivial_piv (hz : Subgroup.center (Piv D v).carrier = ⊥) :
    IdNatTrivial (Piv D v).carrier := by
  obtain ⟨h1, h2, h3, -⟩ := piv_temp D v hv
  haveI := h1
  exact idNatTrivial_of_center h2 h3 hz

/-- **`AutRigid` fails for `tempFrobV` if the centre of `Π_v` is trivial** (`v ∈ V^bad`). -/
theorem not_autRigid_tempFrobV_of_center (hz : Subgroup.center (Piv D v).carrier = ⊥) :
    ¬ (tempFrob (fun _ hv' => tempFrobV hv') v hv).AutRigid :=
  not_autRigid_tempFrobV hv (idNatTrivial_piv hv hz)

end TempFrobV

/-! ### Consequence for Corollary 5.3 (iv) of the tempered slot -/

section Slot

open Iut.HodgeTheater

variable {D : InitialThetaData.{0}}
  {T : ∀ v : Vnon D, v ∈ D.VBad → TemperedFrobenioidData (Piv D v).carrier}

/-- The hull class only depends on the induced class of base equivalences (by definition of
`tempHullClass`). -/
lemma tempHullClass_congr {v : Vnon D} {hv : v ∈ D.VBad} {X Y : TempComp T v hv}
    {a b : FrobCat.IsoClass X.1 Y.1} (h : a.toD = b.toD) : tempHullClass a = tempHullClass b := by
  unfold tempHullClass tempBaseConj
  rw [h]

/-- **`¬ AutRigid` at one `v ∈ V^bad` refutes Corollary 5.3 (iv) for `tempSlot T`**: an
automorphism `h` of
`tempFrob T v` over a functor isomorphic to the identity, not 2-isomorphic to the identity, gives
two distinct classes in `IsoClass X X` (`X` the constituent `tempFrob T v` itself) with the same
hull class. No inputs. -/
theorem not_cor53iv_tempSlot_of_not_autRigid {v : Vnon D} (hv : v ∈ D.VBad)
    (h : ¬ (tempFrob T v hv).AutRigid) : ¬ (tempSlot T).Cor53iv := by
  intro hC
  simp only [FrobCat.AutRigid, not_forall] at h
  obtain ⟨h₀, hD, hn⟩ := h
  let X : (tempSlot T).Comp v := fun hv' => ⟨tempFrob T v hv', ⟨FrobCat.Iso.refl _⟩⟩
  let a₁ : (tempSlot T).IsoClass X X := fun _ => FrobCat.IsoClass.mk h₀
  let a₂ : (tempSlot T).IsoClass X X := fun _ => FrobCat.IsoClass.refl _
  have he : a₁ = a₂ := (hC v hv X X).1 (by
    change ((tempSlot T).hullClass a₁).toD = ((tempSlot T).hullClass a₂).toD
    rw [tempSlot_hullClass hv, tempSlot_hullClass hv,
      tempHullClass_congr (X := X hv) (Y := X hv) (a := a₁ hv) (b := a₂ hv)
        (CatIsom.mk_eq_mk.2 hD)])
  exact hn (FrobCat.IsoClass.mk_eq_mk.1 (congrFun he hv))

end Slot

end PrimeStrip

end Multiradial

end Iut
