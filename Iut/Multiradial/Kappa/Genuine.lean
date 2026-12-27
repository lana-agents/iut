/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.InfKappa
import Iut.Cor312.ThetaData.Basic

/-!
# The κ-, ∞κ- and ∞κ×-coric pseudo-monoids of the genuine initial Θ-data (WP-KAPPA)

IUT I, Remark 3.1.7 (i), (ii) (`references/iut1.txt` l.3945–4031) for the genuine initial Θ-data
`D`: `L = F_mod = ℚ(j(E_F))` (`Iut.fieldOfModuli D.F D.E`) with `\bar{L} = F̄` (the algebraic
closure `D.Fbar` chosen in `D`), and `L = (F_mod)_v` for a finite place `v` of `F_mod`
(`Iut.localCompletion v`, the `v`-adic completion) with `\bar{L}` = Mathlib's
`AlgebraicClosure`.

## What is constructed, and from which inputs (honesty requirement (1))

* `Emod D = WeierstrassCurve.ofJ j` over `F_mod`, `j = j(E_F)` (Mathlib's `ofJ`, the same model as
  `Reconstruction/Cusp/HemiGenuineField.lean`'s `curveMod`). It depends on `D` only through
  `j(E_F) ∈ F_mod`. Paper: "`C_F` admits a unique [up to unique isomorphism] model `C_{F_mod}`
  over `F_mod`" (IUT I, Rem. 3.1.7 (i)). `C = (E ∖ O)/±1` does not depend on the quadratic twist.
  Since `j(E_F) ∉ {0, 1728}` (`E_F` has multiplicative reduction at `V^bad_mod ≠ ∅`, see
  `IsInitialThetaGlobalData.bad_nonempty`, so `j` is non-integral), every `E'/F_mod` with
  `j(E') = j` is a quadratic twist of `E_mod`, hence any such `E'` gives `C_{F_mod}`; `ofJ j` is
  one such model. Its
  `x`-coordinate identifies `|C_L|` with `𝔸¹_x`, and that identification is a **choice of
  coordinate** (any Weierstrass model changes `x` by `x ↦ u²x + r`). The κ-coric sets do not
  depend on this choice up to the induced change of coordinate: `Kappa/Coordinate.lean`,
  `mem_MKappa_iff_model` (every `W/F̄` with `j(W) = j(E_F)`), `mem_MKappa_iff_EF` (`W = E_F`).
* `gMod D`: the 2-torsion polynomial `4x³ + b₂x² + 2b₄x + b₆` of `Emod D` (Mathlib's
  `twoTorsionPolynomial`, whose roots are the `x`-coordinates of the non-zero 2-torsion points),
  mapped to `F̄`. Its roots are the strictly critical points. They are also the images of the
  non-zero 2-torsion points of `E_F`, up to the change of coordinate from `E_mod` to `E_F`
  (`mem_MKappa_iff_EF`, `Kappa/Coordinate.lean`).
* `MKappa D ⊆ F̄(x)`, `MInfKappa D`, `MInfKappaTimes D ⊆ \bar{L}_C := AlgebraicClosure (F̄(x))`,
  with `U_L = F_mod^×` (`ULmod D`). These are the paper's sets, by the generic definitions of
  `Kappa/Basic.lean`, `Kappa/InfKappa.lean` applied to `gMod D`. They depend on `D` only through
  `j(E_F)` and `F̄`.
* The local versions `MKappaV D v`, `MInfKappaV D v`, `MInfKappaTimesV D v` over
  `\bar{L} = AlgebraicClosure (F_mod)_v`, with `U_L` the units of the valuation ring of
  `(F_mod)_v` (`ULv D v`). They depend on `D` only through `j(E_F)` and `v`.

## Results (all **proved**, as instantiations of the generic proved lemmas; no named hypothesis)

* `exists_root_gMod`, `natDegree_gMod`: there are strictly critical points; `deg g = 3`.
* IUT I, Rem. 3.1.7 (i): `isOfFinOrder_of_mul` (`f`, `c · f` κ-coric ⇒ `c ∈ μ`), `not_inv`.
* IUT I, Rem. 3.1.7 (ii): `algebraMap_mem_MInfKappa_iff` (κ-coric ⇔ ∞κ-coric on `\bar{L} · L_C`),
  `mem_MInfKappa_iff_of_mem_MInfKappaTimes` (the root-of-unity criterion), and
  **`exists_fsol`** / **`exists_fsolV`**: a κ-coric `f_sol` of degree 4. It is defined over
  `F_mod` (`fsol_defined_over_Fmod`: it is the image of the same formula over `F_mod` under
  `F_mod(x) → F̄(x)`).
* `decoupling`: the radial/coric decoupling of IUT III, Rem. 2.3.2 (`M^{∞κ×} → U_L μ/μ`,
  kernel `M^{∞κ}`).
* Divisibility and the cyclotomic property hold by the generic lemmas
  (`IsInfKappaCoric.pow`, `isInfKappaCoric_of_pow`, `exists_pow_eq`,
  `isInfKappaCoric_of_isOfFinOrder`, `IsInfKappaCoric.mul_of_isOfFinOrder`); they are not
  restated here.

## Not done

* The group-theoretic reconstruction `M^⊛_κ(†D^⊚)`, `M^⊛_{∞κ}(†D^⊚)` from `π₁(†D^⊚)` via
  [AbsTopIII] Thm 1.9 (IUT I, Ex. 5.1 (v)). `Reconstruction/Thm19/KappaCoric.lean` has it for the
  Galois model of `C_v` only, and it is not connected to `D⊢`- or `D^⊚`-data.
* `π₁^{κ-sol}` (a quotient of `Gal(\bar{L}_C/L_C)`), `π₁^{rat/κ-sol}`, `L_C(κ-sol)` and the
  κ-sol-outer representation (IUT I, Rem. 3.1.7 (iii), (iv)):
  done on the field side in WP-KAPPA2 (`Kappa/KappaSol.lean`, `Kappa/KSolAut.lean`,
  `Kappa/KappaSolGenuine.lean`); center-freeness and linear disjointness not done.
* "every element of `L` appears as a value of some κ-coric rational function" (Rem. 3.1.7 (ii)):
  done for `L = F_mod`, `L = (F_mod)_v` and `L^□` in WP-KAPPA2 (`Kappa/Values.lean`,
  `Kappa/ValuesLocal.lean`, `Kappa/ValuesSol.lean`).
* The `F^⋇_l`-symmetry / labelled copies (IUT II Cor. 4.7, 4.8) and the localization
  poly-morphisms of IUT III Thm 3.11 (iii)(d) (WP-KAPPA2: field-side Kummer compatibility of the
  localization, `Kappa/KummerLoc*.lean`; `pairIso`; the labelled copies themselves not done).
-/

open Polynomial

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Kappa

/-! ### Generic helpers -/

section Generic

variable {k : Type*} [Field k] [CharZero k]

/-- A polynomial whose coefficients are algebraic over `ℚ` lifts to `algebraicClosure ℚ k`. -/
theorem lifts_of_coeff_isAlgebraic {p : k[X]} (h : ∀ n, IsAlgebraic ℚ (p.coeff n)) :
    p ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ k) k) :=
  (lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, mem_algebraicClosure_iff.2 (h n)⟩, rfl⟩

/-- **A non-zero polynomial of degree `≤ 3` does not vanish at one of `0, 1, 2, 3`.** -/
theorem exists_nat_not_root {p : k[X]} (hp : p ≠ 0) (h3 : p.natDegree ≤ 3) :
    ∃ n : ℕ, n ≤ 3 ∧ p.eval (n : k) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hsub : (Finset.range 4).image (fun n : ℕ => (n : k)) ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, mem_roots hp]
    exact hcon n (by simpa [Nat.lt_succ_iff] using hn)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at hcard
  have := (Multiset.toFinset_card_le p.roots).trans (card_roots' p)
  omega

/-- **IUT I, Rem. 3.1.7 (ii), `f_sol`, for `g` with algebraic coefficients**: for some `n ≤ 3`
(a non-critical `ℚ`-rational point) and `α ∈ {1, 2}`, `f_sol(n, α)` is κ-coric with its only pole
at `n`, of order `4`. -/
theorem exists_fsol_of_coeff_isAlgebraic [IsAlgClosed k] {g : k[X]} (hg3 : g.natDegree = 3)
    (halg : ∀ n, IsAlgebraic ℚ (g.coeff n)) :
    ∃ n : ℕ, n ≤ 3 ∧ ∃ α : k, (α = 1 ∨ α = 2) ∧ IsKappaCoric g (fsol g n α) ∧
      ordAt (n : k) (fsol g n α) = -4 ∧ ∀ b, b ≠ (n : k) → 0 ≤ ordAt b (fsol g n α) := by
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg3
  obtain ⟨n, hn, hgn⟩ := exists_nat_not_root hg0 hg3.le
  have hna : IsAlgebraic ℚ (n : k) := by
    simpa using isAlgebraic_algebraMap (R := ℚ) (A := k) (n : ℚ)
  exact ⟨n, hn, exists_fsol_isKappaCoric hg3 hgn hna (lifts_of_coeff_isAlgebraic halg)⟩

/-- `L[X] → k[X]` preserves non-zero-divisors (the hypothesis of `RatFunc.map`). -/
theorem le_comap_mapRingHom {L : Type*} [Field L] (ι : L →+* k) :
    nonZeroDivisors L[X] ≤ (nonZeroDivisors k[X]).comap (Polynomial.mapRingHom ι) := by
  intro p hp
  exact mem_nonZeroDivisors_of_ne_zero (Polynomial.map_ne_zero (nonZeroDivisors.ne_zero hp))

/-- **`f_sol` is defined over every subfield `L` containing `a`, `α` and the coefficients of `g`**:
it is the image under `L(x) → k(x)` of the same formula over `L`. Proved. -/
theorem map_fsol {L : Type*} [Field L] (ι : L →+* k) (gL : L[X]) (a α : L) :
    RatFunc.map (Polynomial.mapRingHom ι) (le_comap_mapRingHom ι) (fsol gL a α) =
      fsol (gL.map ι) (ι a) (ι α) := by
  unfold fsol fsolNum
  rw [RatFunc.map_apply_div]
  simp [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_mul]

end Generic

/-! ### The genuine data -/

namespace Genuine

variable (D : InitialThetaData.{0})

/-- `F̄` is algebraically closed. -/
instance isAlgClosed_Fbar : IsAlgClosed D.Fbar := IsAlgClosure.isAlgClosed D.F

instance charZero_Fbar : CharZero D.Fbar :=
  charZero_of_injective_algebraMap (algebraMap D.F D.Fbar).injective

/-- **`L = F_mod = ℚ(j(E_F))`** (derived from `D`). -/
abbrev Fmod : Type := ↥(fieldOfModuli D.F D.E)

/-- `j(E_F) ∈ F_mod`. -/
def jMod : Fmod D := ⟨D.E.j, IntermediateField.mem_adjoin_simple_self ℚ D.E.j⟩

open scoped Classical in
/-- **The model `E_mod = ofJ j` over `F_mod`** of `E_F` up to twist; `C_{F_mod} = (E_mod ∖ O)/±1`
(see the module docstring for the choice involved). -/
def Emod : WeierstrassCurve (Fmod D) := WeierstrassCurve.ofJ (jMod D)

/-- **The 2-torsion polynomial of `E_mod` over `F_mod`**; its roots are the `x`-coordinates of the
non-zero 2-torsion points. -/
def gL : (Fmod D)[X] := (Emod D).twoTorsionPolynomial.toPoly

/-- **The strictly critical points of `|C_{F_mod}|^cpt ⊗ F̄ = ℙ¹_{F̄}`**: the roots of `gMod D`. -/
def gMod : D.Fbar[X] := (gL D).map (algebraMap (Fmod D) D.Fbar)

theorem natDegree_gL : (gL D).natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero (by change (4 : Fmod D) ≠ 0; norm_num)

theorem natDegree_gMod : (gMod D).natDegree = 3 := by
  rw [gMod, natDegree_map_eq_of_injective (algebraMap (Fmod D) D.Fbar).injective, natDegree_gL]

/-- **There are strictly critical points.** -/
theorem exists_root_gMod : ∃ e, (gMod D).IsRoot e := by
  have h3 := natDegree_gMod D
  have h0 : gMod D ≠ 0 := by intro h; rw [h, natDegree_zero] at h3; omega
  exact IsAlgClosed.exists_root _ (by rw [degree_eq_natDegree h0, h3]; simp)

/-- **`M^κ`** over `F̄`: the κ-coric elements of `\bar{L} · L_C = F̄(x)` (IUT I, Rem. 3.1.7 (i)). -/
def MKappa : Set (RatFunc D.Fbar) := {f | IsKappaCoric (gMod D) f}

/-- `\bar{L}_C`: an algebraic closure of `F̄(x)` (hence of `L_C = F_mod(x)`). -/
abbrev LbarC : Type := AlgebraicClosure (RatFunc D.Fbar)

/-- **`U_L = F_mod^×`**, inside `F̄^×`. -/
def ULmod : Subgroup D.Fbarˣ :=
  (Units.map (algebraMap (Fmod D) D.Fbar).toMonoidHom).range

/-- **`M^{∞κ}`** (IUT I, Rem. 3.1.7 (ii)). -/
def MInfKappa : Set (LbarC D) := {f | IsInfKappaCoric (gMod D) f}

/-- **`M^{∞κ×}`** (IUT I, Rem. 3.1.7 (ii)), with `U_L = F_mod^×`. -/
def MInfKappaTimes : Set (LbarC D) := {f | IsInfKappaCoricTimes (gMod D) (ULmod D) f}

/-- **IUT I, Rem. 3.1.7 (i), at `D`**: if `f` and `c · f` are κ-coric (`c ∈ F̄`), `c` is a root of
unity. Proved (instantiation of `IsKappaCoric.isOfFinOrder_of_mul`). -/
theorem isOfFinOrder_of_mul {f : RatFunc D.Fbar} {c : D.Fbar} (hf : f ∈ MKappa D)
    (hcf : RatFunc.C c * f ∈ MKappa D) : IsOfFinOrder c := by
  obtain ⟨e, he⟩ := exists_root_gMod D
  exact IsKappaCoric.isOfFinOrder_of_mul hf hcf he

/-- **IUT I, Rem. 3.1.7 (i), at `D`**: for `f ∉ F̄`, `f` and `f⁻¹` are not both κ-coric. -/
theorem not_inv {f : RatFunc D.Fbar} (hf : f ∈ MKappa D) (hc : f ∉ Set.range RatFunc.C) :
    f⁻¹ ∉ MKappa D :=
  IsKappaCoric.not_inv hf hc

/-- **IUT I, Rem. 3.1.7 (ii), at `D`**: an element of `F̄(x)` is κ-coric iff it is ∞κ-coric. -/
theorem algebraMap_mem_MInfKappa_iff {h : RatFunc D.Fbar} :
    algebraMap (RatFunc D.Fbar) (LbarC D) h ∈ MInfKappa D ↔ h ∈ MKappa D :=
  isInfKappaCoric_algebraMap_iff

/-- **IUT I, Rem. 3.1.7 (ii), at `D`**: an ∞κ×-coric `f` is ∞κ-coric iff it restricts to a root
of unity at a (given) strictly critical point `e`. -/
theorem mem_MInfKappa_iff_of_mem_MInfKappaTimes {f : LbarC D} (hf : f ∈ MInfKappaTimes D)
    {e : D.Fbar} (he : (gMod D).IsRoot e) :
    f ∈ MInfKappa D ↔ ∃ n : ℕ, 0 < n ∧ ∃ h : RatFunc D.Fbar, h ≠ 0 ∧
      algebraMap (RatFunc D.Fbar) (LbarC D) h = f ^ n ∧ ordAt e h = 0 ∧
        IsOfFinOrder (value e h) :=
  IsInfKappaCoricTimes.isInfKappaCoric_iff hf he

/-- **The radial/coric decoupling at `D` (IUT III, Rem. 2.3.2)**: for `f ∈ M^{∞κ×}` there is
`c ∈ U_L = F_mod^×` with `c · f ∈ M^{∞κ}`; any two constants `c, c' ∈ F̄^×` with this property
differ by a root of unity; and `f ∈ M^{∞κ}` iff such a `c` is a root of unity. Proved (from the
generic `isOfFinOrder_div_of_mem_constSet`,
`isInfKappaCoric_iff_isOfFinOrder_of_mem_constSet`). -/
theorem decoupling {f : LbarC D} (hf : f ∈ MInfKappaTimes D) :
    (∃ c ∈ ULmod D, c ∈ constSet (gMod D) f) ∧
    (∀ c c', c ∈ constSet (gMod D) f → c' ∈ constSet (gMod D) f → IsOfFinOrder (c / c')) ∧
    (∀ c ∈ constSet (gMod D) f, f ∈ MInfKappa D ↔ IsOfFinOrder c) := by
  obtain ⟨e, he⟩ := exists_root_gMod D
  exact ⟨hf, fun c c' hc hc' => isOfFinOrder_div_of_mem_constSet hc hc' he,
    fun c hc => isInfKappaCoric_iff_isOfFinOrder_of_mem_constSet hc he⟩

instance isAlgebraic_Fbar : Algebra.IsAlgebraic ℚ D.Fbar := by
  haveI : Algebra.IsAlgebraic D.F D.Fbar := IsAlgClosure.isAlgebraic
  exact Algebra.IsAlgebraic.trans ℚ D.F D.Fbar

/-- **IUT I, Rem. 3.1.7 (ii), at `D`: "there exists a κ-coric `f_sol ∈ L_C` [...] of degree 4"**,
`f_sol = ((x - n)⁴ + α g(x))/(x - n)⁴` with `n ∈ {0, …, 3}`, `α ∈ {1, 2}`; its only pole is `n`,
of order `4`. Proved. That it lies in `L_C = F_mod(x)` is `fsol_defined_over_Fmod`. -/
theorem exists_fsol :
    ∃ n : ℕ, n ≤ 3 ∧ ∃ α : D.Fbar, (α = 1 ∨ α = 2) ∧ fsol (gMod D) n α ∈ MKappa D ∧
      ordAt (n : D.Fbar) (fsol (gMod D) n α) = -4 ∧
      ∀ b, b ≠ (n : D.Fbar) → 0 ≤ ordAt b (fsol (gMod D) n α) :=
  exists_fsol_of_coeff_isAlgebraic (natDegree_gMod D)
    fun _ => Algebra.IsAlgebraic.isAlgebraic _

/-- **`f_sol ∈ L_C = F_mod(x)`**: for `n : ℕ` and `α ∈ {1, 2}`, `f_sol(n, α)` over `F̄` is the
image of the same formula over `F_mod`. Proved (from `map_fsol`). -/
theorem fsol_defined_over_Fmod (n : ℕ) (m : ℕ) :
    RatFunc.map (Polynomial.mapRingHom (algebraMap (Fmod D) D.Fbar))
      (le_comap_mapRingHom _) (fsol (gL D) n m) =
      fsol (gMod D) n m := by
  rw [map_fsol]
  simp [gMod]

/-! ### The local versions at `(F_mod)_v` -/

variable (v : NumberField.FinitePlace (Fmod D))

/-- **`L = (F_mod)_v`**. -/
abbrev FmodV : Type := localCompletion v

/-- **`\bar{L}`** for `L = (F_mod)_v`. -/
abbrev FmodVbar : Type := AlgebraicClosure (FmodV D v)

instance charZero_FmodVbar : CharZero (FmodVbar D v) :=
  charZero_of_injective_algebraMap
    ((algebraMap (Fmod D) (FmodVbar D v))).injective

/-- `F_mod → \bar{(F_mod)_v}`. -/
abbrev ιV : Fmod D →+* FmodVbar D v :=
  (algebraMap (FmodV D v) (FmodVbar D v)).comp (algebraMap (Fmod D) (FmodV D v))

/-- **The strictly critical points of `|C_v|^cpt ⊗ \bar{L}`**: roots of the 2-torsion polynomial
of `E_mod ×_{F_mod} (F_mod)_v`. -/
def gModV : (FmodVbar D v)[X] := (gL D).map (ιV D v)

theorem natDegree_gModV : (gModV D v).natDegree = 3 := by
  rw [gModV, natDegree_map_eq_of_injective (ιV D v).injective, natDegree_gL]

theorem exists_root_gModV : ∃ e, (gModV D v).IsRoot e := by
  have h3 := natDegree_gModV D v
  have h0 : gModV D v ≠ 0 := by intro h; rw [h, natDegree_zero] at h3; omega
  exact IsAlgClosed.exists_root _ (by rw [degree_eq_natDegree h0, h3]; simp)

/-- **`U_L`** for `L = (F_mod)_v`: the units of the valuation ring of `(F_mod)_v`, inside
`\bar{L}^×`. -/
def ULv : Subgroup (FmodVbar D v)ˣ :=
  (Units.map ((algebraMap (FmodV D v) (FmodVbar D v)).toMonoidHom.comp
    (v.maximalIdeal.adicCompletionIntegers (Fmod D)).subtype.toMonoidHom)).range

/-- **`M^κ_v`** (IUT I, Rem. 3.1.7 (i), `L = (F_mod)_v`). -/
def MKappaV : Set (RatFunc (FmodVbar D v)) := {f | IsKappaCoric (gModV D v) f}

/-- **`M^{∞κ}_v`**. -/
def MInfKappaV : Set (AlgebraicClosure (RatFunc (FmodVbar D v))) :=
  {f | IsInfKappaCoric (gModV D v) f}

/-- **`M^{∞κ×}_v`**, with `U_L` the units of `(F_mod)_v`. -/
def MInfKappaTimesV : Set (AlgebraicClosure (RatFunc (FmodVbar D v))) :=
  {f | IsInfKappaCoricTimes (gModV D v) (ULv D v) f}

theorem isOfFinOrder_of_mulV {f : RatFunc (FmodVbar D v)} {c : FmodVbar D v}
    (hf : f ∈ MKappaV D v) (hcf : RatFunc.C c * f ∈ MKappaV D v) : IsOfFinOrder c := by
  obtain ⟨e, he⟩ := exists_root_gModV D v
  exact IsKappaCoric.isOfFinOrder_of_mul hf hcf he

theorem not_invV {f : RatFunc (FmodVbar D v)} (hf : f ∈ MKappaV D v)
    (hc : f ∉ Set.range RatFunc.C) : f⁻¹ ∉ MKappaV D v :=
  IsKappaCoric.not_inv hf hc

theorem algebraMap_mem_MInfKappaV_iff {h : RatFunc (FmodVbar D v)} :
    algebraMap _ (AlgebraicClosure (RatFunc (FmodVbar D v))) h ∈ MInfKappaV D v ↔
      h ∈ MKappaV D v :=
  isInfKappaCoric_algebraMap_iff

theorem mem_MInfKappaV_iff_of_mem_MInfKappaTimesV {f : AlgebraicClosure (RatFunc (FmodVbar D v))}
    (hf : f ∈ MInfKappaTimesV D v) {e : FmodVbar D v} (he : (gModV D v).IsRoot e) :
    f ∈ MInfKappaV D v ↔ ∃ n : ℕ, 0 < n ∧ ∃ h : RatFunc (FmodVbar D v), h ≠ 0 ∧
      algebraMap _ (AlgebraicClosure (RatFunc (FmodVbar D v))) h = f ^ n ∧ ordAt e h = 0 ∧
        IsOfFinOrder (value e h) :=
  IsInfKappaCoricTimes.isInfKappaCoric_iff hf he

/-- **IUT I, Rem. 3.1.7 (ii), at `(F_mod)_v`**: a κ-coric `f_sol` of degree 4, defined over
`F_mod` (the coefficients of `g` are images of `F_mod`, `n ∈ ℚ`, `α ∈ {1, 2}`). Proved. -/
theorem exists_fsolV :
    ∃ n : ℕ, n ≤ 3 ∧ ∃ α : FmodVbar D v, (α = 1 ∨ α = 2) ∧ fsol (gModV D v) n α ∈ MKappaV D v ∧
      ordAt (n : FmodVbar D v) (fsol (gModV D v) n α) = -4 ∧
      ∀ b, b ≠ (n : FmodVbar D v) → 0 ≤ ordAt b (fsol (gModV D v) n α) :=
  exists_fsol_of_coeff_isAlgebraic (natDegree_gModV D v) fun n => by
    rw [gModV, coeff_map]
    exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) ((gL D).coeff n)).algHom
      (ιV D v).toRatAlgHom

end Genuine

end Iut.Multiradial.Kappa
