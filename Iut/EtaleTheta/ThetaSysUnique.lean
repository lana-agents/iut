/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.ThetaClassPull
import Iut.Util.SkipPremiseIndex

/-!
# The chosen theta system is the only one satisfying its specification (MR30 WP-RIG)

`thetaSysL`, `thetaSysEta` (`ThetaClassPull.lean`) are chosen (`Classical.choose`) from
`exists_thetaSys`. Up to WP-F2 the specification of that existential (levels, C1, transitions,
compatibility, [EtTh] Prop. 1.3 on `Π^tp_Ÿ ∩ Kθ`, `L 0 ≤ K(E_q[2])`, [EtTh] Prop. 1.4 (iii) at
Tate points, [EtTh] Prop. 1.4 (i) at the cusps) was not known to determine the class mod `N`:
whether two systems satisfying it have the same class was open. WP-RIG does **not** decide that
question for the old specification. Instead it adds the clause that was missing,
`ThetaSysExplicit` (a conjunct of MR14's `exists_etaleThetaSystem` and of `exists_thetaSys`,
proved by the same construction): the levels and units are given by explicit elements of `K(E_q)`
with prescribed values at Tate points. With it:

* **`thetaSysExplicit_unique`** (proved): two systems `(L, η)`, `(L', η')` satisfying
  `ThetaSysExplicit` have `L = L'` and `η_j = η'_j` in `Ω` for every `j`. Proof: an element of
  `K(E_q)` is determined by its values at the Tate points off the zeros of `ψ_m`
  (`eq_of_hasTateValue`), so the elements `g_X, g_Y, F` of the two systems coincide. Uses only
  `ThetaSysExplicit` (no other clause of the specification) and `‖2‖ = 1` (through
  `hasTateValue_mulByNHom`: `ψ_m(u) ≠ 0 ⇒ u^m ∉ q^ℤ`).
* **`thetaSysExplicit_heq`**: the same as `L = L' ∧ HEq η η'` (the units live in types depending
  on `L`).
* **`eq_thetaSys_of_explicit`**: every system satisfying `ThetaSysExplicit` **is** the chosen one
  (`L = thetaSysL`, `η ≍ thetaSysEta`); in particular this holds for every system satisfying the
  specification of `exists_thetaSys`.
* **`thetaClassTemp_heq_of_explicit`**, **`classOfIotaP_eq_thetaClassPull`**: consequently MR14's
  theta class mod `n` on `Π^tp_Ÿ` and its pull-back to `P ⊆ Π^tp_X̲` computed from any such system
  are those of the chosen system (`HEq` for the former since `Π^tp_Ÿ` depends on `L 0`; an
  equality for the latter, whose type does not depend on the system, together with the
  compatibility `ThetaYddCompat` of the chosen system). These follow from
  `eq_thetaSys_of_explicit` by substitution (`subst`/`rfl`); they are not separate results.
* `SysC1`, `SysCompat`, `classOfSys` (abbreviations, by definition `LevelsDominated`, the
  inclusion `ι(P) ⊆ Π^tp_Ÿ` and `classOfIotaP` for an arbitrary system) and
  `exists_classOfSys_eq_thetaClassPull` (the previous statement in their terms): wrappers with the
  argument pattern of `thetaClassPull`, so that the statement can be instantiated at the concrete
  field `K_v` (`MonoTheta/ThetaClassVUnique.lean`, `exists_eq_thetaClassV_of_explicit`) without
  re-elaborating the generic objects.

## What this is and is not

* It is **not** [EtTh] Thm. 1.6 or Prop. 1.3's independence statement. [EtTh] Prop. 1.3
  (`references/etth.txt`, p. 19) says "the set of cohomology classes `O^×_{K/K̈} · η^Θ_N ∈
  H¹(Π^tp_Y, Δ_Θ ⊗ (½ℤ/Nℤ))` is independent of the choices of `s_1, s_N, τ_N`", and Prop. 1.4
  (iii) says "the classes `O^×_K̈ · η̈^Θ ∈ H¹(Π^tp_Ÿ, Δ_Θ)` of Proposition 1.3 are precisely the
  'Kummer classes' associated to `O^×_K̈`-multiples of `Θ̈`": in [EtTh] the class is only defined
  up to `O^×_K̈`-multiples (and, in Thm. 1.6 (iii), up to `Π^tp_X/Π^tp_Y ≅ ℤ`-conjugates). Here the
  system is normalised by its values at Tate points (`F(u) = f_N(u^N)`, `thetaLevel`), which
  removes the `O^×`-indeterminacy; it then has **no** indeterminacy at all, by the elementary
  uniqueness above. The anabelian content of Thm. 1.6 (that the class is determined by the
  topological group `Π^tp_X` up to that indeterminacy) is the debt `EtThThm16` and is not touched.
* Which inputs: `thetaClassPull` depends on the chosen system, which by
  `eq_thetaSys_of_explicit` is determined by `K, t, s, h12` (the data of `ThetaSysExplicit`);
  it still depends on the non-canonical `omegaEquiv hC` (independence of that choice is not
  proved) and on `V`.
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.EtaleTheta

section Unique

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) {h12 : (12 : K) ≠ 0}
  {s : Kˣ} {hs : s ^ 2 = t.q}

local notation "Ωq" => FFClosure (curveE t.tateCurve)
local notation "τq" => coordT (xN t.tateCurve)

include h2 in
/-- **Uniqueness of a theta system in explicit form** (proved): two systems satisfying
`ThetaSysExplicit` have the same levels and, at every level, the same unit as an element of `Ω`.
An element of `K(E_q)` is determined by its values at the Tate points off the zeros of
`ψ_m ≠ 0` (`eq_of_hasTateValue`), so the `g_X, g_Y, F` of the two systems agree. -/
theorem thetaSysExplicit_unique {L L' : ℕ → IntermediateField (K₀ K τq) Ωq}
    {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq))}
    {hL' : ∀ j, IsOpen ((L' j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq))}
    {η : ∀ j, units (fieldData (transcendental_tau t.tateCurve) (L j) (hL j))}
    {η' : ∀ j, units (fieldData (transcendental_tau t.tateCurve) (L' j) (hL' j))}
    (hE : ThetaSysExplicit h12 hs L hL η) (hE' : ThetaSysExplicit h12 hs L' hL' η') :
    L = L' ∧ ∀ j,
      (((η j : (F (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)))ˣ) :
          F (fieldData (transcendental_tau t.tateCurve) (L j) (hL j))) : Ωq) =
        (((η' j : (F (fieldData (transcendental_tau t.tateCurve) (L' j) (hL' j)))ˣ) :
          F (fieldData (transcendental_tau t.tateCurve) (L' j) (hL' j))) : Ωq) := by
  have key : ∀ j, L j = L' j ∧
      (((η j : (F (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)))ˣ) :
          F (fieldData (transcendental_tau t.tateCurve) (L j) (hL j))) : Ωq) =
        (((η' j : (F (fieldData (transcendental_tau t.tateCurve) (L' j) (hL' j)))ˣ) :
          F (fieldData (transcendental_tau t.tateCurve) (L' j) (hL' j))) : Ωq) := by
    intro j
    obtain ⟨gX, gY, Fθ, hLj, hηj, hv⟩ := hE j
    obtain ⟨gX', gY', Fθ', hLj', hηj', hv'⟩ := hE' j
    have hoff : ∀ (u : Kˣ) (hu : OffOrbit t u),
        evalTate t h12 hu (psiN t.tateCurve (2 * (2 * (j + 1)))) ≠ 0 →
        OffOrbit t (u ^ (2 * (2 * (j + 1)))) := fun u hu hψ =>
      (hasTateValue_mulByNHom (h12 := h12) (2 * (2 * (j + 1))) h2 hu hψ).1
    have hD := psiN_ne_zero_of_neZero t.tateCurve (2 * (2 * (j + 1)))
    have eX : gX = gX' := eq_of_hasTateValue (h12 := h12) hD
      (fun u hu hψ => (hv u hu (hoff u hu hψ)).1) (fun u hu hψ => (hv' u hu (hoff u hu hψ)).1)
    have eY : gY = gY' := eq_of_hasTateValue (h12 := h12) hD
      (fun u hu hψ => (hv u hu (hoff u hu hψ)).2.1)
      (fun u hu hψ => (hv' u hu (hoff u hu hψ)).2.1)
    have eF : Fθ = Fθ' := eq_of_hasTateValue (h12 := h12) hD
      (fun u hu hψ => (hv u hu (hoff u hu hψ)).2.2)
      (fun u hu hψ => (hv' u hu (hoff u hu hψ)).2.2)
    subst eX eY eF
    exact ⟨hLj.trans hLj'.symm, hηj.trans hηj'.symm⟩
  exact ⟨funext fun j => (key j).1, fun j => (key j).2⟩

include h2 in
/-- `thetaSysExplicit_unique` as `L = L' ∧ HEq η η'` (the units of the two systems live in types
depending on the levels; after `L = L'` they are equal). -/
theorem thetaSysExplicit_heq {L L' : ℕ → IntermediateField (K₀ K τq) Ωq}
    {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq))}
    {hL' : ∀ j, IsOpen ((L' j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq))}
    {η : ∀ j, units (fieldData (transcendental_tau t.tateCurve) (L j) (hL j))}
    {η' : ∀ j, units (fieldData (transcendental_tau t.tateCurve) (L' j) (hL' j))}
    (hE : ThetaSysExplicit h12 hs L hL η) (hE' : ThetaSysExplicit h12 hs L' hL' η') :
    L = L' ∧ HEq η η' := by
  obtain ⟨e, h⟩ := thetaSysExplicit_unique h2 hE hE'
  subst e
  exact ⟨rfl, heq_of_eq (funext fun j => Subtype.ext (Units.ext (Subtype.ext (h j))))⟩

end Unique

namespace CoordChange

attribute [local instance low] Classical.propDecidable

open Anabelian Anabelian.Genuine CurvesJacobian CurvesJacobian.Cusp

section System

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) (O : ValuationSubring K) (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)

local notation "Ωq" => FFClosure (curveE t.tateCurve)
local notation "τq" => coordT (xN t.tateCurve)

/-- **Every system in explicit form is the chosen one** (proved: `thetaSysExplicit_heq` and
`thetaSys_explicit`): `L = thetaSysL` and `η ≍ thetaSysEta`. In particular every system satisfying
the specification of `exists_thetaSys` (whose last conjunct is `ThetaSysExplicit`) is the chosen
system, so `Classical.choose` in `thetaSysL`, `thetaSysEta` makes no choice beyond the proofs. -/
theorem eq_thetaSys_of_explicit {L : ℕ → IntermediateField (K₀ K τq) Ωq}
    {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq))}
    {η : ∀ j, units (fieldData (transcendental_tau t.tateCurve) (L j) (hL j))}
    (hE : ThetaSysExplicit h12 hs L hL η) :
    L = thetaSysL h2 h12 hs O hO ∧ HEq η (thetaSysEta h2 h12 hs O hO) :=
  thetaSysExplicit_heq h2 hE (thetaSys_explicit h2 h12 hs O hO)

/-- **MR14's theta class mod `n` does not depend on the system** (among systems in explicit
form): for every system `(L, η)` satisfying `ThetaSysExplicit`, with C1 at `V`, the class
`thetaClassTemp η hC1 n` on `Π^tp_Ÿ` is the one of the chosen system. By substitution from
`eq_thetaSys_of_explicit` (`HEq`, since `Π^tp_Ÿ` is defined from `L 0`). -/
theorem thetaClassTemp_heq_of_explicit {L : ℕ → IntermediateField (K₀ K τq) Ωq}
    {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq))}
    [∀ j, Fact ((hemiData t.tateCurve).L ≤ L j)]
    [∀ j, Algebra.Etale (DX t).R (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)).R]
    {η : ∀ j, units (fieldData (transcendental_tau t.tateCurve) (L j) (hL j))}
    (hE : ThetaSysExplicit h12 hs L hL η) (V : ValuationSubring Ωq)
    (hV : V.comap (algebraMap K Ωq) = O) (hC1 : LevelsDominated V hV (tateDataX O hO hs h12) hL)
    (n : ℕ) [NeZero n] :
    haveI := thetaSysL_fact h2 h12 hs O hO
    haveI := thetaSysL_etale h2 h12 hs O hO
    HEq (thetaClassTemp η hC1 n)
      (thetaClassTemp (thetaSysEta h2 h12 hs O hO) (thetaSysC1 h2 h12 hs O hO V hV) n) := by
  obtain ⟨rfl, h⟩ := eq_thetaSys_of_explicit h2 h12 hs O hO hE
  obtain rfl := eq_of_heq h
  rfl

end System

section Pull

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

local notation "Ωq" => FFClosure (curveE t.tateCurve)
local notation "τq" => coordT (xN t.tateCurve)

/-- **The pulled-back theta class does not depend on the system** (among systems in explicit
form): for every system `(L, η)` satisfying `ThetaSysExplicit`, with C1 and `ι(P) ⊆ Π^tp_Ÿ` for
it, the chosen system satisfies `ThetaYddCompat` for `P` and MR14's class mod `N` of that system
pulled back to `P ⊆ Π^tp_X̲` (`classOfIotaP`) is `thetaClassPull` (the chosen system). By
substitution from `eq_thetaSys_of_explicit`; the classes have the same type, so this is an
equality. -/
theorem classOfIotaP_eq_thetaClassPull {L : ℕ → IntermediateField (K₀ K τq) Ωq}
    {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq))}
    [∀ j, Fact ((hemiData t.tateCurve).L ≤ L j)]
    [∀ j, Algebra.Etale (DX t).R (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)).R]
    {η : ∀ j, units (fieldData (transcendental_tau t.tateCurve) (L j) (hL j))}
    (hE : ThetaSysExplicit h12 hs L hL η)
    (hC1 : LevelsDominated (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)
      (tateDataX O hO hs h12) hL)
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ∀ γ ∈ P, iota hgp hC O hV γ ∈
      piYddotX (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)
        (tateDataX O hO hs h12) hL)
    (N : ℕ) [NeZero N] :
    ∃ h1' : ThetaYddCompat h2 h12 hs hO hgp hC hV P,
      classOfIotaP hgp hC O hV (tateDataX O hO hs h12) η hC1 P h1 N =
        thetaClassPull h2 h12 hs hO hgp hC hV P h1' N := by
  obtain ⟨rfl, h⟩ := eq_thetaSys_of_explicit h2 h12 hs O hO hE
  obtain rfl := eq_of_heq h
  exact ⟨h1, rfl⟩

/-- C1 at the base point of the pull-back (`valX hC`) for an arbitrary system of levels `L`
(`LevelsDominated` at MR14's Tate data `tateDataX`). A wrapper with the argument pattern of
`ThetaYddCompat`, so that it can be stated at concrete fields without re-elaborating the generic
objects (it is `LevelsDominated …` by definition). -/
abbrev SysC1 {L : ℕ → IntermediateField (K₀ K τq) Ωq}
    (hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq)))
    [∀ j, Fact ((hemiData t.tateCurve).L ≤ L j)]
    [∀ j, Algebra.Etale (DX t).R (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)).R] :
    Prop :=
  LevelsDominated (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)
    (tateDataX O hO hs h12) hL

/-- `ι(P) ⊆ Π^tp_Ÿ` for an arbitrary system of levels `L` (for the chosen system this is
`ThetaYddCompat`, which is stated with `thetaSysL`). A wrapper, as `SysC1`. -/
abbrev SysCompat {L : ℕ → IntermediateField (K₀ K τq) Ωq}
    (hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq)))
    [∀ j, Fact ((hemiData t.tateCurve).L ≤ L j)]
    [∀ j, Algebra.Etale (DX t).R (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)).R]
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV)) : Prop :=
  ∀ γ ∈ P, iota hgp hC O hV γ ∈
    piYddotX (valX hC (V := V)) (comap_V₂ (omegaEquiv hC) O (mem_valX hC) hV)
      (tateDataX O hO hs h12) hL

/-- MR14's class mod `N` of an arbitrary system `(L, η)`, pulled back to `P ⊆ Π^tp_X̲`
(`classOfIotaP` at `tateDataX`; a wrapper, as `SysC1`). -/
abbrev classOfSys {L : ℕ → IntermediateField (K₀ K τq) Ωq}
    {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq))}
    [∀ j, Fact ((hemiData t.tateCurve).L ≤ L j)]
    [∀ j, Algebra.Etale (DX t).R (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)).R]
    (η : ∀ j, units (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)))
    (hC1 : SysC1 h12 hs hO hC hV hL) (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : SysCompat h12 hs hO hgp hC hV hL P) (N : ℕ) [NeZero N] : ContH1 P (Mu N (Ω E)) :=
  classOfIotaP hgp hC O hV (tateDataX O hO hs h12) η hC1 P h1 N

/-- `classOfIotaP_eq_thetaClassPull` in terms of the wrappers `SysC1`, `SysCompat`,
`classOfSys` (the same statement). -/
theorem exists_classOfSys_eq_thetaClassPull {L : ℕ → IntermediateField (K₀ K τq) Ωq}
    {hL : ∀ j, IsOpen ((L j).fixingSubgroup : Set (Ωq ≃ₐ[K₀ K τq] Ωq))}
    [∀ j, Fact ((hemiData t.tateCurve).L ≤ L j)]
    [∀ j, Algebra.Etale (DX t).R (fieldData (transcendental_tau t.tateCurve) (L j) (hL j)).R]
    {η : ∀ j, units (fieldData (transcendental_tau t.tateCurve) (L j) (hL j))}
    (hE : ThetaSysExplicit h12 hs L hL η) (hC1 : SysC1 h12 hs hO hC hV hL)
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : SysCompat h12 hs hO hgp hC hV hL P) (N : ℕ) [NeZero N] :
    ∃ h1' : ThetaYddCompat h2 h12 hs hO hgp hC hV P,
      classOfSys h12 hs hO hgp hC hV η hC1 P h1 N =
        thetaClassPull h2 h12 hs hO hgp hC hV P h1' N :=
  classOfIotaP_eq_thetaClassPull h2 h12 hs hO hgp hC hV hE hC1 P h1 N

end Pull

end CoordChange

end Iut.EtaleTheta

-- statements at MR14's Tate-curve objects; see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
