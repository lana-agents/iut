/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.RecFunctionField
import Iut.Reconstruction.Thm19.NFModelLine
import Iut.Reconstruction.Uchida.KappaCoric

/-!
# The κ-coric subsets of the reconstructed function field (R8b step 2)

IUT I, Remark 3.1.7 (i), (ii) (`Inter-universal Teichmuller Theory I.txt` l.4320–4389) singles out
the κ-, ∞κ- and ∞κ×-coric rational functions on `C_L` (`L = F_mod` or `(F_mod)_v`); IUT I,
Def. 5.2 (v) (l.9228–9268) constructs isomorphs `M^κ_v, M^{∞κ}_v, M^{∞κ×}_v` of these pseudo-monoids
group-theoretically, via [AbsTopIII] Thm 1.9 (a), (d), (e). The conditions of Rem. 3.1.7 (i) only
involve poles, zeroes and values at (strictly) critical points, i.e. the triple
`(K^×_{Z_NF}, {ord_x}, {U_x})` reconstructed in `Thm19/RecFunctionField.lean` (`recTriple`), and
for NF-rational functions the divisor is automatically "defined over a number field" (the points of
the triple are the places of `F_NF / ℚ̄`). This file:

* `recSubset p`: the subset of `recFunctionField N hkF` of the Kummer classes satisfying a predicate
  `p` on the reconstructed triple, and `mem_recSubset_iff` (membership of the class of `f ∈ F_NF`
  is the corresponding predicate on the triple of `F_NF`, via `recIso`);
* **`recKappa`, `recInfKappa`, `recInfKappaTimes`**: the κ-, ∞κ-, ∞κ×-coric subsets of
  `recFunctionField` (`Uchida/KappaCoric.lean`), for given sets of critical and strictly critical
  points, with **`mem_recKappa_iff`** etc.: `recFunctionFieldEquiv f` is in the subset iff `f` is
  κ-coric as a function on the NF-curve;
* for the coarse line `|C_L|` (an NF-model containing the coordinate `t`, e.g. `nfModelLine`):
  `strictCrit N htN g` (the zeroes of `g(t)`, `g` the 2-torsion polynomial: the points over the
  `x`-coordinates of the non-zero 2-torsion points) and `crit N htN g` (these and the pole of `t`,
  the point over the origin, i.e. the cusp of `|C_L|^cpt`); **`mKappa`, `mInfKappa`,
  `mInfKappaTimes`**, and the `L`-rational part **`mKappaRat`** (the κ-coric functions on `C_L`
  itself, i.e. in `F D = L(t)`; IUT I, Def. 5.2 (v): `M^κ_v` is the set of `π₁^rat`-invariants of
  `M^{∞κ}_v`).

Whether the critical points and the field `F D` are themselves reconstructed from `π₁` is part of
the functoriality of [AbsTopIII] Thm 1.9 along `Aut(π₁(C_v))` (R8b step 3, together with
`PFixedLift`; see `Plans/MR9Plan.md`). `Uchida.ValEvalData.Iso.isKappaCoric_iff` shows that any
isomorphism of reconstructed triples matching the critical points preserves these subsets.
-/

open KummerTheory Curve AffOrbicurve WeilCurves.FunctionField CurvesJacobian.Kummer IsLocalRing
  Polynomial

universe u

noncomputable section

namespace Iut.Reconstruction.Thm19

open CurvesJacobian StageIdx Uchida

set_option linter.unusedSectionVars false

attribute [local instance] isAlgClosed_algebraicClosure isFunctionField_fnf
  CurvesJacobian.isFunctionField_F

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  {D : Pi1.Orbifold.GaloisData k t} [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  [CharZero Ω] [Fact (D.H ≤ D.HL)] [Fact (IsTorallyKummerFaithful k)] (N : NFModel D)
  (hkF : ∀ x : F D, IsAlgebraic k x → x ∈ Set.range (algebraMap k (F D)))

section Subset

/-- The subset of `recFunctionField` of the Kummer classes satisfying `p`. -/
def recSubset (p : (recTriple N hkF).G → Prop) : Set (recFunctionField N hkF) :=
  {a | ∃ f : (recTriple N hkF).G, toWZ N hkF a = WithZero.coe f ∧ p f}

/-- The class of a nonzero `f ∈ F_NF` in `recFunctionField` is its Kummer class. -/
lemma toWZ_recFunctionFieldEquiv {f : fnf N} (hf : f ≠ 0) :
    toWZ N hkF (recFunctionFieldEquiv N hkF f) =
      WithZero.coe (α := (recTriple N hkF).G) (kummerNFEquiv N hkF (Units.mk0 f hf)) := by
  classical
  change (recIso N hkF).mapZ (WithZero.withZeroUnitsEquiv.symm f) = _
  rw [show WithZero.withZeroUnitsEquiv.symm f = ((Units.mk0 f hf : (fnf N)ˣ) : WithZero _) by
    simp [hf]]
  rw [ValEvalData.Iso.mapZ_coe, recIso_φ]

lemma toWZ_recFunctionFieldEquiv_zero : toWZ N hkF (recFunctionFieldEquiv N hkF 0) = 0 := by
  classical
  change (recIso N hkF).mapZ (WithZero.withZeroUnitsEquiv.symm (0 : fnf N)) = 0
  simp

/-- **Membership in `recSubset`**: the class of `f` lies in `recSubset p` iff `f ≠ 0` and `f`
satisfies the predicate `q` on the triple of `F_NF` that `p` transports to. -/
theorem mem_recSubset_iff (p : (recTriple N hkF).G → Prop) (q : (fnf N)ˣ → Prop)
    (hpq : ∀ f, p (kummerNFEquiv N hkF f) ↔ q f) (f : fnf N) :
    recFunctionFieldEquiv N hkF f ∈ recSubset N hkF p ↔ ∃ hf : f ≠ 0, q (Units.mk0 f hf) := by
  constructor
  · rintro ⟨g, hg, hp⟩
    have hf : f ≠ 0 := by
      rintro rfl
      rw [toWZ_recFunctionFieldEquiv_zero] at hg
      exact WithZero.zero_ne_coe hg
    refine ⟨hf, (hpq _).1 ?_⟩
    rw [toWZ_recFunctionFieldEquiv N hkF hf] at hg
    rwa [WithZero.coe_inj.1 hg]
  · rintro ⟨hf, hq⟩
    exact ⟨_, toWZ_recFunctionFieldEquiv N hkF hf, (hpq _).2 hq⟩

end Subset

section Kappa

variable (crit sc : Set (Place (algebraicClosure ℚ Ω) (fnf N)))

/-- **The κ-coric subset of `recFunctionField`** (IUT I, Rem. 3.1.7 (i), Def. 5.2 (v)). -/
def recKappa : Set (recFunctionField N hkF) :=
  recSubset N hkF ((recTriple N hkF).IsKappaCoric crit sc)

/-- **The ∞κ-coric subset of `recFunctionField`** (IUT I, Rem. 3.1.7 (ii)). -/
def recInfKappa : Set (recFunctionField N hkF) :=
  recSubset N hkF ((recTriple N hkF).IsInfKappaCoric crit sc)

/-- **The ∞κ×-coric subset of `recFunctionField`** (IUT I, Rem. 3.1.7 (ii)), for a subgroup `UL`
of `F_NF^×` (the units `U_L` of `L` lying in `F_NF`). -/
def recInfKappaTimes (UL : Subgroup (fnf N)ˣ) : Set (recFunctionField N hkF) :=
  recSubset N hkF ((recTriple N hkF).IsInfKappaCoricTimes crit sc
    (UL.map (kummerNFEquiv N hkF).toMonoidHom))

/-- The class of `f` is in `recKappa` iff `f` is κ-coric on the NF-curve. -/
theorem mem_recKappa_iff (f : fnf N) :
    recFunctionFieldEquiv N hkF f ∈ recKappa N hkF crit sc ↔
      ∃ hf : f ≠ 0, (nfTriple N).IsKappaCoric crit sc (Units.mk0 f hf) :=
  mem_recSubset_iff N hkF _ _ (fun g => (recIso N hkF).isKappaCoric_iff (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) g) f

theorem mem_recInfKappa_iff (f : fnf N) :
    recFunctionFieldEquiv N hkF f ∈ recInfKappa N hkF crit sc ↔
      ∃ hf : f ≠ 0, (nfTriple N).IsInfKappaCoric crit sc (Units.mk0 f hf) :=
  mem_recSubset_iff N hkF _ _ (fun g => (recIso N hkF).isInfKappaCoric_iff (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) g) f

theorem mem_recInfKappaTimes_iff (UL : Subgroup (fnf N)ˣ) (f : fnf N) :
    recFunctionFieldEquiv N hkF f ∈ recInfKappaTimes N hkF crit sc UL ↔
      ∃ hf : f ≠ 0, (nfTriple N).IsInfKappaCoricTimes crit sc UL (Units.mk0 f hf) :=
  mem_recSubset_iff N hkF _ _ (fun g => (recIso N hkF).isInfKappaCoricTimes_iff
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) UL g) f

/-- κ-coric classes are ∞κ-coric. -/
lemma recKappa_subset_recInfKappa : recKappa N hkF crit sc ⊆ recInfKappa N hkF crit sc :=
  fun _ ⟨f, hf, h⟩ => ⟨f, hf, h.isInfKappaCoric⟩

end Kappa

section Line

/-! ### The critical points of the coarse line `|C_L|` -/

variable {N} (htN : t ∈ N.FNF) (g : (algebraicClosure ℚ Ω)[X])

/-- The coordinate `t` as an element of `F_NF`. -/
def tLine : fnf N := ⟨t, htN⟩

/-- **The strictly critical points** of `|C_L|^cpt` over `ℚ̄`: the zeroes of `g(t)` (for `g` the
2-torsion polynomial of `E`, the points over the `x`-coordinates of the non-zero 2-torsion
points). -/
def strictCrit : Set (Place (algebraicClosure ℚ Ω) (fnf N)) :=
  {P | aeval (tLine htN) g ∈ P.1.nonunits}

/-- **The critical points**: the strictly critical points and the pole of `t` (the point over the
origin of `E`, i.e. the unique cusp of `|C_L|^cpt`). -/
def crit : Set (Place (algebraicClosure ℚ Ω) (fnf N)) :=
  strictCrit htN g ∪ {P | tLine htN ∉ P.1}

variable (N)

/-- **`M^κ`**: the κ-coric classes of the coarse line `|C_L|` with critical points from `g`. -/
abbrev mKappa : Set (recFunctionField N hkF) := recKappa N hkF (crit htN g) (strictCrit htN g)

/-- **`M^{∞κ}`**. -/
abbrev mInfKappa : Set (recFunctionField N hkF) :=
  recInfKappa N hkF (crit htN g) (strictCrit htN g)

/-- **`M^{∞κ×}`**, for `U_L ∩ F_NF^×` given as `UL`. -/
abbrev mInfKappaTimes (UL : Subgroup (fnf N)ˣ) : Set (recFunctionField N hkF) :=
  recInfKappaTimes N hkF (crit htN g) (strictCrit htN g) UL

/-- **The `L`-rational κ-coric classes**: the classes of κ-coric functions lying in the function
field `F D = L(t)` of `C_L` (IUT I, Rem. 3.1.7 (i): κ-coric functions are rational functions on
`C_L`; Def. 5.2 (v): `M^κ_v` is the set of `π₁^rat`-invariants of `M^{∞κ}_v`). -/
def mKappaRat : Set (recFunctionField N hkF) :=
  {a ∈ mKappa N hkF htN g | ((recFunctionFieldEquiv N hkF).symm a : Ω) ∈ F D}

theorem mem_mKappaRat_iff (f : fnf N) :
    recFunctionFieldEquiv N hkF f ∈ mKappaRat N hkF htN g ↔
      (f : Ω) ∈ F D ∧ ∃ hf : f ≠ 0,
        (nfTriple N).IsKappaCoric (crit htN g) (strictCrit htN g) (Units.mk0 f hf) := by
  change recFunctionFieldEquiv N hkF f ∈ mKappa N hkF htN g ∧
    (((recFunctionFieldEquiv N hkF).symm (recFunctionFieldEquiv N hkF f) : fnf N) : Ω) ∈ F D ↔ _
  rw [RingEquiv.symm_apply_apply, mem_recKappa_iff, and_comm]

end Line

end Iut.Reconstruction.Thm19
