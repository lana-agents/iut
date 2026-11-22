/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Uchida.Basic

/-!
# κ-, ∞κ- and ∞κ×-coric elements of a triple (IUT I, Remark 3.1.7 (i), (ii))

IUT I, Remark 3.1.7 (i) (`Inter-universal Teichmuller Theory I.txt` l.4345–4364): a rational
function `f` on `C_L` (`L = F_mod` or `(F_mod)_v`) is **κ-coric** if

* whenever `f ∉ L`, over `\bar{L}` it has precisely one pole but at least two distinct zeroes;
* its divisor of zeroes and poles is defined over a number field and avoids the critical points;
* it restricts to a root of unity at every strictly critical point.

Remark 3.1.7 (ii) (l.4382–4389): `f` is **∞κ-coric** if `fⁿ` is κ-coric for some `n ≥ 1`, and
**∞κ×-coric** if `c · f` is ∞κ-coric for some `c ∈ U_L`.

All three conditions are statements about `ord_x` and about values at points, i.e. about the triple
`(K^×, {ord_x}, {U_x})` of [AbsTopIII] Prop. 1.3 (a)–(c) (`ValEvalData`) together with the sets of
critical and strictly critical points. They are stated here for an abstract triple `T` (the points
of `T` are the points over `\bar{L}`; for the triple of the NF-portion of `[AbsTopIII]` Thm 1.9 all
points are NF-points, so "defined over a number field" is automatic, cf. `Thm19/KappaCoric.lean`):

* `ValEvalData.IsKappaCoric T crit sc f`, `IsInfKappaCoric`, `IsInfKappaCoricTimes`;
* **`Iso.isKappaCoric_iff`** (and the ∞κ, ∞κ× versions): an isomorphism of triples matching the
  (strictly) critical points preserves κ-, ∞κ- and ∞κ×-coricity — the sets are determined by the
  triple, hence by the data reconstructed in `Thm19/RecFunctionField.lean`;
* `isKappaCoric_of_isOfFinOrder` (roots of unity are κ-coric), `IsKappaCoric.not_inv`
  ("it is never the case that both `f` and `f⁻¹` are κ-coric", l.4369–4371 for `f ∉ L`),
  **`IsKappaCoric.isOfFinOrder_of_mul`** ("if `f` and `c · f` are κ-coric, then `c` is a root of
  unity", l.4378–4380, when there is a strictly critical point and `U_x ∩ L^× = 1`).
-/

namespace Iut.Reconstruction.Uchida

universe u

namespace ValEvalData

variable (T : ValEvalData.{u}) (crit sc : Set T.P)

/-- **κ-coric** (IUT I, Rem. 3.1.7 (i)): if `f ∉ L^×` (`consts`), it has exactly one pole and at
least two distinct zeroes; its divisor avoids the critical points `crit`; it takes a root-of-unity
value at every strictly critical point (`sc`). -/
def IsKappaCoric (f : T.G) : Prop :=
  (f ∉ T.consts → (∃! x, T.val x f < 0) ∧ ∃ x y, x ≠ y ∧ 0 < T.val x f ∧ 0 < T.val y f) ∧
  (∀ x ∈ crit, T.val x f = 0) ∧
  ∀ x ∈ sc, ∃ ζ, T.EvalAt x f ζ ∧ IsOfFinOrder ζ

/-- **∞κ-coric** (IUT I, Rem. 3.1.7 (ii)): some positive power is κ-coric. -/
def IsInfKappaCoric (f : T.G) : Prop := ∃ n : ℕ, 0 < n ∧ T.IsKappaCoric crit sc (f ^ n)

/-- **∞κ×-coric** (IUT I, Rem. 3.1.7 (ii)): `c · f` is ∞κ-coric for some `c ∈ U_L` (`UL`). -/
def IsInfKappaCoricTimes (UL : Subgroup T.G) (f : T.G) : Prop :=
  ∃ c ∈ UL, T.IsInfKappaCoric crit sc (c * f)

variable {T crit sc}

lemma IsKappaCoric.isInfKappaCoric {f : T.G} (h : T.IsKappaCoric crit sc f) :
    T.IsInfKappaCoric crit sc f :=
  ⟨1, one_pos, by rwa [pow_one]⟩

lemma IsInfKappaCoric.isInfKappaCoricTimes {f : T.G} (h : T.IsInfKappaCoric crit sc f)
    (UL : Subgroup T.G) : T.IsInfKappaCoricTimes crit sc UL f :=
  ⟨1, UL.one_mem, by rwa [one_mul]⟩

/-- An element `c` of `L^×` (`consts`) evaluates to itself everywhere. -/
lemma evalAt_self_of_mem_consts {c : T.G} (hc : c ∈ T.consts) (x : T.P) : T.EvalAt x c c :=
  ⟨(T.mem_consts_iff.1 hc) x, hc, by rw [mul_inv_cancel]; exact (T.U x).one_mem⟩

/-- **Roots of unity are κ-coric.** -/
lemma isKappaCoric_of_isOfFinOrder {ζ : T.G} (hc : ζ ∈ T.consts) (hζ : IsOfFinOrder ζ) :
    T.IsKappaCoric crit sc ζ :=
  ⟨fun h => absurd hc h, fun x _ => (T.mem_consts_iff.1 hc) x,
    fun x _ => ⟨ζ, T.evalAt_self_of_mem_consts hc x, hζ⟩⟩

lemma val_inv (x : T.P) (f : T.G) : T.val x f⁻¹ = -T.val x f := by
  simp [val, map_inv, toAdd_inv]

/-- **`f` and `f⁻¹` are never both κ-coric** for `f ∉ L^×` (IUT I, Rem. 3.1.7 (i)): two
distinct zeroes of `f` would be two poles of `f⁻¹`. -/
lemma IsKappaCoric.not_inv {f : T.G} (hf : T.IsKappaCoric crit sc f) (hc : f ∉ T.consts) :
    ¬ T.IsKappaCoric crit sc f⁻¹ := fun hf' => by
  obtain ⟨-, x, y, hxy, hx, hy⟩ := hf.1 hc
  obtain ⟨⟨z, -, hz⟩, -⟩ := hf'.1 fun h => hc (by simpa using T.consts.inv_mem h)
  have hx' : T.val x f⁻¹ < 0 := by rw [val_inv]; omega
  have hy' : T.val y f⁻¹ < 0 := by rw [val_inv]; omega
  exact hxy ((hz x hx').trans (hz y hy').symm)

/-- **If `f` and `c · f` are κ-coric for `c ∈ L^×`, then `c` is a root of unity** (IUT I,
Rem. 3.1.7 (i)), given a strictly critical point `x` with `U_x ∩ L^× = 1` (true for the triple of
a function field: an element of `L^×` with value `1` is `1`). -/
lemma IsKappaCoric.isOfFinOrder_of_mul {f c : T.G} (hf : T.IsKappaCoric crit sc f)
    (hcf : T.IsKappaCoric crit sc (c * f)) (hc : c ∈ T.consts) {x : T.P} (hx : x ∈ sc)
    (hU : ∀ d ∈ T.consts, d ∈ T.U x → d = 1) : IsOfFinOrder c := by
  obtain ⟨ζ, ⟨-, hζc, hζU⟩, hζ⟩ := hf.2.2 x hx
  obtain ⟨ζ', ⟨-, hζ'c, hζ'U⟩, hζ'⟩ := hcf.2.2 x hx
  have h1 : c * ζ * ζ'⁻¹ ∈ T.U x := by
    have := (T.U x).mul_mem hζ'U ((T.U x).inv_mem hζU)
    have e : c * ζ * ζ'⁻¹ = c * f * ζ'⁻¹ * (f * ζ⁻¹)⁻¹ := by
      calc c * ζ * ζ'⁻¹ = c * ζ * ζ'⁻¹ * (f * f⁻¹) := by rw [mul_inv_cancel, mul_one]
        _ = c * f * ζ'⁻¹ * (ζ * f⁻¹) := by ac_rfl
        _ = c * f * ζ'⁻¹ * (f * ζ⁻¹)⁻¹ := by rw [mul_inv_rev, inv_inv]
    rw [e]
    exact this
  have h2 : c * ζ * ζ'⁻¹ ∈ T.consts :=
    T.consts.mul_mem (T.consts.mul_mem hc hζc) (T.consts.inv_mem hζ'c)
  have h3 : c = ζ' * ζ⁻¹ := by
    calc c = c * (ζ * ζ⁻¹) * (ζ'⁻¹ * ζ') := by rw [mul_inv_cancel, inv_mul_cancel, mul_one, mul_one]
      _ = c * ζ * ζ'⁻¹ * (ζ' * ζ⁻¹) := by ac_rfl
      _ = ζ' * ζ⁻¹ := by rw [hU _ h2 h1, one_mul]
  rw [h3]
  exact (Commute.all _ _).isOfFinOrder_mul hζ' hζ.inv

end ValEvalData

namespace ValEvalData.Iso

variable {T T' : ValEvalData.{u}} (e : T.Iso T') {crit sc : Set T.P} {crit' sc' : Set T'.P}
  (hcrit : ∀ x, e.σ x ∈ crit' ↔ x ∈ crit) (hsc : ∀ x, e.σ x ∈ sc' ↔ x ∈ sc)

include hcrit hsc in
/-- **κ-coricity is transported by isomorphisms of triples** matching the (strictly) critical
points: the κ-coric functions are determined by the triple. -/
theorem isKappaCoric_iff (f : T.G) :
    T'.IsKappaCoric crit' sc' (e.φ f) ↔ T.IsKappaCoric crit sc f := by
  have hconsts := e.mem_consts_iff f
  unfold IsKappaCoric
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine imp_congr (not_congr hconsts) (and_congr ?_ ?_)
    · rw [← e.σ.existsUnique_congr_right]
      simp only [e.val_eq]
    · rw [← e.σ.exists_congr_right]
      refine exists_congr fun x => ?_
      rw [← e.σ.exists_congr_right]
      simp only [e.val_eq, e.σ.injective.ne_iff]
  · rw [← e.σ.forall_congr_right]
    simp only [hcrit, e.val_eq]
  · rw [← e.σ.forall_congr_right]
    refine forall_congr' fun x => imp_congr (hsc x) ?_
    rw [← e.φ.exists_congr_right]
    refine exists_congr fun ζ => and_congr (e.evalAt_iff x f ζ) ?_
    exact ⟨fun h => by simpa using e.φ.symm.toMonoidHom.isOfFinOrder h,
      fun h => e.φ.toMonoidHom.isOfFinOrder h⟩

include hcrit hsc in
theorem isInfKappaCoric_iff (f : T.G) :
    T'.IsInfKappaCoric crit' sc' (e.φ f) ↔ T.IsInfKappaCoric crit sc f := by
  unfold IsInfKappaCoric
  refine exists_congr fun n => and_congr Iff.rfl ?_
  rw [← map_pow]
  exact e.isKappaCoric_iff hcrit hsc _

include hcrit hsc in
theorem isInfKappaCoricTimes_iff (UL : Subgroup T.G) (f : T.G) :
    T'.IsInfKappaCoricTimes crit' sc' (UL.map e.φ.toMonoidHom) (e.φ f) ↔
      T.IsInfKappaCoricTimes crit sc UL f := by
  unfold IsInfKappaCoricTimes
  constructor
  · rintro ⟨c', hc', h⟩
    obtain ⟨c, hc, rfl⟩ := Subgroup.mem_map.1 hc'
    refine ⟨c, hc, (e.isInfKappaCoric_iff hcrit hsc _).1 ?_⟩
    simpa using h
  · rintro ⟨c, hc, h⟩
    refine ⟨e.φ c, Subgroup.mem_map_of_mem _ hc, ?_⟩
    rw [← map_mul]
    exact (e.isInfKappaCoric_iff hcrit hsc _).2 h

end ValEvalData.Iso

end Iut.Reconstruction.Uchida
