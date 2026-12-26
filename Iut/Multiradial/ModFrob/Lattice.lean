/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.ModFrob.Data
import Iut.Multiradial.Kummer.Lattice

/-!
# Theorem 3.11 (ii)(c) for the Frobenioids `F^⊛_MOD`, `F^⊛_mod` (MR30 WP-MOD)

IUT III, Theorem 3.11 (ii)(c) (`references/iut3.txt` l.9150–9200): "for `j ∈ F^⋇_l`, isomorphisms
of number fields and global non-realified/realified Frobenioids `(n,mM^⊛_MOD)_j ⥲
M^⊛_MOD(n,∘HT^{D-Θ±ellNF})_j`; [...] `(n,mF^⊛_MOD)_j ⥲ F^⊛_MOD(n,∘HT^{D-Θ±ellNF})_j`;
`(n,mF^⊛_mod)_j ⥲ F^⊛_mod(n,∘HT^{D-Θ±ellNF})_j` [...] which are compatible with the respective
natural isomorphisms between "MOD"- and "mod"-subscripted versions [...]. Moreover, as one varies
`m ∈ ℤ`, the various isomorphisms of (b) and of the first line in the first display of (c) are
mutually compatible with one another, relative to the log-links of the `n`-th column [...], in the
sense that the only portions of the domains of these isomorphisms that are possibly related to one
another via the log-links consist of roots of unity in the domains of the log-links
[multiplication by which corresponds, via the log-link, to an "addition by zero" indeterminacy,
i.e., to no indeterminacy!] [...]. This mutual compatibility of the isomorphisms of the first line
in the first display of (c) implies a corresponding mutual compatibility between the isomorphisms
of the second and third lines in the first display of (c) that involve the subscript "MOD" [but not
between the isomorphisms that involve the subscript "mod"! — cf. Proposition 3.10, (iii);
Remark 3.10.1]."

## Proved (no named hypothesis)

* **`integral_iff_isOfFinOrder`** (IUT III, Prop 3.10 (ii), first display, for `M^⊛_MOD` of the
  datum (c), as a subgroup of `∏_v K_v^×`): an element all of whose local components lie in
  `O_{K_v}`, `v ∈ V`, is a root of unity, and conversely (from `LogLink.nonInterference_sect`,
  Kronecker).
* **`thm311_ii_c_MOD_trivial`** (roots of unity act trivially; this is not the `m`-compatibility
  of the "MOD" Kummer isomorphisms, which holds by construction since `kumFMOD` does not depend on
  `m`): such an
  element `ζ` has `β_v(ζ) = 0` for all `v`, so it fixes the trivialisations of every object of
  `F^⊛_MOD` (`τ(ζ·t) = τ(t)`) and every local fractional ideal of every object of `F^⊛_mod`
  (`ζ·J_v = J_v`); `rootAut T ζ` is the induced automorphism of Frobenius degree `1` of an object
  `T` of `F^⊛_MOD`, which fixes the global degree. Together with WP-ii's
  `thm311_ii_c_logKummer` (the log-links send the unit components of such elements to `0`), this
  supports "only roots of unity are related via the log-links, [...] i.e., to no indeterminacy"
  for `F^⊛_MOD`. The `m`-compatibility of the "MOD" Kummer isomorphisms itself is by construction.

## By construction (not proofs of the paper)

* `MDv A`, the étale-like `M^⊛_MOD` of a vertex `A` (read from WP-C2's `MMODk A.Dcirc`), equals the
  datum (c) (`MDv_eq`, from WP-K's `MMODk_vertex`: both sides are the image of `F_mod^×`). The
  Frobenius-like `M^⊛_MOD` of every vertex is the model's `F_mod^×` (WP-K, `Kummer/Mod.lean`),
  localised: `MDfrob D` (`MDfrob_eq`). The Kummer isomorphism preserves the localisations (WP-K's
  `kumMOD_loc`), so **the induced isomorphisms of Frobenioids `kumFMOD`, `kumFmod` are the
  transport along an equality of subgroups**, they do not depend on `m`, and their compatibility
  with `thm311_i_c` (`kumF_compat`) holds by construction. The `m`-uniformity is therefore not
  tested by different objects at different vertices (as for WP-K's `frobRegion_eq`).

## Not formalised: the non-compatibility of the "mod" isomorphisms

The last bracket of the quotation ("but not between the isomorphisms that involve the subscript
'mod'"), explained in IUT III, Remark 3.10.1 (i): "the construction of `(†F^⊛_mod)_α` also involves
the local monoids `Ψ_log(^{A,α}F_v) ⊆ 𝔩𝔬𝔤(^{A,α}F_v)` in an essential way [...]. These local monoids
are subject to a somewhat more complicated 'log-Kummer correspondence' [...] that revolves around
'upper semi-compatibility', i.e., in a word, one-sided inclusions, as opposed to precise
equalities. [...] In particular, one cannot construct log-link-compatible isomorphisms of
Frobenioids for `(†F^⊛_mod)_α` as in the first display of Proposition 3.10, (iii)." (Here
`FrobMod` is the Ex 3.6 (ii) category on the completions `K_v`, not the one built from
`Ψ_log(^{A,α}F_v)` of Prop 3.7 (ii) (see `FrobMod` in `Data.lean`); this deviation is why the
"mod" non-compatibility has no content on these objects.) This is a
statement that a certain kind of construction does not exist. It is **not formalised**: in this
library the Frobenius-like local monoids of all vertices of the lattice are the same (WP-L, WP-K:
the Kummer isomorphisms are the identity on each factor `K_v`), so the transport of an object of
`F^⊛_mod` along the log-links is not defined as a construction on objects, and a formal
non-existence statement could only be false or vacuous on these objects. It is **not a named
debt** either: no theorem assumes it. What is proved about the one-sided inclusions is WP-ii's
(Ind3) inclusion `thm311_ii_a_packet`.
-/

noncomputable section

namespace Iut.Multiradial.ModFrob

open CategoryTheory NumberField Iut.HodgeTheater Iut.Multiradial.Global Iut.Multiradial.Theater
  Iut.LogLink

variable {D : InitialThetaData.{0}}

/-! ### Roots of unity in `M^⊛_MOD` act trivially (Theorem 3.11 (ii)(c), "MOD") -/

lemma coord_MD {P : Input D} (x : (Fmod D)ˣ) (hu : diagU D x ∈ MD D P) (v : VPl D) :
    (coord (MD D P) ⟨diagU D x, hu⟩ v : KV D v) = loc D (locMod D (x : Fmod D)) v := rfl

/-- **IUT III, Prop 3.10 (ii), first display, for `M^⊛_MOD` of the datum (c)** in `∏_v K_v^×`: an
element is integral at every `v ∈ V` iff it is a root of unity (`LogLink.nonInterference_sect`). -/
theorem integral_iff_isOfFinOrder {P : Input D} (u : MD D P) :
    (∀ v, ‖(coord (MD D P) u v : KV D v)‖ ≤ 1) ↔ IsOfFinOrder u := by
  obtain ⟨u, hu⟩ := u
  obtain ⟨x, rfl⟩ := (mem_MD_iff_range u).1 hu
  constructor
  · intro h
    have hfin : ∀ w : FinitePlace (Fmod D), ‖embFin D w (x : Fmod D)‖ ≤ 1 := fun w => h (.inl w)
    have hinf : ∀ w : InfinitePlace (Fmod D),
        D.V.sectInf w (algebraMap (Fmod D) D.Kt (x : Fmod D)) ≤ 1 := fun w => by
      rw [sectInf_apply, ← norm_embArc]
      exact h (.inr w)
    obtain ⟨n, hn, hx⟩ := (nonInterference_sect D x.ne_zero).1 ⟨hfin, hinf⟩
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Subtype.ext ?_⟩
    change diagU D x ^ n = 1
    rw [← map_pow, show x ^ n = 1 from Units.ext (by rw [Units.val_pow_eq_pow_val, hx]; rfl),
      map_one]
  · intro h v
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    refine le_of_eq ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 ?_)
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← coord_pow, hpow, coord_one, Units.val_one,
      norm_one]

/-- A root of unity of `M^⊛_MOD` has norm `1` at every `v`, hence `β_v(ζ) = 0`. -/
theorem divM_eq_zero_of_isOfFinOrder {P : Input D} {u : MD D P} (h : IsOfFinOrder u) :
    divM (MD D P) u = 0 := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  refine Finsupp.ext fun v => ?_
  rw [divM_apply, Finsupp.zero_apply, nlog_eq_zero_iff]
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 ?_
  rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← coord_pow, hpow, coord_one, Units.val_one,
    norm_one]

/-- **The automorphism of an object of `F^⊛_MOD` given by a root of unity `ζ`**: Frobenius degree
`1`, `t ↦ ζ·t`. -/
def rootAut {P : Input D} (T : TorFrob (MD D P)) {u : MD D P} (h : IsOfFinOrder u) : T ≅ T where
  hom := ⟨1, fun t => u • t, fun f t => by
      change u • f • t = f ^ 1 • u • t
      rw [pow_one, smul_comm],
    fun t i => by
      change ((1 : ℕ) : ℝ) * T.τ t i ≤ T.τ (u • t) i
      rw [T.τ_smul, divM_eq_zero_of_isOfFinOrder h, zero_add, Nat.cast_one, one_mul]⟩
  inv := ⟨1, fun t => u⁻¹ • t, fun f t => by
      change u⁻¹ • f • t = f ^ 1 • u⁻¹ • t
      rw [pow_one, smul_comm],
    fun t i => by
      change ((1 : ℕ) : ℝ) * T.τ t i ≤ T.τ (u⁻¹ • t) i
      rw [T.τ_smul, divM_eq_zero_of_isOfFinOrder h.inv, zero_add, Nat.cast_one, one_mul]⟩
  hom_inv_id := TorFrob.hom_ext rfl (funext fun t => inv_smul_smul u t)
  inv_hom_id := TorFrob.hom_ext rfl (funext fun t => smul_inv_smul u t)

/-- **Theorem 3.11 (ii)(c), roots of unity act trivially on the Frobenioids of the datum (c)**
(this is not the `m`-compatibility of the "MOD" Kummer isomorphisms, which holds by construction):
an element `ζ` of `M^⊛_MOD` whose components are integral at all `v ∈ V` (the only
elements related to one another via the log-links, Prop 3.10 (ii)) is a root of unity, fixes the
trivialisations of every object of `F^⊛_MOD`, and fixes every local fractional ideal of every
object of `F^⊛_mod` (`ζ·J_v ⊆ J_v` and `ζ⁻¹·J_v ⊆ J_v`, i.e. `(1, ζ)` is an automorphism). -/
theorem thm311_ii_c_MOD_trivial {P : Input D} (u : MD D P)
    (hu : ∀ v, ‖(coord (MD D P) u v : KV D v)‖ ≤ 1) :
    IsOfFinOrder u ∧ divM (MD D P) u = 0 ∧
      (∀ (T : TorFrob (MD D P)) (t : T.T), T.τ (u • t) = T.τ t) ∧
      ∀ J : IdFrob (MD D P), J.Integral (MD D P) J 1 u ∧ J.Integral (MD D P) J 1 u⁻¹ := by
  have h := (integral_iff_isOfFinOrder u).1 hu
  have h0 := divM_eq_zero_of_isOfFinOrder h
  have hnorm : ∀ (w : MD D P), IsOfFinOrder w → ∀ v, ‖(coord (MD D P) w v : KV D v)‖ = 1 :=
    fun w hw v => (nlog_eq_zero_iff _).1 (by
      rw [← divM_apply, divM_eq_zero_of_isOfFinOrder hw, Finsupp.zero_apply])
  refine ⟨h, h0, fun T t => by rw [T.τ_smul, h0, zero_add], fun J => ⟨?_, ?_⟩⟩
  · rw [IdObj.integral_iff]
    intro i
    rw [hnorm u h i, one_mul, pow_one]
  · rw [IdObj.integral_iff]
    intro i
    rw [hnorm u⁻¹ h.inv i, one_mul, pow_one]

/-! ### The Kummer isomorphisms of `F^⊛_MOD`, `F^⊛_mod` at the vertices (by construction) -/

/-- Transport of `F^⊛_MOD` along an equality of subgroups. -/
def torCongr {K : VPl D → Type} [∀ v, NormedField (K v)] {M M' : Subgroup (almostUnits K)}
    (h : M = M') : TorFrob M ≌ TorFrob M' := by
  subst h
  exact CategoryTheory.Equivalence.refl

/-- Transport of `F^⊛_mod` along an equality of subgroups. -/
def idCongr {K : VPl D → Type} [∀ v, NormedField (K v)] {M M' : Subgroup (almostUnits K)}
    (h : M = M') : IdFrob M ≌ IdFrob M' := by
  subst h
  exact CategoryTheory.Equivalence.refl

/-- The transports commute with `F^⊛_mod ⥲ F^⊛_MOD` (by construction). -/
def congr_compat {K : VPl D → Type} [∀ v, NormedField (K v)] {M M' : Subgroup (almostUnits K)}
    (h : M = M') : (idCongr h).functor ⋙ toTor M' ≅ toTor M ⋙ (torCongr h).functor := by
  subst h
  exact Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm

variable (D) in
/-- **The Frobenius-like `M^⊛_MOD` of a vertex**, localised: the model's `F_mod^×` in `∏_v K_v^×`
(the same for every vertex, WP-K). -/
def MDfrob : Subgroup (almostUnits (KV D)) := (diagU D).range

/-- **The étale-like `M^⊛_MOD(†D^⊚)` of a vertex `A`**, read from WP-C2's `MMODk A.Dcirc`. -/
def MDv (A : HT D) : Subgroup (almostUnits (KV D)) :=
  (diagU D).range.copy (unitsOf (MMODk A.Dcirc)) (unitsOf_eq_range (MMODk_eq A.Dcirc))

/-- **The étale-like `M^⊛_MOD` of every vertex is the datum (c)** (from WP-K's `MMODk_vertex`). -/
theorem MDv_eq (A : HT D) (P : Input D) : MDv A = MD D P := by
  ext u
  change u ∈ unitsOf (MMODk A.Dcirc) ↔ u ∈ unitsOf (datum D P)
  rw [Kummer.MMODk_vertex A P]
  rfl

/-- The Frobenius-like `M^⊛_MOD` of every vertex is the datum (c) (`MMODk_eq`). -/
theorem MDfrob_eq (P : Input D) : MDfrob D = MD D P := by
  ext u
  exact (mem_MD_iff_range u).symm

variable (D) in
/-- **The Kummer isomorphism `(n,mF^⊛_MOD)_j ⥲ F^⊛_MOD(n,∘HT)_j`** of Theorem 3.11 (ii)(c) at the
vertex `(n, m)`: the transport along `MDfrob D = MD D (coricProc D n)`. By construction it does not
depend on `m` (the Frobenius-like `M^⊛_MOD` is the model's at every vertex) nor on `j`. -/
@[nolint unusedArguments]
def kumFMOD (n _m : ℤ) (j : Fin (lstar D)) : TorFrob (MDfrob D) ≌ FrobMOD D (coricProc D n) j :=
  torCongr (MDfrob_eq (coricProc D n))

variable (D) in
/-- **The Kummer isomorphism `(n,mF^⊛_mod)_j ⥲ F^⊛_mod(n,∘HT)_j`** (by construction, as
`kumFMOD`). -/
@[nolint unusedArguments]
def kumFmod (n _m : ℤ) (j : Fin (lstar D)) : IdFrob (MDfrob D) ≌ FrobMod D (coricProc D n) j :=
  idCongr (MDfrob_eq (coricProc D n))

/-- **Compatibility of the Kummer isomorphisms with the natural isomorphisms between the "MOD"- and
"mod"-subscripted versions** (Theorem 3.11 (ii)(c)), by construction. -/
def kumF_compat (n m : ℤ) (j : Fin (lstar D)) :
    (kumFmod D n m j).functor ⋙ (thm311_i_c D (coricProc D n) j).functor ≅
      toTor (MDfrob D) ⋙ (kumFMOD D n m j).functor :=
  congr_compat (MDfrob_eq (coricProc D n))

/-- The étale-like `M^⊛_MOD` of the vertex `ht D (n, m)` of the lattice is the datum (c) of the
raw output at `Prc(n,∘D⊢_T)`. -/
theorem MDv_ht (n m : ℤ) : MDv (ht D (n, m)) = MD D (coricProc D n) :=
  MDv_eq _ _

end Iut.Multiradial.ModFrob
