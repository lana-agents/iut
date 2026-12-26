/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.InfKappa
import Iut.Multiradial.Global.CycloRigid

/-!
# Kummer theory of κ-coric functions: cyclotomic rigidity (IUT I, Ex. 5.1 (v)) (WP-KAPPA)

**Paper.** IUT I, Example 5.1 (v) (`references/iut1.txt` l.7708–7752): `M^⊛_{∞κ}(†D^⊚)` is
constructed as a subset of `lim→_H H¹(H, μ^Θ_Ẑ(π₁(†D^⊚)))`, and Kummer theory embeds `†M^⊛_{∞κ}`
into `lim→_H H¹(H, μ_Ẑ(†M^⊛_{∞κ}))`.

> "In particular, it follows immediately, by considering divisors of zeroes and poles [cf. the
> definition of a "κ-coric function" given in Remark 3.1.7, (i)] associated to Kummer classes of
> rational functions as in [AbsTopIII], Proposition 1.6, (iii), from the elementary observation
> that, relative to the natural inclusion `Q ↪ Ẑ ⊗ Q`, `Q_{>0} ∩ Ẑ^× = {1}` that there exists a
> unique isomorphism of cyclotomes `μ^Θ_Ẑ(π₁(†D^⊚)) ≅ μ_Ẑ(†M^⊛_{∞κ})` [...] such that the
> resulting isomorphism between direct limits of cohomology modules as considered above induces
> an isomorphism `M^⊛_{∞κ}(†D^⊚) ≅ †M^⊛_{∞κ}`."

IUT III, Rem. 2.3.3 (`references/iut3.txt` l.4549–4568) explains the two halves of this argument:
"the portion of the indeterminacy under consideration that is constituted by `I^ord_{≥1}` is
avoided precisely [...] by applying the property `Q_{>0} ∩ Ẑ^× = {1}`", while the portion
"constituted by `I^ord_±` is avoided in the construction of [IUTchI], Example 5.1, (v), precisely
by applying the fact that the inverse of a nonconstant κ-coric rational function is never κ-coric
[cf. the discussion of [IUTchI], Remark 3.1.7, (i)]".

## What is proved here (generic; no named hypothesis)

Setting: `k` a field of characteristic `0` (for the genuine data, `k = F̄`), `K = k(x)`, `Ω` an
algebraically closed Galois extension of `K`, `Q` a topological group acting on `Ω` over `K`
through `pr` with open image, `Ẑ(1) = lim μ_n(Ω)` and `κ = kummerQ : K^× → H¹(Q, Ẑ(1))`
(WP-C2/C4, `Global/KummerMod.lean`, `Global/CycloRigid.lean`).

* `exists_zpow_of_map_kummerQ`: if `χ_*κ(f) = κ(g)` for a continuous `Q`-equivariant
  automorphism `χ` of `Ẑ(1)` and a homomorphism `w : K^× → ℤ` with `w(f) ≥ 1`, then `χ` is
  `z ↦ z^k` at every level for some `k ∈ ℤ` with `w(g) = k · w(f)`. This is the "`λ · w(f) = w(g)`
  in `Ẑ`, hence `λ ∈ Q`" step. It is WP-C5's computation (`eq_of_map_kummerQ_mem_of_pos`) without
  the sign hypothesis `w(g) ≥ 0`.
* `eq_one_or_neg_one_of_zpow`: such a `k` is `±1` (`Ẑ^× ∩ Q = {±1}`).
* **`eq_of_map_kummerQ_kappa`** (the rigidity of Ex. 5.1 (v) for κ-coric functions): if `f` is a
  nonconstant κ-coric function, `g` is κ-coric and `χ_*κ(f) = κ(g)`, then `χ = id`. At two distinct
  zeroes `b ≠ c` of `f`, `ord_b g = k · ord_b f` and `ord_c g = k · ord_c f` with `k = ±1`. If
  `k = -1`, then `g` has two distinct poles, which a κ-coric function cannot have: this is the
  paper's "the inverse of a nonconstant κ-coric rational function is never κ-coric". So `k = 1`
  and `χ = id`.
* **`rigidIso_unique_kappa`**: for any cyclotome `Λ` and any `S ⊆ H¹(Q, Λ)`, there is at most one
  isomorphism `ψ : Λ ≅ Ẑ(1)` with `ψ_*(S) = κ(M^κ)`, provided `M^κ` contains a nonconstant element
  (for the genuine data, `f_sol`, `Kappa/Genuine.lean`).

## Deviations from the paper (stated precisely)

* The Kummer classes are those of the κ-coric elements of `K^× = k(x)^×` in `H¹(Q, Ẑ(1))` for one
  group `Q`. The paper uses `M^⊛_{∞κ}` and the direct limit over the open subgroups `H` of
  `π₁^{κ-sol}`. `M^κ ⊆ M^{∞κ}` (`IsKappaCoric.isInfKappaCoric`, `Kappa/InfKappa.lean`), and the
  argument is the paper's, but the uniqueness is stated for the subset `κ(M^κ)`.
* The cyclotome `Λ` and the subset `S` are arbitrary. The group-theoretic `μ^Θ_Ẑ(π₁(†D^⊚))` and
  `M^⊛_{∞κ}(†D^⊚)` of [AbsTopIII] Thm 1.9 are not constructed for the genuine `π₁(†D^⊚)`
  (see `Global/CycloRigid.lean`). The *existence* of the isomorphism ([AbsTopIII] Thm 1.9 (b),
  (d)) is not assumed.
-/

noncomputable section

open KummerTheory Polynomial

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Kappa

open Global Global.CycloRigid

/-! ### `χ_*κ(f) = κ(g)` forces `χ = z^k` with `w(g) = k w(f)` -/

section Abstract

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {pr : Q →* (Ω ≃ₐ[K] Ω)} [IsGalois K Ω] [IsAlgClosed Ω] [CharZero K]

/-- **`χ_*κ(f) = κ(g)` and `w(f) ≥ 1` give `χ = z^k` with `w(g) = k · w(f)`** ("`λ · w(f) = w(g)`
in `Ẑ`, hence `λ ∈ Q`"; IUT I, Ex. 5.1 (v)). WP-C5's computation in
`eq_of_map_kummerQ_mem_of_pos`, without the sign condition on `w(g)`. Proved. -/
theorem exists_zpow_of_map_kummerQ (hpr : Continuous pr)
    (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[K] Ω))) (w : Kˣ →* Multiplicative ℤ) {f : Kˣ}
    (hf : 1 ≤ Multiplicative.toAdd (w f)) (χ : ZHatOne K Ω ≃* ZHatOne K Ω)
    (hχc : Continuous χ) (hχ : ∀ q z, χ (pr q • z) = pr q • χ z) {g : Kˣ}
    (hg : coefMap pr χ.toMonoidHom hχc hχ (kummerQ hpr f) = kummerQ hpr g) :
    ∃ k : ℤ, Multiplicative.toAdd (w g) = k * Multiplicative.toAdd (w f) ∧
      ∀ i : KummerIndex K, ∀ z, ZHatOne.proj i (χ z) = ZHatOne.proj i z ^ k := by
  obtain ⟨d, hd0, hd⟩ := exists_pow_eq_pow_of_fixed hopen (pr := pr)
  have hlev : ∀ n : ℕ, ∀ hn : n ≠ 0, ∃ l : ℤ,
      (∀ z, ZHatOne.proj (kIdx (K := K) (n * d) (Nat.mul_ne_zero hn hd0.ne')) (χ z) =
        ZHatOne.proj (kIdx (n * d) (Nat.mul_ne_zero hn hd0.ne')) z ^ l) ∧
      (n : ℤ) ∣ l * Multiplicative.toAdd (w f) - Multiplicative.toAdd (w g) := by
    intro n hn
    let j : KummerIndex K := kIdx (n * d) (Nat.mul_ne_zero hn hd0.ne')
    obtain ⟨l, hl⟩ := exists_proj_map_eq_zpow χ.toMonoidHom j
    obtain ⟨β, hβ, hβn⟩ := exists_fixed_root hpr χ.toMonoidHom hχc hχ hg j l hl
    obtain ⟨b, hb⟩ := hd j.n _ β hβ hβn
    refine ⟨l, hl, Multiplicative.toAdd (w b), ?_⟩
    have hw := congrArg (fun x => Multiplicative.toAdd (w x)) hb
    simp only [map_pow, _root_.map_div, map_zpow, toAdd_pow, toAdd_div, toAdd_zpow] at hw
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd0.ne'
    apply mul_left_cancel₀ hd'
    change (d : ℤ) • (l • Multiplicative.toAdd (w f) - Multiplicative.toAdd (w g)) =
      ((n * d : ℕ) : ℤ) • Multiplicative.toAdd (w b) at hw
    simp only [smul_eq_mul] at hw
    push_cast at hw
    rw [hw]
    ring
  set e : ℤ := Multiplicative.toAdd (w f) with he
  set m : ℤ := Multiplicative.toAdd (w g) with hm
  have he0 : e.toNat ≠ 0 := by omega
  have hecast : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg (by omega)
  obtain ⟨k, hk⟩ : e ∣ m := by
    obtain ⟨l, -, hl⟩ := hlev e.toNat he0
    rw [hecast] at hl
    have := dvd_sub (dvd_mul_left e l) hl
    rwa [sub_sub_cancel] at this
  refine ⟨k, by rw [hk]; ring, fun i z => ?_⟩
  have hn : i.n * e.toNat ≠ 0 := Nat.mul_ne_zero i.n_ne_zero he0
  obtain ⟨l, hl, hdiv⟩ := hlev (i.n * e.toNat) hn
  let j : KummerIndex K := kIdx (i.n * e.toNat * d) (Nat.mul_ne_zero hn hd0.ne')
  have hij : i ≤ j := Dvd.intro (e.toNat * d) (by change _ = i.n * e.toNat * d; ring)
  have hdiv' : (i.n : ℤ) ∣ l - k := by
    rw [hk, Nat.cast_mul, hecast, show l * e - e * k = e * (l - k) by ring,
      mul_comm (i.n : ℤ) e] at hdiv
    exact (mul_dvd_mul_iff_left (show e ≠ 0 by omega)).1 hdiv
  have e1 := ZHatOne.transition_proj hij (χ z)
  rw [← e1, hl, map_zpow, ZHatOne.transition_proj hij z]
  exact zpow_eq_zpow_of_dvd (Mu.ext (by rw [map_pow, Mu.val_pow_n, map_one])) hdiv'

/-- **A level-wise power map that is an automorphism of `Ẑ(1)` has exponent `±1`**
(`Ẑ^× ∩ Q = {±1}`): for `k ≥ 0` this is WP-C4's `eq_one_of_proj_map_eq_zpow`; for `k < 0`, apply
it to `χ` followed by inversion. Proved. -/
theorem eq_one_or_neg_one_of_zpow (χ : ZHatOne K Ω ≃* ZHatOne K Ω) {k : ℤ}
    (h : ∀ i : KummerIndex K, ∀ z, ZHatOne.proj i (χ z) = ZHatOne.proj i z ^ k) :
    k = 1 ∨ k = -1 := by
  rcases le_or_gt 0 k with hk | hk
  · exact Or.inl (eq_one_of_proj_map_eq_zpow χ hk h)
  · right
    let ψ : ZHatOne K Ω ≃* ZHatOne K Ω := χ.trans (MulEquiv.inv _)
    have hψ : ∀ i : KummerIndex K, ∀ z, ZHatOne.proj i (ψ z) = ZHatOne.proj i z ^ (-k) := by
      intro i z
      change ZHatOne.proj i (χ z)⁻¹ = _
      rw [map_inv, h, zpow_neg]
    have := eq_one_of_proj_map_eq_zpow ψ (by omega) hψ
    omega

/-- `χ` cannot be both `z ↦ z` and `z ↦ z⁻¹` level-wise (`μ_3 ≠ 1`). Proved. -/
theorem not_zpow_one_and_neg_one (χ : ZHatOne K Ω ≃* ZHatOne K Ω)
    (h1 : ∀ i : KummerIndex K, ∀ z, ZHatOne.proj i (χ z) = ZHatOne.proj i z ^ (1 : ℤ))
    (h2 : ∀ i : KummerIndex K, ∀ z, ZHatOne.proj i (χ z) = ZHatOne.proj i z ^ (-1 : ℤ)) :
    False := by
  have h3 : ∀ i : KummerIndex K, ∀ z,
      ZHatOne.proj i (MulEquiv.refl (ZHatOne K Ω) z) = ZHatOne.proj i z ^ (3 : ℤ) := by
    intro i z
    have e := (h1 i z).symm.trans (h2 i z)
    rw [zpow_one] at e
    have hsq : ZHatOne.proj i z ^ (2 : ℤ) = 1 := by
      rw [show (2 : ℤ) = 1 + 1 by norm_num, zpow_add, zpow_one]
      nth_rewrite 2 [e]
      rw [zpow_neg_one, mul_inv_cancel]
    rw [MulEquiv.refl_apply, show (3 : ℤ) = 1 + 2 by norm_num, zpow_add, hsq, mul_one, zpow_one]
  have := eq_one_of_proj_map_eq_zpow (MulEquiv.refl (ZHatOne K Ω)) (by norm_num) h3
  norm_num at this

/-- A level-wise identity is the identity. -/
lemma eq_of_zpow_one (χ : ZHatOne K Ω ≃* ZHatOne K Ω)
    (h : ∀ i : KummerIndex K, ∀ z, ZHatOne.proj i (χ z) = ZHatOne.proj i z ^ (1 : ℤ)) (z) :
    χ z = z :=
  Subtype.ext (funext fun i => (h i z).trans (by rw [zpow_one]; rfl))

end Abstract

/-! ### The orders of a rational function as homomorphisms -/

section Ord

variable {k : Type} [Field k]

/-- **`ord_b : k(x)^× → ℤ`** (`ordAt b`, multiplicatively). -/
def ordHom (b : k) : (RatFunc k)ˣ →* Multiplicative ℤ where
  toFun f := Multiplicative.ofAdd (ordAt b (f : RatFunc k))
  map_one' := by simp [ordAt_one]
  map_mul' f g := by
    rw [Units.val_mul, ordAt_mul b f.ne_zero g.ne_zero, ofAdd_add]

@[simp] lemma toAdd_ordHom (b : k) (f : (RatFunc k)ˣ) :
    Multiplicative.toAdd (ordHom b f) = ordAt b (f : RatFunc k) := rfl

end Ord

/-! ### Cyclotomic rigidity for κ-coric functions -/

section Kappa

variable {k : Type} [Field k] [CharZero k] {g₀ : k[X]}
  {Ω : Type} [Field Ω] [Algebra (RatFunc k) Ω]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {pr : Q →* (Ω ≃ₐ[RatFunc k] Ω)} [IsGalois (RatFunc k) Ω] [IsAlgClosed Ω]

/-- **Cyclotomic rigidity for κ-coric functions (IUT I, Ex. 5.1 (v); IUT III, Rem. 2.3.3).** Let
`χ` be a continuous `Q`-equivariant automorphism of `Ẑ(1)`, `f` a nonconstant κ-coric function and
`g` a κ-coric function with `χ_*κ(f) = κ(g)`. Then `χ = id`. Proved (see the module docstring for
the two steps `Q_{>0} ∩ Ẑ^× = {1}` and "the inverse of a nonconstant κ-coric function is never
κ-coric"). -/
theorem eq_of_map_kummerQ_kappa (hpr : Continuous pr)
    (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[RatFunc k] Ω))) {f g : (RatFunc k)ˣ}
    (hf : IsKappaCoric g₀ (f : RatFunc k)) (hfc : (f : RatFunc k) ∉ Set.range RatFunc.C)
    (hg : IsKappaCoric g₀ (g : RatFunc k))
    (χ : ZHatOne (RatFunc k) Ω ≃* ZHatOne (RatFunc k) Ω) (hχc : Continuous χ)
    (hχ : ∀ q z, χ (pr q • z) = pr q • χ z)
    (h : coefMap pr χ.toMonoidHom hχc hχ (kummerQ hpr f) = kummerQ hpr g) : ∀ z, χ z = z := by
  -- two distinct finite zeroes `b ≠ c` of `f` (the cusp `∞` is not a zero)
  obtain ⟨-, P, P', hPP', hP, hP'⟩ := hf.poles hfc
  obtain ⟨b, rfl⟩ : ∃ b, P = some b := by
    cases P with
    | none => simp [hf.avoid_inf] at hP
    | some b => exact ⟨b, rfl⟩
  obtain ⟨c, rfl⟩ : ∃ c, P' = some c := by
    cases P' with
    | none => simp [hf.avoid_inf] at hP'
    | some c => exact ⟨c, rfl⟩
  simp only [ord_some] at hP hP'
  have hbc : b ≠ c := fun e => hPP' (by rw [e])
  obtain ⟨kb, hkb, hχb⟩ := exists_zpow_of_map_kummerQ hpr hopen (ordHom b)
    (by rw [toAdd_ordHom]; omega) χ hχc hχ h
  obtain ⟨kc, hkc, hχc'⟩ := exists_zpow_of_map_kummerQ hpr hopen (ordHom c)
    (by rw [toAdd_ordHom]; omega) χ hχc hχ h
  simp only [toAdd_ordHom] at hkb hkc
  rcases eq_one_or_neg_one_of_zpow χ hχb with rfl | rfl
  · exact eq_of_zpow_one χ hχb
  · rcases eq_one_or_neg_one_of_zpow χ hχc' with rfl | rfl
    · exact (not_zpow_one_and_neg_one χ hχc' hχb).elim
    · -- `g` has poles at `b` and `c`
      have hgb : ord (some b) (g : RatFunc k) < 0 := by simp only [ord_some]; rw [hkb]; omega
      have hgc : ord (some c) (g : RatFunc k) < 0 := by simp only [ord_some]; rw [hkc]; omega
      have hgnc : (g : RatFunc k) ∉ Set.range RatFunc.C := fun hc => by
        have := IsKappaCoric.ord_eq_zero_of_mem_range hg.ne_zero hc (some b)
        omega
      obtain ⟨⟨R, -, hR⟩, -⟩ := hg.poles hgnc
      exact absurd ((hR _ hgb).trans (hR _ hgc).symm) (by simpa using hbc)

/-- `ψ_*` composed with `χ = ψ₂ ∘ ψ₁⁻¹` (as in WP-C4's `rigidIso_unique`). -/
lemma coefMap_cycloMap {Λ : Type} [CommGroup Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
    [MulDistribMulAction Q Λ] (ψ₁ ψ₂ : Λ ≃ₜ* ZHatOne (RatFunc k) Ω)
    (h₁ : ∀ q x, ψ₁ (q • x) = pr q • ψ₁ x) (h₂ : ∀ q x, ψ₂ (q • x) = pr q • ψ₂ x)
    (hχc : Continuous (ψ₁.toMulEquiv.symm.trans ψ₂.toMulEquiv))
    (hχ : ∀ q z, (ψ₁.toMulEquiv.symm.trans ψ₂.toMulEquiv) (pr q • z) =
      pr q • (ψ₁.toMulEquiv.symm.trans ψ₂.toMulEquiv) z) (s : ContH1 Q Λ) :
    coefMap pr (ψ₁.toMulEquiv.symm.trans ψ₂.toMulEquiv).toMonoidHom hχc hχ
      (cycloMap (pr := pr) ψ₁.toMulEquiv.toMonoidHom ψ₁.continuous h₁ s) =
      cycloMap (pr := pr) ψ₂.toMulEquiv.toMonoidHom ψ₂.continuous h₂ s := by
  induction s using ContH1.induction_on with
  | h c =>
    simp only [coefMap, cycloMap, ContH1.map_mk]
    congr 1
    apply Subtype.ext
    funext q
    change ψ₂ (ψ₁.symm (ψ₁ (c q))) = ψ₂ (c q)
    rw [ContinuousMulEquiv.symm_apply_apply]

/-- **Uniqueness of the isomorphism of cyclotomes for κ-coric Kummer classes (IUT I, Ex. 5.1 (v):
"there exists a unique isomorphism of cyclotomes [...] such that the resulting isomorphism [...]
induces an isomorphism `M^⊛_{∞κ}(†D^⊚) ≅ †M^⊛_{∞κ}`").** For any cyclotome `Λ` with a
`Q`-action and any `S ⊆ H¹(Q, Λ)`, if `M^κ` (the κ-coric units of `k(x)`) contains a nonconstant
element, then two continuous `Q`-equivariant isomorphisms `ψ₁, ψ₂ : Λ ≅ Ẑ(1)` with
`κ(M^κ) ⊆ ψ₁_*(S)` and `ψ₂_*(S) ⊆ κ(M^κ)` are equal. Proved (from `eq_of_map_kummerQ_kappa`; see
the module docstring for the deviation `M^κ` vs `M^{∞κ}`). -/
theorem rigidIso_unique_kappa (hpr : Continuous pr)
    (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[RatFunc k] Ω)))
    (hex : ∃ f : (RatFunc k)ˣ, IsKappaCoric g₀ (f : RatFunc k) ∧
      (f : RatFunc k) ∉ Set.range RatFunc.C)
    {Λ : Type} [CommGroup Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
    [MulDistribMulAction Q Λ] (ψ₁ ψ₂ : Λ ≃ₜ* ZHatOne (RatFunc k) Ω)
    (h₁ : ∀ q x, ψ₁ (q • x) = pr q • ψ₁ x) (h₂ : ∀ q x, ψ₂ (q • x) = pr q • ψ₂ x)
    (S : Set (ContH1 Q Λ))
    (hS₁ : kummerQ hpr '' {f | IsKappaCoric g₀ (f : RatFunc k)} ⊆
      cycloMap (pr := pr) ψ₁.toMulEquiv.toMonoidHom ψ₁.continuous h₁ '' S)
    (hS₂ : cycloMap (pr := pr) ψ₂.toMulEquiv.toMonoidHom ψ₂.continuous h₂ '' S ⊆
      kummerQ hpr '' {f | IsKappaCoric g₀ (f : RatFunc k)}) :
    ψ₁ = ψ₂ := by
  obtain ⟨f, hf, hfc⟩ := hex
  let χ : ZHatOne (RatFunc k) Ω ≃* ZHatOne (RatFunc k) Ω :=
    ψ₁.toMulEquiv.symm.trans ψ₂.toMulEquiv
  have hχc : Continuous χ := ψ₂.continuous.comp ψ₁.symm.continuous
  have hχ : ∀ q z, χ (pr q • z) = pr q • χ z := fun q z => by
    change ψ₂ (ψ₁.symm (pr q • z)) = pr q • ψ₂ (ψ₁.symm z)
    rw [← h₂]
    congr 1
    apply ψ₁.injective
    rw [h₁, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
  obtain ⟨s, hs, hsf⟩ := hS₁ ⟨f, hf, rfl⟩
  have hcomp := coefMap_cycloMap ψ₁ ψ₂ h₁ h₂ hχc hχ s
  obtain ⟨g, hg, hgs⟩ := hS₂ ⟨s, hs, rfl⟩
  rw [← hcomp, hsf] at hgs
  have hid := eq_of_map_kummerQ_kappa hpr hopen hf hfc hg χ hχc hχ hgs.symm
  refine ContinuousMulEquiv.ext fun x => ?_
  have := hid (ψ₁ x)
  change ψ₂ (ψ₁.symm (ψ₁ x)) = ψ₁ x at this
  rw [ContinuousMulEquiv.symm_apply_apply] at this
  exact this.symm

end Kappa

end Iut.Multiradial.Kappa
