/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Global.KummerMod
import Iut.Reconstruction.Thm19.RestrictCongr

/-!
# Cyclotomic rigidity for the global data (c): uniqueness of the isomorphism of cyclotomes, and
the coefficient leg derived from it (MR30 WP-C4)

**Paper.** IUT I, Example 5.1 (v) (`references/iut1.txt` l.7664–7790). Kummer theory gives an
injection of `†M^⊛` into `lim→_H H¹(H, μ_Ẑ(†M^⊛))`, while `M^⊛(†D^⊚)` is constructed as a subset of
`lim→_H H¹(H, μ^Θ_Ẑ(π₁(†D^⊚)))`. Then "it follows immediately, by considering divisors of zeroes
and poles [...] associated to Kummer classes of rational functions [...], from the elementary
observation that, relative to the natural inclusion `Q ↪ Ẑ ⊗ Q`, `Q_{>0} ∩ Ẑ^× = {1}` that there
exists a unique isomorphism of cyclotomes `μ^Θ_Ẑ(π₁(†D^⊚)) ≅ μ_Ẑ(†M^⊛_{∞κ})` [...]". In the same
way, for `F^×` (rather than the rational functions): "there exists a unique isomorphism of
cyclotomes `μ^Θ_Ẑ(π₁(†D^⊚)) ≅ μ_Ẑ(†M^⊛)` such that the resulting isomorphism between direct limits
of cohomology modules induces isomorphisms `M^⊛(†D^⊚) ≅ †M^⊛`, [...] `M^⊛_mod(†D^⊚) ≅ †M^⊛_mod`
[...]
in a fashion that is compatible with the integral submonoids `O^▷_p`".

The `Q_{>0} ∩ Ẑ^× = {1}` argument is the paper's, for `∞κ` (rational functions, divisors). For the
`F^×` / `O^▷_p` isomorphism the paper cites [AbsTopIII], Theorem 1.9 (d), which also gives the
*existence* (with (b)). The uniqueness proved here is an adaptation of the paper's argument to
`K^×` with one valuation, not a quotation. This file proves it, and uses it to remove the
by-construction choice left by WP-C3 (PR #59).

**What WP-C3 left.** In WP-C3 (`Global/AutStar.lean`, PR #59) the transport along an
isomorphism `a` of `D^⊚`s acts on `H¹(Aut(Π), Ẑ(1))` through the automorphism `(Aut(σ_a), σ_a·)` of
the
pair `Aut(Π) ↷ Ẑ(1)`. Its coefficient leg `σ_a·` on the model `Ẑ(1)` is a *choice*. Every
`z ↦ (σ_a · z)^λ` with `λ ∈ Ẑ^×` is an equally semilinear leg, and that `Ẑ^×` indeterminacy is
what cyclotomic rigidity removes.

**What is proved here.** All statements are generic. `K` is a field of characteristic `0`, `Ω` an
algebraic closure, `Q` a topological group and `pr : Q → Gal(Ω/K)` a continuous homomorphism with
open image. `Ẑ(1) = lim μ_n(Ω)` carries the action of `Q` through `pr` (`Coef pr`,
`Global/KummerMod.lean`), and `κ = kummerQ : K^× → H¹(Q, Ẑ(1))` is the inflated Kummer map. There
is also a homomorphism `w : K^× → ℤ` (a discrete valuation) with an element `f` such that
`w(f) = 1`, and `O^▷ = {a : w(a) ≥ 0}` (`intUnits w`).

1. **Rigidity (`eq_of_map_kummerQ_mem`).** Let `χ` be a continuous, `Q`-equivariant
   automorphism of `Ẑ(1)`. If the induced map `χ_*` on `H¹(Q, Ẑ(1))` sends `κ(f)` into `κ(O^▷)`,
   then
   `χ = id`. This is the "`Q_{>0} ∩ Ẑ^× = {1}`" step, proved level by level:
   * on `μ_n`, `χ` is `ζ ↦ ζ^{λ_n}` (`exists_proj_map_eq_zpow`: `μ_n(Ω)` is cyclic, and `χ`
     preserves
     `ker(Ẑ(1) → μ_n)`, the `n`-th powers);
   * from `χ_*κ(f) = κ(g)`, the element `f^{λ_n}/g` has an `n`-th root fixed by `pr(Q)`
     (`exists_fixed_root`, a cocycle computation);
   * that root lies in the fixed field `L` of `pr(Q)`, which is finite over `K`. Taking norms
     gives `(f^{λ_n}/g)^d ∈ K^{×n}` with `d = [L : K]` (`exists_pow_eq_pow_of_fixed`), so
     `n ∣ d(λ_n − w(g))`;
   * at level `nd` this gives `λ_{nd} ≡ w(g) (mod n)`, hence `χ(z) = z^{w(g)}` for all `z`.
     Bijectivity of `χ` and `w(g) ≥ 0` force `w(g) = 1`, using a primitive `N`-th root of unity
     for some `N ≥ 2`. This is the step "`Ẑ^× ∩ Q_{>0} = {1}`".
   **Variant with `w(f) ≥ 1` (`eq_of_map_kummerQ_mem_of_pos`, WP-C5).** The same computation
   gives `n ∣ λ_{nd} w(f) − w(g)` for all `n`, i.e. "`λ · w(f) = w(g)` in `Ẑ`". At `n = w(f)` this
   gives `w(f) ∣ w(g)`, and at the levels `n w(f) d` it gives `χ(z) = z^k` with `k = w(g)/w(f) ≥ 0`
   ("`λ ∈ Q_{≥0} ∩ Ẑ^×`"). Bijectivity forces `k = 1` (`eq_one_of_proj_map_eq_zpow`), so `χ = id`
   and `w(g) = w(f)`. `eq_of_map_kummerQ_mem` is the case `w(f) = 1`.
2. **Uniqueness of the isomorphism of cyclotomes (`rigidIso_unique`).** For *any* topological
   `Q`-module `Λ` (e.g. a group-theoretic cyclotome `μ^Θ_Ẑ`) and any subset `S ⊆ H¹(Q, Λ)` (e.g. the
   group-theoretically reconstructed Kummer classes), there is at most one `Q`-equivariant
   isomorphism `ψ : Λ ≅ Ẑ(1)` with `ψ_*(S) = κ(O^▷)`.
3. **The coefficient leg is determined by Kummer theory (`legs_unique`, `compatibleLegs_conj`).**
   Let `τ` be an automorphism of `Q`. A *leg over `τ`* is a `τ`-semilinear automorphism `ψ` of
   `Ẑ(1)`, i.e. `ψ(pr(q) z) = pr(τ q) ψ(z)` (`Leg τ`). It induces the automorphism `legMap τ ψ` of
   `H¹(Q, Ẑ(1))` (on cocycles, `c ↦ ψ ∘ c ∘ τ⁻¹`). A leg is **Kummer-compatible** if `legMap τ ψ`
   maps `κ(O^▷)` onto itself (`IsKummerCompatible`); this is the compatibility of IUT I Ex 5.1 (v)
   quoted above. There is **at most one** Kummer-compatible leg over any `τ` (`legs_unique`, from
   1).
   For `τ = conj γ` an inner automorphism, the action `z ↦ pr(γ) z` is one
   (`smulLeg_isKummerCompatible`, because inner automorphisms act trivially on `H¹`,
   `ContH1.conjSMul_eq`). Hence the set of Kummer-compatible legs over `conj γ` is exactly
   `{pr(γ)·}` (`compatibleLegs_conj`): WP-C3's leg is the only leg that Kummer theory allows.
4. **Transport with the derived leg (`legMap_eq_of_isKummerCompatible`).** For *every*
   Kummer-compatible leg `ψ` over an inner `τ = conj γ`, the induced map on `H¹(Q, Ẑ(1))` is the
   identity. The leg is no longer an input: any leg that satisfies the rigidity condition gives the
   same transport.

**What each construction depends on** (honesty requirement (1)).
* `Leg τ`, `legMap`, `IsKummerCompatible`, `compatibleLegs`: the group `Q`, the action of `Q` on
  `Ẑ(1)` through `pr`, the Kummer map `κ` (through `pr`) and the valuation `w`. Nothing else.
* All theorems use only the hypotheses stated: characteristic `0`, `Ω` algebraically closed, `pr`
  continuous with **open image**, `w` with an element of valuation `1` (or `≥ 1` for the
  variants). **No named Phase I hypothesis and no new debt.**
* `zHatOneTransfer`, `transferAut`: only the two fields `K`, `L` (characteristic `0`) and `Ω`;
  reindexing, by definition. `resQ`: `pr` and the subgroup `H`.

**What holds by definition and what is proved** (honesty requirement (2)).
* *By definition:* `legMap τ ψ` is `ContH1.map` along `(τ⁻¹, ψ)`. That `smulLeg γ` is a leg over
  `conj γ` is a one-line computation (`pr` is a homomorphism).
* *Proved:* the rigidity statement 1 and its consequences 2 and 3. `legMap_conj_smulLeg` (the
  induced map of `(conj γ, pr(γ)·)` is `ContH1.conjSMul γ`) is proved by unfolding, and
  `ContH1.conjSMul_eq` (WP-C2) is the input that makes it the identity.
* The invariance of item 4 holds for **every** inner `τ`. As in WP-C3, its content is that inner
  automorphisms act trivially on `H¹`. What is new is that the leg is no longer chosen: by 3 it is
  the unique leg compatible with Kummer theory.

**Deviations from the paper.** IUT I, Ex 5.1 (v) uses the direct limits `lim→_H H¹(H, −)` over the
open subgroups `H`, and compatibility at all `O^▷_p`. Here only `H¹(Q, −)` of the group itself is
used, and only one prime (one valuation `w`). Using one prime is a weaker hypothesis. Using
`H¹(Q, −)` instead of the limit is a *stronger* hypothesis (a statement about the single group
`Q`). Two pieces of the limit form are proved (WP-C5):
* *with the Kummer subset `κ(O^▷_K)` restricted to an open `H`* (`eq_of_map_resQ_kummerQ`;
  `resQ_kummerQ`: the Kummer map of `H` is the restriction of that of `Q`), for any subgroup `H`
  whose image under `pr` is open. A specialisation of `eq_of_map_kummerQ_mem_of_pos`;
* *with the Kummer classes of a field `L`* (the paper's subset consists of the classes of `F̄^×`,
  i.e. of elements of the fixed fields `L` of open subgroups): `eq_of_map_kummerQ_ext`. A group `H`
  acts on `Ω` over `L` (`prL : H → Gal(Ω/L)`, continuous, open image) and on `Ẑ(1)` through
  `ι : H → Q`. `χ` is read on `Ẑ(1)_L` by the canonical identification `zHatOneTransfer`
  (`Ẑ(1)_K = Ẑ(1)_L = lim_n μ_n(Ω)`, characteristic `0`, by definition). `w : L^× → ℤ` is
  arbitrary with `w(f) ≥ 1` (over `L`, an element of `K` need not have valuation `1`). **Not
  done:** the instance `L = ` fixed field of `pr(H)` for an open `H ≤ Q`, which needs
  `pr|_H : H → Gal(Ω/L)` continuous with open image (`IntermediateField.fixingSubgroupEquiv` as
  a homeomorphism for the Krull topologies; not in Mathlib). So the statement for the paper's
  direct limit is not formalised as one theorem.

**What is not done** (no claim is made for these).
* **The cyclotome is not reconstructed group-theoretically from `Π = π₁(C̲_K)`.** The coefficients
  are still the model `Ẑ(1) = lim μ_n(F̄)`, with `Q` acting through `pr` (at the Phase I instance,
  `prStar` of WP-C3: model data through Phase I). The group-theoretic cyclotome
  `μ^Θ_Ẑ(Π) = M_X = Hom(H²(Δ_X, Ẑ), Ẑ)` of [AbsTopIII] Thm 1.9 (b) / Prop 1.4 (ii) exists in the
  repository
  only in Galois models of curves (`Reconstruction/Thm19/CycloIso.lean`, `CycloBridge.lean`:
  `cycloIso Φ`). Applying it to the genuine `π₁(C̲_K)` needs `Δ_X` and the cuspidal inertia
  reconstructed from `Π`, which is not done. Item 2 is stated for an arbitrary `Λ`, so it applies
  verbatim once such a `Λ` (and its Kummer subset `S`) exists. *Existence* of the rigidity
  isomorphism for that `Λ` is [AbsTopIII] Thm 1.9 (b), (d) (published). It is **not** assumed here
  (no consumer yet), so no §3.1 row is added.
* **The Kummer subset is the model's.** `κ(O^▷)` is the image of `kummerZHat` inflated along `pr`.
  Its group-theoretic characterisation ([AbsTopIII] Thm 1.9 (d), (e)) is not formalised.
* **The Phase I instance at `Q = Aut(π₁(C̲_K))`, `pr = prStar`** (WP-C3, PR #59) is in
  `Global/CycloRigidStar.lean` (WP-C5): over `conj σ_a` the Kummer-compatible legs are exactly
  `{σ_a·}` (`compatibleLegsStar`, `compatibleLegsAllStar`), and `kumFmodStar_transport` is restated
  with the derived leg (`kumFmodStar_legMap`).
-/

noncomputable section

open KummerTheory groupCohomology

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Global

namespace CycloRigid

/-! ### Number fields: the normalised valuation at a prime -/

section NumberField

open IsDedekindDomain NumberField

variable {K : Type} [Field K] [NumberField K]

/-- **The normalised valuation `w_v : K^× → ℤ` at a prime `v` of `𝓞_K`**, with `w_v(π) = 1` for a
uniformiser `π`. Mathlib's `v.valuation K` takes the value `exp(-1)` at a uniformiser, and `w_v`
is the inverse of its value on units. Hence `intUnits (primeVal v)`, the units `a` with
`w_v(a) ≥ 0`, are the units with `v(a) ≤ 1`: the units of `K` that lie in `O_v`. -/
def primeVal (v : HeightOneSpectrum (𝓞 K)) : Kˣ →* Multiplicative ℤ :=
  (WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map (v.valuation K).toMonoidWithZeroHom.toMonoidHom))⁻¹

/-- **A uniformiser has normalised valuation `1`** (`valuation_exists_uniformizer`). -/
theorem exists_primeVal_eq_one (v : HeightOneSpectrum (𝓞 K)) :
    ∃ f : Kˣ, primeVal v f = Multiplicative.ofAdd 1 := by
  obtain ⟨π, hπ⟩ := HeightOneSpectrum.valuation_exists_uniformizer K v
  have h0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.coe_ne_zero hπ.symm
  refine ⟨Units.mk0 π h0, ?_⟩
  have e : ((WithZero.unitsWithZeroEquiv
      (Units.map (v.valuation K).toMonoidWithZeroHom.toMonoidHom (Units.mk0 π h0)) :
        Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
        ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ)) := by
    rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val]
    exact hπ
  have e2 := WithZero.coe_injective e
  simp only [primeVal, MonoidHom.inv_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  rw [e2]
  rfl

/-- **A number field has a prime**: `𝓞_K` is not a field, so a maximal ideal is nonzero. -/
theorem nonempty_heightOneSpectrum : Nonempty (HeightOneSpectrum (𝓞 K)) := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (𝓞 K)
  exact ⟨⟨M, hM.isPrime,
    Ring.ne_bot_of_isMaximal_of_not_isField hM (NumberField.RingOfIntegers.not_isField K)⟩⟩

end NumberField

/-! ### Endomorphisms of `Ẑ(1)` act on `μ_n` as powers -/

section Levels

variable {K Ω : Type*} [Field K] [Field Ω]

instance (n : ℕ) [NeZero n] : IsCyclic (Mu n Ω) := inferInstanceAs (IsCyclic (rootsOfUnity n Ω))

/-- **An endomorphism of `Ẑ(1)` acts on `μ_n` as a power**: `proj_n ∘ χ = (proj_n)^{λ}` for some
`λ ∈ ℤ`. `χ` preserves `ker proj_n` (the `n`-th powers, `proj_map_eq_one`), so it induces an
endomorphism of the cyclic group `μ_n(Ω)` (`proj_n` is surjective, `Ω` algebraically closed). -/
theorem exists_proj_map_eq_zpow [IsAlgClosed Ω] (χ : ZHatOne K Ω →* ZHatOne K Ω)
    (i : KummerIndex K) : ∃ l : ℤ, ∀ z, ZHatOne.proj i (χ z) = ZHatOne.proj i z ^ l := by
  have hs := Iut.Reconstruction.Thm19.zHatOne_proj_surjective (K := K) (Ω := Ω) i
  let g : ZHatOne K Ω →* Mu i.n Ω := (ZHatOne.proj i).comp χ
  have hker : (ZHatOne.proj i).ker ≤ g.ker := fun x hx =>
    Iut.Reconstruction.Thm19.proj_map_eq_one χ i i rfl x hx
  let χi : Mu i.n Ω →* Mu i.n Ω :=
    (ZHatOne.proj i).liftOfRightInverse (Function.surjInv hs) (Function.rightInverse_surjInv hs)
      ⟨g, hker⟩
  obtain ⟨l, hl⟩ := χi.map_cyclic
  refine ⟨l, fun z => ?_⟩
  rw [← hl]
  exact ((ZHatOne.proj i).liftOfRightInverse_comp_apply (Function.surjInv hs)
    (Function.rightInverse_surjInv hs) ⟨g, hker⟩ z).symm

/-- `(x^l)^n = (x^n)^l`. -/
lemma zpow_pow_comm {G : Type*} [Group G] (x : G) (l : ℤ) (n : ℕ) : (x ^ l) ^ n = (x ^ n) ^ l := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

/-- In a group, `x^n = 1` and `n ∣ l - m` give `x^l = x^m`. -/
lemma zpow_eq_zpow_of_dvd {G : Type*} [Group G] {x : G} {n : ℕ} (hx : x ^ n = 1) {l m : ℤ}
    (h : (n : ℤ) ∣ l - m) : x ^ l = x ^ m := by
  obtain ⟨k, hk⟩ := h
  rw [show l = m + n * k by omega, zpow_add, zpow_mul, zpow_natCast, hx, one_zpow, mul_one]

end Levels

/-! ### The level-`n` reading of `χ_*` on Kummer classes -/

section Abstract

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {pr : Q →* (Ω ≃ₐ[K] Ω)}

variable (pr) in
/-- **The map on `H¹(Q, Ẑ(1))` induced by a continuous `Q`-equivariant endomorphism `χ` of
`Ẑ(1)`** (`ContH1.map` along the identity of `Q`; by definition). -/
def coefMap (χ : ZHatOne K Ω →* ZHatOne K Ω) (hχc : Continuous χ)
    (hχ : ∀ q z, χ (pr q • z) = pr q • χ z) : HQ pr →* HQ pr :=
  ContH1.map (MonoidHom.id Q) continuous_id (χ : Coef pr →* Coef pr) hχc hχ

variable [IsGalois K Ω] [IsAlgClosed Ω]

/-- **A fixed root from `χ_*κ(f) = κ(g)`**: if `χ` acts on `μ_n` as `ζ ↦ ζ^l`, then `f^l / g` has
an `n`-th root in `Ω` that is fixed by `pr(Q)`. Cocycle computation: on `σ = pr(q)` the cocycles
of `χ_*κ(f)` and `κ(g)` differ by a coboundary, and at level `n` they are cohomologous to the
Kummer cocycles `σ ↦ (σα/α)^l` and `σ ↦ σβ/β` of `n`-th roots `α` of `f` and `β` of `g`. -/
theorem exists_fixed_root (hpr : Continuous pr) (χ : ZHatOne K Ω →* ZHatOne K Ω)
    (hχc : Continuous χ) (hχ : ∀ q z, χ (pr q • z) = pr q • χ z) {f g : Kˣ}
    (h : coefMap pr χ hχc hχ (kummerQ hpr f) = kummerQ hpr g) (i : KummerIndex K) (l : ℤ)
    (hl : ∀ z, ZHatOne.proj i (χ z) = ZHatOne.proj i z ^ l) :
    ∃ β : Ωˣ, (∀ q : Q, pr q • β = β) ∧
      β ^ i.n = Units.map (algebraMap K Ω : K →* Ω) (f ^ l / g) := by
  obtain ⟨cf, hcf⟩ := ContH1.mk_surjective (kummerZHat K Ω f)
  obtain ⟨cg, hcg⟩ := ContH1.mk_surjective (kummerZHat K Ω g)
  -- the coboundary on `Q`
  have h1 : ∃ m : ZHatOne K Ω, ∀ q : Q,
      pr q • m / m = χ (cf (pr q)) / cg (pr q) := by
    rw [kummerQ, MonoidHom.comp_apply, MonoidHom.comp_apply, ← hcf, ← hcg, infl, coefMap,
      ContH1.map_mk, ContH1.map_mk, ContH1.map_mk, ContH1.mk_eq_mk_iff] at h
    obtain ⟨m, hm⟩ := h
    exact ⟨m, fun q => hm q⟩
  obtain ⟨m, hm⟩ := h1
  -- the `μ_n`-components
  set αf := kummerRoot i.n K Ω f
  set αg := kummerRoot i.n K Ω g
  have hαf : αf ^ i.n = Units.map (algebraMap K Ω : K →* Ω) f := kummerRoot_pow i.n K Ω f
  have hαg : αg ^ i.n = Units.map (algebraMap K Ω : K →* Ω) g := kummerRoot_pow i.n K Ω g
  have hf2 := h1Proj_kummerZHat K Ω i f
  rw [← hcf, h1Proj, ContH1.map_mk, kummer_eq f αf hαf, ContH1.mk_eq_mk_iff] at hf2
  obtain ⟨ζf, hζf⟩ := hf2
  have hg2 := h1Proj_kummerZHat K Ω i g
  rw [← hcg, h1Proj, ContH1.map_mk, kummer_eq g αg hαg, ContH1.mk_eq_mk_iff] at hg2
  obtain ⟨ζg, hζg⟩ := hg2
  set μm : Mu i.n Ω := ZHatOne.proj i m
  refine ⟨αf ^ l * Mu.val ζf ^ l / (αg * Mu.val ζg * Mu.val μm), fun q => ?_, ?_⟩
  · set σ := pr q
    -- the three relations at `σ`, read in `Ωˣ`
    have e1 : ZHatOne.proj i (χ (cf σ)) / ZHatOne.proj i (cg σ) = σ • μm / μm := by
      have := congrArg (ZHatOne.proj (Ω := Ω) i) (hm q)
      rw [map_div, map_div] at this
      exact this.symm
    have ef := hζf σ
    change σ • ζf / ζf = ZHatOne.proj i (cf σ) /
      kummerFun (n := i.n) αf (smul_pow_of_pow_eq hαf) σ at ef
    have eg := hζg σ
    change σ • ζg / ζg = ZHatOne.proj i (cg σ) /
      kummerFun (n := i.n) αg (smul_pow_of_pow_eq hαg) σ at eg
    rw [hl] at e1
    have e1' := congrArg Mu.val e1
    have ef' := congrArg Mu.val ef
    have eg' := congrArg Mu.val eg
    simp only [map_div, map_zpow, Mu.val_smul, val_kummerFun] at e1' ef' eg'
    -- solve for `proj (cf σ)`, `proj (cg σ)` and substitute
    have hf3 : Mu.val (ZHatOne.proj i (cf σ)) = (σ • Mu.val ζf / Mu.val ζf) * (σ • αf / αf) := by
      rw [ef', div_mul_cancel]
    have hg3 : Mu.val (ZHatOne.proj i (cg σ)) = (σ • Mu.val ζg / Mu.val ζg) * (σ • αg / αg) := by
      rw [eg', div_mul_cancel]
    rw [hf3, hg3] at e1'
    rw [smul_div', smul_mul', smul_mul', smul_mul', smul_zpow', smul_zpow']
    apply Additive.ofMul.injective
    have e2 := congrArg Additive.ofMul e1'
    simp only [ofMul_mul, ofMul_div, ofMul_zpow] at e2 ⊢
    apply eq_of_sub_eq_zero
    rw [← sub_eq_zero.mpr e2]
    simp only [smul_add, smul_sub]
    abel
  · rw [div_pow, mul_pow, mul_pow, mul_pow, zpow_pow_comm, zpow_pow_comm, hαf, hαg, Mu.val_pow_n,
      Mu.val_pow_n, Mu.val_pow_n, one_zpow, mul_one, mul_one, mul_one, map_div, map_zpow]

omit [IsAlgClosed Ω] in
/-- **Norms from the fixed field of an open image**: let `L` be the fixed field of `pr(Q)` (finite
over `K` because the image is open) and `d = [L : K]`. If `a ∈ K^×` has an `n`-th root in `Ω` fixed
by `pr(Q)`, then `a^d` is an `n`-th power in `K^×` (take the norm `N_{L/K}` of the root). -/
theorem exists_pow_eq_pow_of_fixed (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[K] Ω))) :
    ∃ d : ℕ, 0 < d ∧ ∀ (n : ℕ) (a : Kˣ) (β : Ωˣ), (∀ q : Q, pr q • β = β) →
      β ^ n = Units.map (algebraMap K Ω : K →* Ω) a → ∃ b : Kˣ, a ^ d = b ^ n := by
  let H : ClosedSubgroup (Ω ≃ₐ[K] Ω) := ⟨pr.range, Subgroup.isClosed_of_isOpen _ hopen⟩
  let L : IntermediateField K Ω := IntermediateField.fixedField pr.range
  have hLfix : L.fixingSubgroup = pr.range := InfiniteGalois.fixingSubgroup_fixedField H
  have : FiniteDimensional K L := by
    rw [← InfiniteGalois.isOpen_iff_finite]
    change IsOpen (L.fixingSubgroup : Set (Ω ≃ₐ[K] Ω))
    rw [hLfix]
    exact hopen
  refine ⟨Module.finrank K L, Module.finrank_pos, fun n a β hβ hβn => ?_⟩
  have hmem : (β : Ω) ∈ L := by
    rw [IntermediateField.mem_fixedField_iff]
    rintro σ ⟨q, rfl⟩
    exact congrArg Units.val (hβ q)
  have hne : (⟨(β : Ω), hmem⟩ : L) ≠ 0 := fun h => β.ne_zero (congrArg Subtype.val h)
  let βL : Lˣ := Units.mk0 _ hne
  refine ⟨Units.map (Algebra.norm K : L →* K) βL, ?_⟩
  have hL : βL ^ n = Units.map (algebraMap K L : K →* L) a := by
    apply Units.ext
    apply Subtype.ext
    have := congrArg Units.val hβn
    simp only [Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe] at this
    simp only [βL, Units.val_pow_eq_pow_val, Units.val_mk0, Units.coe_map, MonoidHom.coe_coe,
      IntermediateField.coe_pow]
    rw [this]
    rfl
  apply Units.ext
  rw [← map_pow, hL]
  simp only [Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_coe]
  exact (Algebra.norm_algebraMap (a : K)).symm

/-! ### Rigidity: `Ẑ^× ∩ Q_{>0} = {1}` -/

variable [CharZero K]

/-- The integral elements `O^▷ = {a ∈ K^× : w(a) ≥ 0}` of a homomorphism `w : K^× → ℤ`. -/
def intUnits (w : Kˣ →* Multiplicative ℤ) : Set Kˣ := {a | 0 ≤ Multiplicative.toAdd (w a)}

/-- The Kummer index `n` (characteristic `0`). -/
def kIdx (n : ℕ) (hn : n ≠ 0) : KummerIndex K := ⟨n, Nat.cast_ne_zero.2 hn⟩

/-- **A power map `z ↦ z^k` (`k ≥ 0`) that is bijective on `Ẑ(1)` is the identity**: `k = 1`.
Otherwise some `N ≥ 2` divides `k`, and then `χ` kills a primitive `N`-th root of unity in `μ_N`
(it lifts to `Ẑ(1)`, `zHatOne_proj_surjective`). This is the step "`Ẑ^× ∩ Q_{≥0} = {1}`". -/
theorem eq_one_of_proj_map_eq_zpow (χ : ZHatOne K Ω ≃* ZHatOne K Ω) {k : ℤ} (hk : 0 ≤ k)
    (hlev : ∀ i : KummerIndex K, ∀ z, ZHatOne.proj i (χ z) = ZHatOne.proj i z ^ k) : k = 1 := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  by_contra hne
  -- a level `N ≥ 2` with `N ∣ k`
  obtain ⟨N, hN2, hNm⟩ : ∃ N : ℕ, 2 ≤ N ∧ (N : ℤ) ∣ k := by
    rcases eq_or_ne k 0 with h0 | h0
    · exact ⟨2, le_rfl, h0 ▸ dvd_zero _⟩
    · refine ⟨k.toNat, by omega, ?_⟩
      rw [Int.toNat_of_nonneg hk]
  let iN : KummerIndex K := kIdx N (by omega)
  haveI : NeZero N := ⟨by omega⟩
  haveI : NeZero (N : Ω) := ⟨Nat.cast_ne_zero.2 (by omega)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω N
  let ζN : Mu N Ω := hζ.toRootsOfUnity
  obtain ⟨y, hy⟩ := Iut.Reconstruction.Thm19.zHatOne_proj_surjective (K := K) (Ω := Ω) iN ζN
  have h1 : ZHatOne.proj iN y = 1 := by
    rw [← χ.apply_symm_apply y, hlev]
    exact (zpow_eq_zpow_of_dvd (x := ZHatOne.proj iN (χ.symm y))
      (Mu.ext (by rw [map_pow, Mu.val_pow_n, map_one]))
      (show ((iN.n : ℕ) : ℤ) ∣ k - 0 by rw [sub_zero]; exact hNm)).trans
      (zpow_zero _)
  have : (ζ : Ω) = 1 := by
    have h2 : ζN = 1 := hy.symm.trans h1
    have := congrArg (fun x : Mu N Ω => ((Mu.val x : Ωˣ) : Ω)) h2
    rw [map_one, Units.val_one] at this
    change ((hζ.toRootsOfUnity : Ωˣ) : Ω) = 1 at this
    rwa [IsPrimitiveRoot.val_toRootsOfUnity_coe] at this
  exact hζ.ne_one (by omega) this

/-- **Cyclotomic rigidity, the variant with `w(f) ≥ 1` (IUT I, Example 5.1 (v):
"`Q_{>0} ∩ Ẑ^× = {1}`").** Let `χ` be a continuous `Q`-equivariant automorphism of `Ẑ(1)`. If
`χ_*` maps the Kummer class of some `f` with `w(f) ≥ 1` to the Kummer class of an integral `g`
(`w(g) ≥ 0`), then `χ` is the identity and `w(g) = w(f)`.

Proof: on `μ_n`, `χ` is a power `λ_n`. The fixed `n`-th root of `f^{λ_n}/g` and the norm from the
fixed field of `pr(Q)` give `n ∣ λ_{nd} w(f) − w(g)` (`d` the degree of the fixed field), i.e.
"`λ · w(f) = w(g)` in `Ẑ`". At `n = w(f)` this gives `w(f) ∣ w(g)`; write `w(g) = w(f) k`. At the
levels `n w(f) d`, `χ(z) = z^k` for all `z`: "`λ = w(g)/w(f) ∈ Q_{≥0} ∩ Ẑ^×`". Bijectivity forces
`k = 1` (`eq_one_of_proj_map_eq_zpow`). -/
theorem eq_of_map_kummerQ_mem_of_pos (hpr : Continuous pr)
    (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[K] Ω))) (w : Kˣ →* Multiplicative ℤ) {f : Kˣ}
    (hf : 1 ≤ Multiplicative.toAdd (w f)) (χ : ZHatOne K Ω ≃* ZHatOne K Ω)
    (hχc : Continuous χ) (hχ : ∀ q z, χ (pr q • z) = pr q • χ z) {g : Kˣ} (hg0 : g ∈ intUnits w)
    (hg : coefMap pr χ.toMonoidHom hχc hχ (kummerQ hpr f) = kummerQ hpr g) :
    (∀ z, χ z = z) ∧ w g = w f := by
  obtain ⟨d, hd0, hd⟩ := exists_pow_eq_pow_of_fixed hopen (pr := pr)
  -- level `n d`: `χ` acts as `z ↦ z^l` with `n ∣ l w(f) - w(g)`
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
    -- apply `w`: `d (l w(f) - w(g)) = n d w(b)`
    have hw := congrArg (fun x => Multiplicative.toAdd (w x)) hb
    simp only [map_pow, map_div, map_zpow, toAdd_pow, toAdd_div, toAdd_zpow] at hw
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
  have hm0 : 0 ≤ m := hg0
  have he0 : e.toNat ≠ 0 := by omega
  have hecast : ((e.toNat : ℕ) : ℤ) = e := Int.toNat_of_nonneg (by omega)
  -- `w(f) ∣ w(g)`
  obtain ⟨k, hk⟩ : e ∣ m := by
    obtain ⟨l, -, hl⟩ := hlev e.toNat he0
    rw [hecast] at hl
    have := dvd_sub (dvd_mul_left e l) hl
    rwa [sub_sub_cancel] at this
  -- `χ(z) = z^k`
  have hlevk : ∀ i : KummerIndex K, ∀ z, ZHatOne.proj i (χ z) = ZHatOne.proj i z ^ k := by
    intro i z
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
  have hk0 : 0 ≤ k := by
    by_contra h
    have : e * k < 0 := Int.mul_neg_of_pos_of_neg (by omega) (by omega)
    omega
  have hk1 := eq_one_of_proj_map_eq_zpow χ hk0 hlevk
  refine ⟨fun z => ?_, ?_⟩
  · have hpow : χ z = z ^ k :=
      Subtype.ext (funext fun i => (hlevk i z).trans (map_zpow (ZHatOne.proj i) z k).symm)
    rw [hpow, hk1, zpow_one]
  · apply Multiplicative.toAdd.injective
    rw [← hm, ← he, hk, hk1, mul_one]

/-- **Cyclotomic rigidity (IUT I, Example 5.1 (v): "`Q_{>0} ∩ Ẑ^× = {1}`").** Let `χ` be a
continuous `Q`-equivariant automorphism of `Ẑ(1)`. If `χ_*` maps the Kummer class of some `f` with
`w(f) = 1` to the Kummer class of an integral `g` (`w(g) ≥ 0`), then `χ` is the identity.

The case `w(f) = 1` of `eq_of_map_kummerQ_mem_of_pos`; see there and the module docstring. -/
theorem eq_of_map_kummerQ_mem (hpr : Continuous pr)
    (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[K] Ω))) (w : Kˣ →* Multiplicative ℤ) {f : Kˣ}
    (hf : w f = Multiplicative.ofAdd 1) (χ : ZHatOne K Ω ≃* ZHatOne K Ω)
    (hχc : Continuous χ) (hχ : ∀ q z, χ (pr q • z) = pr q • χ z)
    (h : coefMap pr χ.toMonoidHom hχc hχ (kummerQ hpr f) ∈ kummerQ hpr '' intUnits w) :
    ∀ z, χ z = z := by
  obtain ⟨g, hg0, hg⟩ := h
  exact (eq_of_map_kummerQ_mem_of_pos hpr hopen w (by rw [hf]; simp) χ hχc hχ hg0 hg.symm).1

/-! ### Restriction to an open subgroup (one piece of the limit form) -/

/-- **Restriction `H¹(Q, Ẑ(1)) → H¹(H, Ẑ(1))`** to a subgroup `H ≤ Q`, which acts on `Ẑ(1)` through
`pr ∘ ι_H` (`ContH1.map` along the inclusion; by definition). -/
def resQ (H : Subgroup Q) : HQ pr →* HQ (pr.comp H.subtype) :=
  ContH1.map H.subtype continuous_subtype_val
    (MonoidHom.id (ZHatOne K Ω) : Coef pr →* Coef (pr.comp H.subtype)) continuous_id
    fun _ _ => rfl

/-- **The Kummer map of `H` is the restriction of that of `Q`**: `res_H ∘ κ_Q = κ_H` (unfolding;
both are inflations of `kummerZHat`). -/
theorem resQ_kummerQ (hpr : Continuous pr) (H : Subgroup Q) (f : Kˣ) :
    resQ H (kummerQ hpr f) =
      kummerQ (pr := pr.comp H.subtype) (hpr.comp continuous_subtype_val) f := by
  obtain ⟨c, hc⟩ := ContH1.mk_surjective (kummerZHat K Ω f)
  simp only [kummerQ, MonoidHom.comp_apply, ← hc, infl, resQ, ContH1.map_mk]
  rfl

/-- **Rigidity on an open subgroup `H` (one piece of the limit form of IUT I, Example 5.1 (v)).**
The paper's compatibility is for the direct limit `lim→_H H¹(H, −)` over the open subgroups `H`.
It suffices to have it for one `H` whose image in `Gal(Ω/K)` is open, with the classes of `K^×`
restricted to `H` (`resQ_kummerQ`): a `Q`-equivariant automorphism `χ` of `Ẑ(1)` with
`χ_*(κ(f)|_H) = κ(g)|_H`, `w(f) ≥ 1`, `w(g) ≥ 0`, is the identity, and `w(g) = w(f)`. This is
`eq_of_map_kummerQ_mem_of_pos` applied to `pr ∘ ι_H` (a specialisation). -/
theorem eq_of_map_resQ_kummerQ (hpr : Continuous pr) (H : Subgroup Q)
    (hopen : IsOpen ((pr.comp H.subtype).range : Set (Ω ≃ₐ[K] Ω))) (w : Kˣ →* Multiplicative ℤ)
    {f : Kˣ} (hf : 1 ≤ Multiplicative.toAdd (w f)) (χ : ZHatOne K Ω ≃* ZHatOne K Ω)
    (hχc : Continuous χ) (hχ : ∀ q z, χ (pr q • z) = pr q • χ z) {g : Kˣ} (hg0 : g ∈ intUnits w)
    (hg : coefMap (pr.comp H.subtype) χ.toMonoidHom hχc (fun q z => hχ q z)
      (resQ H (kummerQ hpr f)) = resQ H (kummerQ hpr g)) :
    (∀ z, χ z = z) ∧ w g = w f := by
  rw [resQ_kummerQ, resQ_kummerQ] at hg
  exact eq_of_map_kummerQ_mem_of_pos _ hopen w hf χ hχc _ hg0 hg

/-! ### Kummer classes of a finite extension (the `F̄^×` form of the limit) -/

section Transfer

variable {L : Type} [Field L] [CharZero L]

variable (K) in
/-- The index `n` of `KummerIndex L` as an index of `KummerIndex K` (characteristic `0`). -/
def reIdx {L : Type} [Field L] (j : KummerIndex L) : KummerIndex K :=
  ⟨j.n, Nat.cast_ne_zero.2 j.n_ne_zero⟩

variable (K L Ω) in
/-- **The canonical identification `Ẑ(1)_K = Ẑ(1)_L`** for two fields of characteristic `0`: both
are `lim_n μ_n(Ω)` over all `n ≥ 1` (`KummerIndex K` and `KummerIndex L` are both `{n ≠ 0}`); the
map is the reindexing `(z_n)_n ↦ (z_n)_n` (by definition). -/
def zHatOneTransfer : ZHatOne K Ω ≃ₜ* ZHatOne L Ω where
  toFun z := ⟨fun j => (z : ∀ i : KummerIndex K, Mu i.n Ω) (reIdx K j),
    fun i j h => z.2 (reIdx K i) (reIdx K j) h⟩
  invFun z := ⟨fun i => (z : ∀ j : KummerIndex L, Mu j.n Ω) (reIdx L i),
    fun i j h => z.2 (reIdx L i) (reIdx L j) h⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun j => ((continuous_apply (reIdx K j)).comp continuous_subtype_val :
      Continuous fun z : ZHatOne K Ω => (z : ∀ i : KummerIndex K, Mu i.n Ω) (reIdx K j))) _
  continuous_invFun := Continuous.subtype_mk
    (continuous_pi fun i => ((continuous_apply (reIdx L i)).comp continuous_subtype_val :
      Continuous fun z : ZHatOne L Ω => (z : ∀ j : KummerIndex L, Mu j.n Ω) (reIdx L i))) _

/-- The identification commutes with every Galois action (by definition of the actions). -/
lemma zHatOneTransfer_smul {F : Type} [Field F] [Algebra F Ω] (σ : Ω ≃ₐ[F] Ω) (z : ZHatOne K Ω) :
    zHatOneTransfer K Ω L (σ • z) = σ • zHatOneTransfer K Ω L z := rfl

variable (L) in
/-- **An automorphism `χ` of `Ẑ(1)_K`, read on `Ẑ(1)_L`** (conjugation by `zHatOneTransfer`; by
definition). -/
def transferAut (χ : ZHatOne K Ω ≃* ZHatOne K Ω) : ZHatOne L Ω ≃* ZHatOne L Ω :=
  ((zHatOneTransfer K Ω L).toMulEquiv.symm.trans χ).trans (zHatOneTransfer K Ω L).toMulEquiv

lemma continuous_transferAut {χ : ZHatOne K Ω ≃* ZHatOne K Ω} (hχc : Continuous χ) :
    Continuous (transferAut L χ) :=
  (zHatOneTransfer K Ω L).continuous.comp (hχc.comp (zHatOneTransfer K Ω L).symm.continuous)

variable [Algebra L Ω] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {prL : H →* (Ω ≃ₐ[L] Ω)}

/-- `χ` read on `Ẑ(1)_L` is `H`-equivariant if `H` acts on `Ẑ(1)` through `Q` (`hact`). -/
lemma transferAut_smul (ι : H →* Q) (hact : ∀ h (z : ZHatOne K Ω), prL h • z = pr (ι h) • z)
    {χ : ZHatOne K Ω ≃* ZHatOne K Ω} (hχ : ∀ q z, χ (pr q • z) = pr q • χ z) (h : H)
    (z : ZHatOne L Ω) : transferAut L χ (prL h • z) = prL h • transferAut L χ z := by
  change zHatOneTransfer K Ω L (χ ((zHatOneTransfer K Ω L).symm (prL h • z))) =
    prL h • zHatOneTransfer K Ω L (χ ((zHatOneTransfer K Ω L).symm z))
  rw [← zHatOneTransfer_smul, hact, ← hχ, ← hact]
  rfl

variable [IsGalois L Ω]

/-- **Cyclotomic rigidity with the Kummer classes of a finite extension (the `F̄^×` form of IUT I,
Example 5.1 (v), generic).** In the paper the Kummer subset consists of the classes of `F̄^×` in
`lim→_H H¹(H, μ_Ẑ)`, i.e. of elements of the fixed fields `L` of the open subgroups `H`. Here:
`H` is a topological group acting on `Ω` over a field `L` (`prL : H → Gal(Ω/L)`, continuous with
open image) and on `Ẑ(1)` through a homomorphism `ι : H → Q` (`hact`). Let `χ` be a continuous
`Q`-equivariant automorphism of `Ẑ(1)`, read on `Ẑ(1)_L` by the canonical identification
(`transferAut`). If `χ_*` maps the Kummer class in `H¹(H, Ẑ(1))` of some `f ∈ L^×` with
`w(f) ≥ 1` to that of an integral `g ∈ L^×` (`w : L^× → ℤ`), then `χ = id` and `w(g) = w(f)`.

This is `eq_of_map_kummerQ_mem_of_pos` over `L`. The case of a finite extension `L ⊆ Ω` of `K` with
`H ≤ Q` open is an instance once `prL` (`pr` restricted to `H`, read in `Gal(Ω/L)`) is shown to be
continuous with open image; that instantiation (`IntermediateField.fixingSubgroupEquiv` as a
homeomorphism) is **not done**. -/
theorem eq_of_map_kummerQ_ext (hprL : Continuous prL)
    (hopen : IsOpen (prL.range : Set (Ω ≃ₐ[L] Ω))) (ι : H →* Q)
    (hact : ∀ h (z : ZHatOne K Ω), prL h • z = pr (ι h) • z) (w : Lˣ →* Multiplicative ℤ)
    {f g : Lˣ} (hf : 1 ≤ Multiplicative.toAdd (w f)) (hg0 : g ∈ intUnits w)
    (χ : ZHatOne K Ω ≃* ZHatOne K Ω) (hχc : Continuous χ)
    (hχ : ∀ q z, χ (pr q • z) = pr q • χ z)
    (hg : coefMap prL (transferAut L χ).toMonoidHom (continuous_transferAut hχc)
      (transferAut_smul ι hact hχ) (kummerQ hprL f) = kummerQ hprL g) :
    (∀ z, χ z = z) ∧ w g = w f := by
  obtain ⟨hid, hw⟩ := eq_of_map_kummerQ_mem_of_pos hprL hopen w hf (transferAut L χ)
    (continuous_transferAut hχc) (transferAut_smul ι hact hχ) hg0 hg
  refine ⟨fun z => ?_, hw⟩
  have := hid (zHatOneTransfer K Ω L z)
  change zHatOneTransfer K Ω L (χ ((zHatOneTransfer K Ω L).symm (zHatOneTransfer K Ω L z))) =
    zHatOneTransfer K Ω L z at this
  rw [ContinuousMulEquiv.symm_apply_apply] at this
  exact (zHatOneTransfer K Ω L).injective this

end Transfer

/-! ### Uniqueness of the isomorphism of cyclotomes -/

/-- **`ψ_* : H¹(Q, Λ) → H¹(Q, Ẑ(1))`** for a continuous `Q`-equivariant homomorphism
`ψ : Λ → Ẑ(1)` (`ContH1.map` along the identity of `Q`; by definition). -/
def cycloMap {Λ : Type} [CommGroup Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
    [MulDistribMulAction Q Λ] (ψ : Λ →* ZHatOne K Ω) (hψc : Continuous ψ)
    (hψ : ∀ q x, ψ (q • x) = pr q • ψ x) : ContH1 Q Λ →* HQ pr :=
  ContH1.map (MonoidHom.id Q) continuous_id (ψ : Λ →* Coef pr) hψc hψ

/-- **Uniqueness of the isomorphism of cyclotomes (IUT I, Example 5.1 (v)).** For any topological
`Q`-module `Λ` (a cyclotome, e.g. `μ^Θ_Ẑ(π₁(†D^⊚))`) and any subset `S ⊆ H¹(Q, Λ)` (e.g. the
reconstructed Kummer classes of `O^▷`), there is at most one continuous `Q`-equivariant isomorphism
`ψ : Λ ≅ Ẑ(1)` with `ψ_*(S) = κ(O^▷)`. Precisely: if `ψ₁_*(S) ⊇ κ(O^▷)` and `ψ₂_*(S) ⊆ κ(O^▷)`, then
`ψ₁ = ψ₂`. From `eq_of_map_kummerQ_mem` applied to `ψ₂ ∘ ψ₁⁻¹`. -/
theorem rigidIso_unique (hpr : Continuous pr) (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[K] Ω)))
    (w : Kˣ →* Multiplicative ℤ) (hw : ∃ f, w f = Multiplicative.ofAdd 1)
    {Λ : Type} [CommGroup Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
    [MulDistribMulAction Q Λ] (ψ₁ ψ₂ : Λ ≃ₜ* ZHatOne K Ω)
    (h₁ : ∀ q x, ψ₁ (q • x) = pr q • ψ₁ x) (h₂ : ∀ q x, ψ₂ (q • x) = pr q • ψ₂ x)
    (S : Set (ContH1 Q Λ))
    (hS₁ : kummerQ hpr '' intUnits w ⊆
      cycloMap (pr := pr) ψ₁.toMulEquiv.toMonoidHom ψ₁.continuous h₁ '' S)
    (hS₂ : cycloMap (pr := pr) ψ₂.toMulEquiv.toMonoidHom ψ₂.continuous h₂ '' S ⊆
      kummerQ hpr '' intUnits w) :
    ψ₁ = ψ₂ := by
  obtain ⟨f, hf⟩ := hw
  let χ : ZHatOne K Ω ≃* ZHatOne K Ω := ψ₁.toMulEquiv.symm.trans ψ₂.toMulEquiv
  have hχc : Continuous χ := ψ₂.continuous.comp ψ₁.symm.continuous
  have hχ : ∀ q z, χ (pr q • z) = pr q • χ z := fun q z => by
    change ψ₂ (ψ₁.symm (pr q • z)) = pr q • ψ₂ (ψ₁.symm z)
    rw [← h₂]
    congr 1
    apply ψ₁.injective
    rw [h₁, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
  have hfO : f ∈ intUnits w := by simp [intUnits, hf]
  obtain ⟨s, hs, hsf⟩ := hS₁ ⟨f, hfO, rfl⟩
  have hcomp : coefMap pr χ.toMonoidHom hχc hχ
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
  have hmem := hS₂ ⟨s, hs, rfl⟩
  rw [← hcomp, hsf] at hmem
  have hid := eq_of_map_kummerQ_mem hpr hopen w hf χ hχc hχ hmem
  refine ContinuousMulEquiv.ext fun x => ?_
  have := hid (ψ₁ x)
  change ψ₂ (ψ₁.symm (ψ₁ x)) = ψ₁ x at this
  rw [ContinuousMulEquiv.symm_apply_apply] at this
  exact this.symm

/-! ### Legs over an automorphism of `Q`, and the leg derived from Kummer theory -/

variable (pr) in
/-- **A leg over an automorphism `τ` of `Q`**: a continuous automorphism `ψ` of `Ẑ(1)` that is
`τ`-semilinear, `ψ(pr(q) z) = pr(τ q) ψ(z)`. With `τ` it forms an automorphism of the pair
`Q ↷ Ẑ(1)`. (A subtype; the condition is the definition of a leg, not a theorem.) -/
def Leg (τ : Q ≃ₜ* Q) : Type :=
  {ψ : ZHatOne K Ω ≃ₜ* ZHatOne K Ω // ∀ q z, ψ (pr q • z) = pr (τ q) • ψ z}

/-- **The map on `H¹(Q, Ẑ(1))` induced by the automorphism `(τ, ψ)` of the pair** (by definition
`ContH1.map` along `τ⁻¹` and `ψ`; on cocycles, `c ↦ ψ ∘ c ∘ τ⁻¹`). -/
def legMap {τ : Q ≃ₜ* Q} (ψ : Leg pr τ) : HQ pr →* HQ pr :=
  ContH1.map (τ.symm.toMulEquiv.toMonoidHom) τ.symm.continuous
    (ψ.1.toMulEquiv.toMonoidHom : Coef pr →* Coef pr) ψ.1.continuous fun q z => by
      have := ψ.2 (τ.symm q) z
      rw [ContinuousMulEquiv.apply_symm_apply] at this
      exact this

variable (hpr : Continuous pr) (w : Kˣ →* Multiplicative ℤ)

/-- **A Kummer-compatible leg** (the compatibility of IUT I, Example 5.1 (v)): the induced map
on `H¹(Q, Ẑ(1))` maps the Kummer classes of `O^▷` onto themselves. -/
def IsKummerCompatible {τ : Q ≃ₜ* Q} (ψ : Leg pr τ) : Prop :=
  legMap ψ '' (kummerQ hpr '' intUnits w) = kummerQ hpr '' intUnits w

variable (pr) in
/-- **The Kummer-compatible legs over `τ`.** -/
def compatibleLegs (τ : Q ≃ₜ* Q) : Set (Leg pr τ) := {ψ | IsKummerCompatible hpr w ψ}

/-- **There is at most one Kummer-compatible leg over any automorphism `τ` of `Q`**
(cyclotomic rigidity, `eq_of_map_kummerQ_mem`, applied to `ψ₂ ∘ ψ₁⁻¹`, which is `Q`-equivariant). -/
theorem legs_unique (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[K] Ω)))
    (hw : ∃ f, w f = Multiplicative.ofAdd 1) {τ : Q ≃ₜ* Q} {ψ₁ ψ₂ : Leg pr τ}
    (h₁ : IsKummerCompatible hpr w ψ₁) (h₂ : IsKummerCompatible hpr w ψ₂) : ψ₁ = ψ₂ := by
  obtain ⟨f, hf⟩ := hw
  let χ : ZHatOne K Ω ≃* ZHatOne K Ω := ψ₁.1.toMulEquiv.symm.trans ψ₂.1.toMulEquiv
  have hχc : Continuous χ := ψ₂.1.continuous.comp ψ₁.1.symm.continuous
  have hχ : ∀ q z, χ (pr q • z) = pr q • χ z := fun q z => by
    change ψ₂.1 (ψ₁.1.symm (pr q • z)) = pr q • ψ₂.1 (ψ₁.1.symm z)
    have e : ψ₁.1.symm (pr q • z) = pr (τ.symm q) • ψ₁.1.symm z := by
      apply ψ₁.1.injective
      rw [ψ₁.2, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply,
        ContinuousMulEquiv.apply_symm_apply]
    rw [e, ψ₂.2, ContinuousMulEquiv.apply_symm_apply]
  have hfO : f ∈ intUnits w := by simp [intUnits, hf]
  have hk : kummerQ hpr f ∈ legMap ψ₁ '' (kummerQ hpr '' intUnits w) := by
    rw [h₁]
    exact ⟨f, hfO, rfl⟩
  obtain ⟨x, hx, hxf⟩ := hk
  have hcomp : coefMap pr χ.toMonoidHom hχc hχ (legMap ψ₁ x) = legMap ψ₂ x := by
    induction x using ContH1.induction_on with
    | h c =>
      simp only [coefMap, legMap, ContH1.map_mk]
      congr 1
      apply Subtype.ext
      funext q
      change ψ₂.1 (ψ₁.1.symm (ψ₁.1 (c (τ.symm q)))) = ψ₂.1 (c (τ.symm q))
      rw [ContinuousMulEquiv.symm_apply_apply]
  have hmem : coefMap pr χ.toMonoidHom hχc hχ (kummerQ hpr f) ∈ kummerQ hpr '' intUnits w := by
    rw [← hxf, hcomp, ← h₂]
    exact ⟨x, hx, rfl⟩
  have hid := eq_of_map_kummerQ_mem hpr hopen w hf χ hχc hχ hmem
  apply Subtype.ext
  refine ContinuousMulEquiv.ext fun z => ?_
  have := hid (ψ₁.1 z)
  change ψ₂.1 (ψ₁.1.symm (ψ₁.1 z)) = ψ₁.1 z at this
  rw [ContinuousMulEquiv.symm_apply_apply] at this
  exact this.symm

/-- `ContH1.map` depends only on the two homomorphisms (proof arguments are irrelevant). -/
lemma map_congr' {G H M N : Type*} [Group G] [TopologicalSpace G] [CommGroup M] [TopologicalSpace M]
    [IsTopologicalGroup M] [MulDistribMulAction G M] [Group H] [TopologicalSpace H] [CommGroup N]
    [TopologicalSpace N] [IsTopologicalGroup N] [MulDistribMulAction H N] {φ φ' : H →* G}
    {f f' : M →* N} (hφ : φ = φ') (hf : f = f') {h1 : Continuous φ} {h1' : Continuous φ'}
    {h2 : Continuous f} {h2' : Continuous f'} {h3 : ∀ h m, f (φ h • m) = h • f m}
    {h3' : ∀ h m, f' (φ' h • m) = h • f' m} :
    ContH1.map φ h1 f h2 h3 = ContH1.map φ' h1' f' h2' h3' := by
  subst hφ hf
  rfl

/-! #### Inner automorphisms -/

/-- **Conjugation by `γ`**, `q ↦ γ q γ⁻¹`, as a continuous automorphism of `Q`. -/
def conjCont (γ : Q) : Q ≃ₜ* Q where
  toMulEquiv := MulAut.conj γ
  continuous_toFun := by
    change Continuous fun q => γ * q * γ⁻¹
    fun_prop
  continuous_invFun := by
    change Continuous fun q => (MulAut.conj γ).symm q
    simp only [MulAut.conj_symm_apply]
    fun_prop

/-- **The action of `pr(γ)` on `Ẑ(1)`** as a continuous automorphism. -/
def smulCont (γ : Q) : ZHatOne K Ω ≃ₜ* ZHatOne K Ω where
  toFun z := pr γ • z
  invFun z := pr γ⁻¹ • z
  left_inv z := by
    change pr γ⁻¹ • pr γ • z = z
    rw [smul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
  right_inv z := by
    change pr γ • pr γ⁻¹ • z = z
    rw [smul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
  map_mul' x y := smul_mul' (pr γ) x y
  continuous_toFun := continuous_const_smul (T := Coef pr) γ
  continuous_invFun := continuous_const_smul (T := Coef pr) γ⁻¹

variable (pr) in
/-- **The leg `z ↦ pr(γ) z` over `conj γ`** (WP-C3's coefficient leg). That it is
`conj γ`-semilinear is the computation `pr(γ) pr(q) = pr(γ q γ⁻¹) pr(γ)`. -/
def smulLeg (γ : Q) : Leg pr (conjCont γ) :=
  ⟨smulCont (pr := pr) γ, fun q z => by
    change pr γ • pr q • z = pr (γ * q * γ⁻¹) • pr γ • z
    rw [smul_smul, smul_smul, map_mul, map_mul, map_inv, inv_mul_cancel_right]⟩

/-- **The automorphism `(conj γ, pr(γ)·)` induces `ContH1.conjSMul γ` on `H¹`** (unfolding of the
definitions). -/
theorem legMap_smulLeg (γ : Q) (x : HQ pr) : legMap (smulLeg pr γ) x = ContH1.conjSMul γ x := by
  have hφ : (conjCont γ).symm.toMulEquiv.toMonoidHom = ContH1.conjInv γ := MonoidHom.ext fun q => by
    change (MulAut.conj γ).symm q = ContH1.conjInv γ q
    simp
  have hf : ((smulLeg pr γ).1.toMulEquiv.toMonoidHom : Coef pr →* Coef pr) =
      ContH1.smulHom (M := Coef pr) γ := MonoidHom.ext fun _ => rfl
  unfold legMap ContH1.conjSMul
  exact DFunLike.congr_fun (map_congr' (G := Q) (H := Q) (M := Coef pr) (N := Coef pr) hφ hf) x


/-- **The leg `pr(γ)·` is Kummer-compatible**: its induced map is the identity
(`legMap_smulLeg`, `ContH1.conjSMul_eq`). -/
theorem smulLeg_isKummerCompatible (γ : Q) : IsKummerCompatible hpr w (smulLeg pr γ) := by
  have : ∀ x, legMap (smulLeg pr γ) x = x := fun x => by
    rw [legMap_smulLeg, ContH1.conjSMul_eq]
  simp [IsKummerCompatible, this]

/-- **The Kummer-compatible legs over an inner automorphism `conj γ` are exactly `{pr(γ)·}`**:
existence by `smulLeg_isKummerCompatible`, uniqueness by cyclotomic rigidity (`legs_unique`). So
the coefficient leg of the transport is *determined* by Kummer theory; it is not a choice. -/
theorem compatibleLegs_conj (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[K] Ω)))
    (hw : ∃ f, w f = Multiplicative.ofAdd 1) (γ : Q) :
    compatibleLegs pr hpr w (conjCont γ) = {smulLeg pr γ} := by
  ext ψ
  simp only [compatibleLegs, Set.mem_setOf_eq, Set.mem_singleton_iff]
  refine ⟨fun h => legs_unique hpr w hopen hw h (smulLeg_isKummerCompatible hpr w γ), ?_⟩
  rintro rfl
  exact smulLeg_isKummerCompatible hpr w γ

/-- **Transport with the derived leg is the identity.** For every Kummer-compatible leg `ψ` over an
inner automorphism `conj γ`, the induced map on `H¹(Q, Ẑ(1))` is the identity. The leg is not an
input: by `compatibleLegs_conj` it is `pr(γ)·`, and that induces `ContH1.conjSMul γ`, which is the
identity (`ContH1.conjSMul_eq`). As in WP-C3, this invariance holds for every inner automorphism;
what is new is that the coefficient leg is derived, not chosen. -/
theorem legMap_eq_of_isKummerCompatible (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[K] Ω)))
    (hw : ∃ f, w f = Multiplicative.ofAdd 1) (γ : Q) (ψ : Leg pr (conjCont γ))
    (hψ : IsKummerCompatible hpr w ψ) (x : HQ pr) : legMap ψ x = x := by
  obtain rfl := legs_unique hpr w hopen hw hψ (smulLeg_isKummerCompatible hpr w γ)
  rw [legMap_smulLeg, ContH1.conjSMul_eq]

/-- **Number fields: at most one Kummer-compatible leg, for the valuation at any prime `v`**
(`legs_unique` with `w = primeVal v`, `exists_primeVal_eq_one`). -/
theorem legs_unique_numberField [NumberField K] (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[K] Ω)))
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) {τ : Q ≃ₜ* Q}
    {ψ₁ ψ₂ : Leg pr τ} (h₁ : IsKummerCompatible hpr (primeVal v) ψ₁)
    (h₂ : IsKummerCompatible hpr (primeVal v) ψ₂) : ψ₁ = ψ₂ :=
  legs_unique hpr _ hopen (exists_primeVal_eq_one v) h₁ h₂

end Abstract

end CycloRigid

end Iut.Multiradial.Global
