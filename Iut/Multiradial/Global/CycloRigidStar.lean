/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Global.AutStar
import Iut.Multiradial.Global.CycloRigid

/-!
# The coefficient leg of the transport of `H¹(π₁(†D^⊛), Ẑ(1))`, derived from cyclotomic rigidity
(MR30 WP-C5: the Phase I instance of WP-C4 at `Aut(π₁(C̲_K))`)

**Paper.** IUT I, Example 5.1 (v) (`references/iut1.txt` l.7664–7790): "there exists a unique
isomorphism of cyclotomes `μ^Θ_Ẑ(π₁(†D^⊚)) ≅ μ_Ẑ(†M^⊛)` such that the resulting isomorphism between
direct limits of cohomology modules induces isomorphisms `M^⊛(†D^⊚) ≅ †M^⊛`, [...]
`M^⊛_mod(†D^⊚) ≅ †M^⊛_mod` [...] in a fashion that is compatible with the integral submonoids
`O^▷_p`". The uniqueness is the paper's "`Q_{>0} ∩ Ẑ^× = {1}`" argument (stated there for `∞κ`;
for `F^×` the paper cites [AbsTopIII], Theorem 1.9 (d)).

**What WP-C3 and WP-C4 left.** WP-C3 (`Global/AutStar.lean`, PR #59) defines the transport
`transport pr a` along an isomorphism `a : A ⟶ B` of `D^⊚`s as the map on
`H¹(π₁(†D^⊛), Ẑ(1))`, `π₁(†D^⊛) = Aut(π₁(C̲_K))`, induced by the automorphism
`(conj σ_a, σ_a·)` of the pair `π₁(†D^⊛) ↷ Ẑ(1)`. The coefficient leg `σ_a·` was a choice. WP-C4
(`Global/CycloRigid.lean`, PR #68) proves generically that over an inner automorphism `conj γ` of
`Q`, the only leg compatible with the Kummer classes `κ(O^▷)` is `pr(γ)·`
(`compatibleLegs_conj`). This file instantiates that at `Q = Aut(π₁(C̲_K))`, `γ = σ_a`,
`K = F_mod`, `w = primeVal v`.

## Main results

* `transport_eq_legMap`: WP-C3's transport is `legMap` of the leg `legStar a = σ_a·` over
  `conjStar a = conj σ_a` (**by unfolding** the definitions; `legMap_smulLeg`).
* `compatibleLegsStar`: for `pr` with open image and every prime `v` of `F_mod`, the legs over
  `conj σ_a` that preserve `κ(O^▷_v)` are exactly `{σ_a·}` (`compatibleLegs_conj`, **proved** in
  WP-C4 from the rigidity theorem). `compatibleLegsAllStar`: the same for the legs compatible at
  *all* primes (the paper's "compatible with the integral submonoids `O^▷_p`"); `F_mod` has a
  prime (`nonempty_heightOneSpectrum`).
* `transport_eq_legMap_of_compatible`: for **every** Kummer-compatible leg `ψ` over `conj σ_a` (at
  one prime), `legMap ψ = transport a`. So the transport does not depend on a choice of leg.
* `kumFmodStar_legMap`: WP-C3's `kumFmodStar_transport` restated with the derived leg. The element
  of `F_mod^×` underlying a Kummer class is unchanged by `legMap ψ`, for every Kummer-compatible
  leg `ψ` over `conj σ_a`.
* The Phase I instances at `pr = prStar` (`compatibleLegsStar_phase1`,
  `compatibleLegsAllStar_phase1`, `kumFmodStar_legMap_phase1`).

**What each construction depends on** (honesty requirement (1)).
* `conjStar a`, `legStar a`: `a` only through `σ_a = sigmaOf a` (`Global/AutStar.lean`), i.e.
  through a representative equivalence of `a` and the chosen identifications
  `A ≌ B(π₁(C̲_K))⁰`, `B ≌ B(π₁(C̲_K))⁰` (`chosenId`). `legStar a` also depends on `pr`.
* `IsKummerCompatible`, `compatibleLegs` (WP-C4): `pr`, the model Kummer map `kummerQ` (through
  `pr`) and the valuation `primeVal v`.
* At the Phase I instance, `pr = prStar` is **model data through Phase I**: the named inputs `hEl`
  ([AbsTopI] Thm 1.7 (iii)), `hDGC` ([LocAn] Thm A), `hS` (derived from `hDGC`) and the condition
  `hj` on `D` (WP-C3; plan §3.1). No other hypothesis and **no new debt**.

**What holds by definition and what is proved** (honesty requirement (2)).
* *By definition / unfolding:* `conjStar`, `legStar`; `transport_eq_legMap` (`legMap_smulLeg`,
  unfolding).
* *Proved:* `compatibleLegsStar`, `compatibleLegsAllStar`: the uniqueness half from WP-C4's
  rigidity theorem `eq_of_map_kummerQ_mem` (the "`Q_{>0} ∩ Ẑ^× = {1}`" argument adapted to
  `F_mod^×` with one valuation). The existence half (`σ_a·` is compatible) is
  `ContH1.conjSMul_eq` (inner automorphisms act trivially on `H¹`, WP-C2).
* `transport_eq_legMap_of_compatible` and `kumFmodStar_legMap` combine the two. Their invariance
  content is still `ContH1.conjSMul_eq` and holds for **any** `σ ∈ Aut(π₁(C̲_K))` in place of `σ_a`
  (`sigmaOf` enters no proof). What is new is that the leg is not an input: any leg compatible with
  the Kummer classes gives the same transport.

**This is not coricity in the paper's sense** (IUT I, Example 5.1 (v); IUT III, Theorem 3.11
(iii)(d)). The cyclotome is **not** reconstructed group-theoretically from `π₁(†D^⊚)`: the
coefficients are the model `Ẑ(1) = lim μ_n(F̄)` with `π₁(†D^⊛)` acting through `pr` (`prStar`, model
data through Phase I), and the Kummer subset `κ(O^▷_v)` is the model's (inflation of
`kummerZHat` along `pr`; its group-theoretic characterisation, [AbsTopIII] Thm 1.9 (d), (e), is
not formalised). Rigidity here fixes the leg *relative to the model Kummer classes*. The paper's
statement is about the group-theoretic cyclotome `μ^Θ_Ẑ(π₁(†D^⊚))` ([AbsTopIII] Thm 1.9 (b)); the
generic `rigidIso_unique` (WP-C4) would apply to it once it exists, but it is not constructed for
the genuine `π₁(C̲_K)`. Also not done (as in WP-C3): `π₁(C_{F_mod})` itself instead of its open
subgroup `Aut(π₁(C̲_K))`, and the direct limit over open subgroups. The restriction to one open
subgroup is covered generically by `CycloRigid.eq_of_map_resQ_kummerQ`. The paper's Kummer classes
of `F̄^×` (elements of finite extensions) are not covered.
-/

noncomputable section

open CategoryTheory KummerTheory Iut.Frobenioid Iut.HodgeTheater Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip IsDedekindDomain
  NumberField

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Global

open CycloRigid

section Theta

open Iut.Anabelian Iut.Reconstruction Iut.Reconstruction.Thm19 Belyi.Anabelian

variable {D : InitialThetaData.{0}}

section Transport

variable (pr : AutStar (PiCK D) →* GalG (Fmod D) D.Fbar) (hc : Continuous pr)

/-- **The automorphism `conj σ_a` of `π₁(†D^⊛) = Aut(π₁(C̲_K))`** induced by an isomorphism
`a : A ⟶ B` of `D^⊚`s (by definition: conjugation by `σ_a = sigmaOf a`; it equals `Aut(σ_a)`,
`autCongr_self`). -/
def conjStar {A B : DCircCat D} (a : A ⟶ B) : AutStar (PiCK D) ≃ₜ* AutStar (PiCK D) :=
  conjCont (AutStar.ofCont (sigmaOf a))

/-- **WP-C3's coefficient leg `σ_a·` over `conj σ_a`** (by definition `smulLeg`). -/
def legStar {A B : DCircCat D} (a : A ⟶ B) : Leg pr (conjStar a) :=
  smulLeg pr (AutStar.ofCont (sigmaOf a))

/-- **WP-C3's transport is the map induced by `(conj σ_a, σ_a·)`** (by unfolding the definitions:
`legMap_smulLeg`). -/
theorem transport_eq_legMap {A B : DCircCat D} (a : A ⟶ B) (x : HStar pr) :
    transport pr a x = legMap (legStar pr a) x :=
  (legMap_smulLeg _ x).symm

variable {pr} (hpr : IsOpen (pr.range : Set (GalG (Fmod D) D.Fbar)))
include hpr

/-- **The Kummer-compatible legs over `conj σ_a` are exactly `{σ_a·}`**, for the Kummer classes of
`O^▷_v` at any prime `v` of `F_mod` (`compatibleLegs_conj` of WP-C4 at `Q = Aut(π₁(C̲_K))`,
`w = primeVal v`; proved there from the rigidity theorem). -/
theorem compatibleLegsStar (v : HeightOneSpectrum (𝓞 (Fmod D))) {A B : DCircCat D}
    (a : A ⟶ B) : compatibleLegs pr hc (primeVal v) (conjStar a) = {legStar pr a} :=
  compatibleLegs_conj hc (primeVal v) hpr (exists_primeVal_eq_one v) _

/-- **The legs over `conj σ_a` compatible with `O^▷_v` at all primes `v` are exactly `{σ_a·}`**
(the paper's "compatible with the integral submonoids `O^▷_p`"; `compatibleLegsStar` at one prime,
which exists by `nonempty_heightOneSpectrum`). -/
theorem compatibleLegsAllStar {A B : DCircCat D} (a : A ⟶ B) :
    {ψ : Leg pr (conjStar a) | ∀ v, IsKummerCompatible hc (primeVal v) ψ} = {legStar pr a} := by
  obtain ⟨v₀⟩ := nonempty_heightOneSpectrum (K := Fmod D)
  ext ψ
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  refine ⟨fun h => ?_, ?_⟩
  · have := compatibleLegsStar hc hpr v₀ a
    rw [Set.ext_iff] at this
    exact (this ψ).1 (h v₀)
  · rintro rfl v
    exact smulLeg_isKummerCompatible hc (primeVal v) _

/-- **Every Kummer-compatible leg over `conj σ_a` induces WP-C3's transport.** For a leg `ψ` over
`conj σ_a` compatible with `κ(O^▷_v)` at one prime `v`, `legMap ψ = transport a`
(`compatibleLegsStar`, `transport_eq_legMap`). Both are the identity (`transport_eq`); this
invariance holds for any `σ ∈ Aut(π₁(C̲_K))` in place of `σ_a`. -/
theorem transport_eq_legMap_of_compatible (v : HeightOneSpectrum (𝓞 (Fmod D)))
    {A B : DCircCat D} (a : A ⟶ B) (ψ : Leg pr (conjStar a))
    (hψ : IsKummerCompatible hc (primeVal v) ψ) (x : HStar pr) :
    legMap ψ x = transport pr a x := by
  obtain rfl : ψ = legStar pr a := by
    have := compatibleLegsStar hc hpr v a
    rw [Set.ext_iff] at this
    exact (this ψ).1 hψ
  exact (transport_eq_legMap pr a x).symm

theorem legMap_mem_of_compatible (v : HeightOneSpectrum (𝓞 (Fmod D))) {A B : DCircCat D}
    (a : A ⟶ B) (ψ : Leg pr (conjStar a)) (hψ : IsKummerCompatible hc (primeVal v) ψ)
    {x : HStar pr} (hx : x ∈ MmodStar pr hc) : legMap ψ x ∈ MmodStar pr hc := by
  rw [transport_eq_legMap_of_compatible hc hpr v a ψ hψ]
  exact transport_mem pr hc a hx

/-- **Transport invariance for `F_mod^×` with the derived leg** (WP-C3's `kumFmodStar_transport`,
restated): for every leg `ψ` over `conj σ_a` that is compatible with the Kummer classes of `O^▷_v`
at a prime `v`, the element of `F_mod^×` underlying a Kummer class is unchanged by `legMap ψ`. The
leg is not an input: by `compatibleLegsStar` it is `σ_a·`. Model cyclotome; not the paper's
coricity (module docstring). -/
theorem kumFmodStar_legMap (v : HeightOneSpectrum (𝓞 (Fmod D))) {A B : DCircCat D}
    (a : A ⟶ B) (ψ : Leg pr (conjStar a)) (hψ : IsKummerCompatible hc (primeVal v) ψ)
    (s : MmodStar pr hc) :
    kumFmodStar hc hpr ⟨legMap ψ s, legMap_mem_of_compatible hc hpr v a ψ hψ s.2⟩ =
      kumFmodStar hc hpr s := by
  congr 1
  exact Subtype.ext ((transport_eq_legMap_of_compatible hc hpr v a ψ hψ s).trans
    (transport_eq pr a s))

end Transport

/-! ### The Phase I instance: `pr = prStar` -/

section Phase1

variable (hEl : Elastic.IsVeryElastic (GalG (Fmod D) D.Fbar))
  (hS : BelyiCuspSpec (AlgebraicClosure D.Kt) (hypCurveE (EK D)) (factEK D).out)
  (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
  (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F))

/-- **Phase I instance of `compatibleLegsStar`**: with `π₁(†D^⊛) = Aut(π₁(C̲_K))` acting on
`Ẑ(1)` through `prStar` (model data through the Phase I inputs `hEl`, `hS`, `hDGC`, `hj`), the
Kummer-compatible legs over `conj σ_a`, at any prime `v` of `F_mod`, are exactly `{σ_a·}`. -/
theorem compatibleLegsStar_phase1 (v : HeightOneSpectrum (𝓞 (Fmod D))) {A B : DCircCat D}
    (a : A ⟶ B) :
    compatibleLegs (prStar hEl hS hDGC hj) (continuous_prStar hEl hS hDGC hj) (primeVal v)
      (conjStar a) = {legStar _ a} :=
  compatibleLegsStar _ (isOpen_range_prStar hEl hS hDGC hj) v a

/-- **Phase I instance of `compatibleLegsAllStar`** (compatibility at all primes). -/
theorem compatibleLegsAllStar_phase1 {A B : DCircCat D} (a : A ⟶ B) :
    {ψ : Leg (prStar hEl hS hDGC hj) (conjStar a) |
      ∀ v, IsKummerCompatible (continuous_prStar hEl hS hDGC hj) (primeVal v) ψ} =
      {legStar _ a} :=
  compatibleLegsAllStar _ (isOpen_range_prStar hEl hS hDGC hj) a

/-- **Phase I instance of `kumFmodStar_legMap`**: transport invariance of the Kummer reading
`M^⊛_mod ≅ F_mod^×` for every Kummer-compatible leg over `conj σ_a`. Model cyclotome; not the
paper's coricity. -/
theorem kumFmodStar_legMap_phase1 (v : HeightOneSpectrum (𝓞 (Fmod D))) {A B : DCircCat D}
    (a : A ⟶ B) (ψ : Leg (prStar hEl hS hDGC hj) (conjStar a))
    (hψ : IsKummerCompatible (continuous_prStar hEl hS hDGC hj) (primeVal v) ψ)
    (s : MmodStar (prStar hEl hS hDGC hj) (continuous_prStar hEl hS hDGC hj)) :
    kumFmodStar (continuous_prStar hEl hS hDGC hj) (isOpen_range_prStar hEl hS hDGC hj)
        ⟨legMap ψ s, legMap_mem_of_compatible _ (isOpen_range_prStar hEl hS hDGC hj) v a ψ hψ
          s.2⟩ =
      kumFmodStar (continuous_prStar hEl hS hDGC hj) (isOpen_range_prStar hEl hS hDGC hj) s :=
  kumFmodStar_legMap _ _ v a ψ hψ s

end Phase1

end Theta

end Iut.Multiradial.Global
