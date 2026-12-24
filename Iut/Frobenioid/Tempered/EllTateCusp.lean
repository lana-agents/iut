/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Frobenioid.Tempered.EllTate

/-!
# `CuspDecompFix` for the Tate action: an exact reduction and a counterexample (MR18 T7c)

[EtTh] = S. Mochizuki, *The étale theta function and its Frobenioid-theoretic manifestations*
(`references/etth.txt`). [AbsAnab] = S. Mochizuki, *The absolute anabelian geometry of
hyperbolic curves* (`references/absanab.txt`). [SemiAnbd] = S. Mochizuki, *Semi-graphs of
anabelioids* (`references/semianbd.txt`).

`EllTate.CuspDecompFix hV W hVW ρ α` (the T7c debt "CuspSet = geometric cusps") says that for
every `i`, the subgroup `cuspDecomp i = N_{Π^tp}(I^tp_{W i})` of tfg (the normalizer of the
image in `Π^tp_X` of the inertia group of the place `W i ≥ V` of `Ω`) fixes the analytic cusp
`α i ∈ Cusp t` under `ρ`. This file settles what it means for the Tate action
`ρ = tateGalDeck σ hσ` (in particular for the genuine Galois part `σ = sigmaTemp` of
`tateGalDeckK`, which is an instance of `tateGalDeck`):

* **`cuspDecompFix_tateGalDeck_iff`** (proved, no hypothesis): `CuspDecompFix` for
  `tateGalDeck σ hσ` holds **iff** `cuspDecomp i ≤ ker tateDeck` for all `i`. It does not depend
  on `α` nor on `σ`: every cusp `±s^k` is fixed by `σ` (`σ` fixes `s`, `Cusp.gal_eq_self`),
  and `Deck t` acts freely on the cusps (`Deck.eq_one_of_smul_inr`).
* `piYddot_le_ker_tateDeck`, **`cuspDecompFix_tateGalDeck_of_le_piYddot`**: it suffices that
  `cuspDecomp i ≤ Π^tp_Ÿ = ker character₂` (tfg's `piYddot`).
* **`character_eq_one_of_cuspDecompFix_top`**, **`not_cuspDecompFix_tateGalDeck_top`**
  (proved): for the place `W i = ⊤` (the trivial valuation of `Ω`, which is not a cusp) the
  inertia group is trivial (`inertiaTempered_top`), so `cuspDecomp i = Π^tp_X`
  (`cuspDecomp_eq_top_of_eq_top`), and `CuspDecompFix` forces the `ℤ`-character `χ` of `Y` to be
  trivial. **So `CuspDecompFix` is false as soon as some `W i` is not a genuine cusp** (for Tate
  data with `χ ≠ 1`); tfg's `CuspSet` takes *arbitrary* places `W i ≥ V`, and the statement can
  only hold after restricting `W i` to places over the origin of `E`.

## What is still missing (not proved here; no published statement in this form)

For a place `W` of `Ω` over the origin of the Tate curve (`x ∉ W`), the inclusion
`N_{Π^tp_X}(I^tp_W) ≤ Π^tp_Ÿ` is what `CuspDecompFix` needs. It is not stated in [EtTh]. The
expected proof has two steps, neither formalised: (1) the normalizer of a cuspidal inertia
group is the decomposition group of the cusp, i.e. its stabilizer in the cusps of the universal
covering — for the profinite geometric group this is the commensurable terminality of cuspidal
inertia groups, [AbsAnab] Lemma 1.3.7 ("The subgroups `I_x^{(l)} ⊆ Δ_X^{(l)}`, `I_x ⊆ Δ_X` are
commensurably terminal"); for the tempered group cf. [SemiAnbd] Example 3.10's proof, (ii) ("The
decomposition groups of cusps in `Δ[□]_Σ` are commensurably terminal [cf. [Mzk3], Lemma
1.3.7]") — the tempered `Π^tp_X` and tfg's fibre-functor presentation of it are not covered
verbatim by either; (2) the origin splits completely in `Ÿ → X` over the base field (the fibre
`±s^ℤ` of `Ÿ_∞ = 𝔾_m^an` over `U ∈ q^ℤ`, cf. [EtTh] Prop 1.4 (i)), so the stabilizer of a cusp
of the universal covering lies in `Π^tp_Ÿ`. Step (1) also needs tfg's `inertiaTempered` to be the
genuine cuspidal inertia (nontrivial), which is not proved in tfg.
The *unrestricted* statement is possibly false at places `W` over the zero of `x − e` (tfg's `DoubleData` removes it from `X`, so it is a cusp
of tfg's `X`): there `√(x − e)` is ramified, and inertia elements moving it have
`tateDeck = −1`; this is not formalised either, but it shows that the restriction to the origin
is necessary.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace Iut.Frobenioid.BAn

open CategoryTheory TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.CompCusp
open TemperedFundamentalGroups.TateObject TemperedFundamentalGroups.CuspInertia

universe u

/-! ### The action of `GalDeck t` on the cusps -/

section Cusps

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {t : TateParameter K}

/-- **`σ` fixing `s` fixes every cusp**: the cusps are `±s^k`. -/
lemma Cusp.gal_eq_self {s : Kˣ} (hs : (s : K) ^ 2 = t.q) {σ : IsoAut t}
    (hσ : (σ : RingAut K) s = s) (α : Cusp t) : Cusp.gal σ α = α := by
  apply Subtype.ext
  apply Units.ext
  change (σ : RingAut K) (α.1 : K) = α.1
  obtain ⟨k, hk⟩ := α.2
  have h : ((α.1 : Kˣ) : K) ^ 2 = ((s : K) ^ k) ^ 2 := by
    rw [hk, ← hs, ← zpow_natCast, ← zpow_mul, ← zpow_natCast ((s : K) ^ k), ← zpow_mul,
      mul_comm]
  have hsk : (σ : RingAut K) ((s : K) ^ k) = (s : K) ^ k := by rw [map_zpow₀, hσ]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h' | h'
  · rw [h', hsk]
  · rw [h', map_neg, hsk]

/-- **`Deck t` acts freely on the cusps.** -/
lemma Deck.eq_one_of_smul_inr {c : Deck t} {β : Cusp t}
    (h : c • (Sum.inr β : EllPrime t) = Sum.inr β) : c = 1 := by
  have h' : (c : Kˣ) * β.1 = β.1 := congrArg Subtype.val (Sum.inr_injective h)
  exact Subtype.ext (mul_right_cancel (h'.trans (one_mul _).symm))

/-- **An element of `GalDeck t` whose Galois part fixes `s` fixes a cusp iff its deck part is
trivial.** -/
lemma galDeck_smul_inr_eq_iff {s : Kˣ} (hs : (s : K) ^ 2 = t.q) (x : GalDeck t)
    (hx : ((x.right : IsoAut t) : RingAut K) s = s) (β : Cusp t) :
    x • (Sum.inr β : EllPrime t) = Sum.inr β ↔ x.left = 1 := by
  have hg : galP x.right (Sum.inr β : EllPrime t) = Sum.inr β :=
    congrArg Sum.inr (Cusp.gal_eq_self hs hx β)
  rw [galDeck_smul_def, hg]
  refine ⟨Deck.eq_one_of_smul_inr, fun h => ?_⟩
  rw [h, one_smul]

end Cusps

/-! ### Inertia at the trivial place -/

section Top

variable {F : Type u} [Field F] {O : ValuationSubring F}
  {R : Type u} [CommRing R] [Algebra F R] {A : Type u} [Group A] [MulSemiringAction A R]
  {Ω : Type u} [Field Ω] [Algebra F Ω] [Algebra R Ω] [IsScalarTower F R Ω]
  {V : ValuationSubring Ω} (hV : V.comap (algebraMap F Ω) = O)

/-- At the trivial valuation `⊤` of `Ω` only `0` has valuation `< 1`. -/
lemma valuation_top_lt_one_iff (x : Ω) : (⊤ : ValuationSubring Ω).valuation x < 1 ↔ x = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]; exact zero_lt_one⟩
  by_contra hx
  have h1 := ((⊤ : ValuationSubring Ω).valuation_le_one_iff x⁻¹).2 trivial
  rw [map_inv₀] at h1
  have h0 : (⊤ : ValuationSubring Ω).valuation x ≠ 0 := by
    rwa [Ne, map_eq_zero]
  exact absurd ((inv_le_one₀ (pos_iff_ne_zero.2 h0)).1 h1 |>.trans_lt h) (lt_irrefl _)

/-- **The inertia group of the trivial place `⊤` is trivial.** -/
lemma inertiaGroup_top : inertiaGroup R (⊤ : ValuationSubring Ω) = ⊥ := by
  rw [eq_bot_iff]
  intro σ hσ
  rw [Subgroup.mem_bot]
  ext a
  have h := (mem_inertiaGroup.1 hσ).1 a trivial
  rw [valuation_top_lt_one_iff, sub_eq_zero] at h
  exact h

variable (O A) in
/-- **The tempered inertia group of `⊤` is trivial.** -/
lemma inertiaTempered_eq_bot_of_eq_top {W : ValuationSubring Ω} (hVW : V ≤ W) (hW : W = ⊤) :
    inertiaTempered (R := R) O A hV hVW = ⊥ := by
  subst hW
  rw [eq_bot_iff]
  rintro _ ⟨σ, rfl⟩
  have hσ : σ = 1 :=
    Subtype.ext (Subgroup.mem_bot.1 ((inertiaGroup_top (R := R) (Ω := Ω)).le σ.2))
  rw [hσ, map_one]
  exact Subgroup.one_mem _

variable {ι : Type u} (W : ι → ValuationSubring Ω) (hVW : ∀ i, V ≤ W i)

variable (O R A) in
/-- **At the trivial place, tfg's "decomposition group" is all of `Π^tp`** (the normalizer of
the trivial subgroup). -/
lemma cuspDecomp_eq_top_of_eq_top (i : ι) (hWi : W i = ⊤) :
    cuspDecomp O R A hV W hVW i = ⊤ := by
  rw [eq_top_iff]
  intro g _
  rw [cuspDecomp, Subgroup.mem_normalizer_iff,
    inertiaTempered_eq_bot_of_eq_top (R := R) O A hV (hVW i) hWi]
  intro h
  rw [Subgroup.mem_bot, Subgroup.mem_bot]
  constructor
  · rintro rfl; group
  · intro h1
    rw [mul_inv_eq_one, mul_eq_left] at h1
    exact h1

end Top

/-! ### `CuspDecompFix` for the Tate action -/

section Tate

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {t : TateParameter K}
  {F : Type u} [Field F] {O : ValuationSubring F}
  {R : Type u} [CommRing R] [Algebra F R] {A : Type u} [Group A]
  [MulSemiringAction A R] [Subsingleton A]
  {Ω : Type u} [Field Ω] [Algebra F Ω] [Algebra R Ω] [IsScalarTower F R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap F Ω) = O)
  [IsReduced R] (D : TateObject.DoubleData O R) (sΩ : Ω) (hsΩ : sΩ ^ 2 = algebraMap R Ω D.c)
  {ι : Type u} (W : ι → ValuationSubring Ω) (hVW : ∀ i, V ≤ W i)

/-- **`CuspDecompFix` for the Tate action, exactly**: it holds iff every `cuspDecomp i` lies in
the kernel of the deck part `tateDeck`; neither the cusps `α` nor the Galois part `σ` matter. -/
theorem cuspDecompFix_tateGalDeck_iff {s : Kˣ} (hs : (s : K) ^ 2 = t.q)
    (σ : temperedPi1 O R A V hV →* IsoAut t) (hσ : ∀ g, ((σ g : IsoAut t) : RingAut K) s = s)
    (α : ι → Cusp t) :
    CuspDecompFix hV W hVW (tateGalDeck V hV D sΩ hsΩ hs σ hσ) α ↔
      ∀ i, cuspDecomp O R A hV W hVW i ≤ (tateDeck V hV D sΩ hsΩ hs).ker := by
  refine forall_congr' fun i => ?_
  refine ⟨fun h g hg => ?_, fun h g hg => ?_⟩
  · exact MonoidHom.mem_ker.2 ((galDeck_smul_inr_eq_iff hs _ (hσ g) (α i)).1 (h g hg))
  · exact (galDeck_smul_inr_eq_iff hs _ (hσ g) (α i)).2 (MonoidHom.mem_ker.1 (h hg))

/-- `Π^tp_Ÿ = ker character₂` lies in the kernel of `tateDeck` (`tateDeck` factors through
`character₂`). -/
theorem piYddot_le_ker_tateDeck {s : Kˣ} (hs : (s : K) ^ 2 = t.q) :
    piYddot (A := A) D V hV sΩ hsΩ ≤ (tateDeck V hV D sΩ hsΩ hs).ker := by
  intro g hg
  rw [MonoidHom.mem_ker, tateDeck, MonoidHom.comp_apply, (MonoidHom.mem_ker).1 hg, map_one]

/-- **`CuspDecompFix` for the Tate action from `cuspDecomp i ≤ Π^tp_Ÿ`.** -/
theorem cuspDecompFix_tateGalDeck_of_le_piYddot {s : Kˣ} (hs : (s : K) ^ 2 = t.q)
    (σ : temperedPi1 O R A V hV →* IsoAut t) (hσ : ∀ g, ((σ g : IsoAut t) : RingAut K) s = s)
    (α : ι → Cusp t) (h : ∀ i, cuspDecomp O R A hV W hVW i ≤ piYddot (A := A) D V hV sΩ hsΩ) :
    CuspDecompFix hV W hVW (tateGalDeck V hV D sΩ hsΩ hs σ hσ) α :=
  (cuspDecompFix_tateGalDeck_iff V hV D sΩ hsΩ W hVW hs σ hσ α).2 fun i =>
    (h i).trans (piYddot_le_ker_tateDeck V hV D sΩ hsΩ hs)

/-- **`CuspDecompFix` at the trivial place kills `χ`**: if some `W i` is the trivial valuation
`⊤` (not a cusp), then `CuspDecompFix` for the Tate action forces `χ = 1`. -/
theorem character_eq_one_of_cuspDecompFix_top {s : Kˣ} (hs : (s : K) ^ 2 = t.q)
    (σ : temperedPi1 O R A V hV →* IsoAut t) (hσ : ∀ g, ((σ g : IsoAut t) : RingAut K) s = s)
    (α : ι → Cusp t) (hD : CuspDecompFix hV W hVW (tateGalDeck V hV D sΩ hsΩ hs σ hσ) α)
    (i : ι) (hWi : W i = ⊤) (g : temperedPi1 O R A V hV) :
    character (A := A) D.toData V hV g = 1 := by
  have hg : g ∈ (tateDeck V hV D sΩ hsΩ hs).ker :=
    (cuspDecompFix_tateGalDeck_iff V hV D sΩ hsΩ W hVW hs σ hσ α).1 hD i
      (by rw [cuspDecomp_eq_top_of_eq_top O R A hV W hVW i hWi]; exact Subgroup.mem_top g)
  have h := idx_tateDeck V hV D sΩ hsΩ hs g
  rw [(MonoidHom.mem_ker).1 hg, Deck.idx_one, zero_eq_neg] at h
  rw [← ofAdd_toAdd (character (A := A) D.toData V hV g), h, ofAdd_zero]

/-- **`CuspDecompFix` is false for an arbitrary family of places**: for Tate data with a
nontrivial `ℤ`-character, it fails as soon as one `W i` is the trivial place `⊤`. -/
theorem not_cuspDecompFix_tateGalDeck_top {s : Kˣ} (hs : (s : K) ^ 2 = t.q)
    (σ : temperedPi1 O R A V hV →* IsoAut t) (hσ : ∀ g, ((σ g : IsoAut t) : RingAut K) s = s)
    (α : ι → Cusp t) (hχ : ∃ g, character (A := A) D.toData V hV g ≠ 1) (i : ι)
    (hWi : W i = ⊤) :
    ¬ CuspDecompFix hV W hVW (tateGalDeck V hV D sΩ hsΩ hs σ hσ) α := fun hD => by
  obtain ⟨g, hg⟩ := hχ
  exact hg (character_eq_one_of_cuspDecompFix_top V hV D sΩ hsΩ W hVW hs σ hσ α hD i hWi g)

end Tate

end Iut.Frobenioid.BAn
