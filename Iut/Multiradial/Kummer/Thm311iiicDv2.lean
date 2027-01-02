/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.Env.ThetaTower
import Iut.EtaleTheta.ThetaUnitValue
import Iut.Multiradial.Kummer.Thm311iiicDv
import Iut.Util.SkipPremiseIndex

/-!
# (dv) of IUT III Thm. 2.2 (ii) at `V^bad` beyond a single finite level (MR30 Phase I, WP-DV2)

WP-DV (`Kummer/Thm311iiicDv.lean`, `Thm311iiicDvV`) proved, for each level `j` separately, a
homomorphic zero-labelled evaluation section `s : Fix(T) →* Π_Ÿ̲ ⊆ Π_v` of `augV` along which the
normalised theta `θ° = ∞θ_env · kumV(Θ̈(i))⁻¹` restricts to `1` at level `j + 1`, and the
algebraic splitting of `⟨θ°⟩·∞Ψ^μ_env`. It listed four things as not done:
(A) one section for all levels (the limit over `N`); (B) independence of the choices up to the
`Δ^±_v`-conjugacy of IUT II Cor. 2.8 (ii); (C) a section over all of `G_{K_v}`; (D) `θ° ∈ ∞Ψ_env`.
This file proves (D), a **finite-set-of-levels** form of (A) together with the compatibility of the
restrictions in `N`, and the invariance of the restriction under conjugation of the section by
**geometric elements of `Π_Ÿ̲`** (a part of (B)). (C) is not touched.

The paper statements: IUT III, Thm. 2.2 (ii) (`references/iut3.txt` l.3756–3758), "(dv) the
splittings `∞Ψ⊥_env(†D>)_v ↠ ∞Ψ_env(†D>)^μ_v` [cf. (av)] by means of restriction to zero-labeled
evaluation points [cf. [IUTchII], Proposition 3.1, (i)]"; IUT II, Cor. 2.8 (ii)
(`references/iut2.txt` l.4883–4890, the restriction to the decomposition groups `D_{t^δ,μ−}` is
considered up to "an arbitrary `Δ^±_v`-conjugate"); [EtTh] Def. 1.9 (ii) (`references/etth.txt`
l.1527–1531), "the unique value `∈ O^×_K` [cf. the value at `√−1` of the series representation of
`Θ̈` given in Proposition 1.4; Proposition 1.4, (ii)]".

## What is proved, and from which inputs (honesty requirement (1))

All at `v ∈ V^bad`, level `J = Π_v`, for WP-iii3's `∞Ψ_env = infPsiEnv hv h`.

* **(D) `Θ̈(i)` is a unit, so `θ° ∈ ∞Ψ_env`** (`thetaNormV_mem_infPsiEnv`, **proved**):
  `‖Θ̈(i)‖ = 1` (`EtaleTheta.norm_etaleTheta_sqrtNeg`, `ThetaUnitValue.lean`: `Θ̈(i) = i·θ(1)`,
  `θ(1) = 2 + R` with `‖R‖ ≤ ‖q‖ < 1`, and `‖2‖ = 1` at `V^bad`, `norm_two_Kv`), hence
  `kumV(Θ̈(i))⁻¹ ∈ M^×_TM ⊆ ∞Ψ_env` and `θ° = ∞θ_env · kumV(Θ̈(i))⁻¹ ∈ ∞Ψ_env`; therefore
  `⟨θ°⟩·∞Ψ^μ_env ⊆ ∞Ψ_env` (`infPsiPerpNormV_le`). Inputs: `norm_two_Kv` and `i² = −1` only
  (and the definitions of `∞Ψ_env`).
* **`θ°` is a compatible family in `N`** (`thetaNormV_mem_limSub`, **proved**): `∞θ_env` is
  (WP-iii2's `infTheta_mem_infPsiLim`) and so are the Kummer classes (`kumHom_mem_limSub`).
* **Restrictions are compatible in `N`** (`clsEvalTriv_clsTr`, generic, **by construction**: the
  evaluation of a function commutes with composing it with `μ_n → μ_m`); hence
  (`evalTriv_thetaNormV_of_dvd`, **proved** from the compatibility of `θ°`): if `θ°` restricts
  to `1` at an element `g` at level `n`, it restricts to `1` at `g` at every level `m ∣ n` (`g`
  acts trivially on `μ_m` if it does on `μ_n`: `triv_of_dvd`, from the surjectivity of
  `μ_n ↠ μ_m`, `transition_surjective`).
* **(A), finite-set-of-levels form** (`exists_evalSec_levels`, **proved** from `PivCountable`,
  `PivGalSurj`, `ThetaYddCompatV`): for every finite set `F` of levels there are `i`, a finite
  `T ⊆ k̄` and **one** homomorphic section `s : Fix(T) →* Π_Ÿ̲` of `augV` along which `θ°`
  restricts to `1` at every level `m ∈ F`: WP-DV's section at the level `∏_{m ∈ F} m`, and the
  compatibility above.
* **(B), geometric conjugates** (`conjSec`, `evalTriv_thetaNormV_conj`, `conjSec_dv`, **proved**;
  generic core `cocycle_conj`: a cocycle is invariant under conjugation by an element acting
  trivially, at an element acting trivially): for `δ ∈ Π_Ÿ̲` with `augV δ = 1`, the conjugate
  section `δ·s·δ⁻¹` is again a section of `augV` into `Π_Ÿ̲`, and the restriction of `θ°` (at every
  level where `s` acts trivially) along it equals that along `s`; in particular WP-DV's
  clause (3) holds for every such conjugate. Inputs: the cocycle property of MR14's theta
  cocycles (`isCocycle_thetaCocV`) and the factorisation of the Kummer cocycles through `augV`.

`Thm311iiicDv2V hv h` collects these three; `thm311iiicDv2V` proves it from `PivCountable`,
`PivGalSurj` (and `ThetaYddCompatV`, proved).

## What this is not (precisely)

* **(A) is not the limit over `N`.** The section depends on the finite set `F` (WP-DV's adapted
  change of base point fixes a finite set that grows with the level, so no single section is
  produced for all `N`); a projective system of sections, or the section of the decomposition group
  of one place over a compatible system of points of all levels, is **not** constructed.
  The domain `Fix(T)` also depends on `F`.
* **(B) is only conjugation by `Δ_Ÿ̲ = ker(augV) ∩ Π_Ÿ̲`**, not by `Δ^±_v` (geometric elements of
  `Π_v` outside `Π_Ÿ̲` move the theta class; the `±`-part is the inversion `ι`, not formalised), and
  it is not shown that sections obtained from **different choices** (place `A₀`, base point `V'`,
  adapted change of base point, `T`) are conjugate. The restriction of the Kummer classes `kumV a`
  along any section of `augV` is formal (it only depends on `augV ∘ s`).
* **(C)** the sections are over open subgroups `Fix(T) ⊆ G_{K'}`, not over `G_{K_v}`.
* The restriction of `θ°` at the level `m` only determines the Kummer character at level `m` on
  `Fix(T)`; the splitting itself is the algebraic one of WP-DV (clause 5 of `DvSplitV`).
-/

noncomputable section

universe u

namespace Iut.EtaleTheta.Env.LimN

section Generic

variable {PX G : Type u} [Group PX] [Group G] {aug : PX →* G} {PYdd : Subgroup PX}
  {μ : ℕ+ → Type u} [∀ N, CommGroup (μ N)] {ψ : ∀ N, G →* MulAut (μ N)}

/-- Conjugation by an element of trivial augmentation does not change the augmentation. -/
lemma aug_conj {δ : PYdd} (hδ : aug (δ : PX) = 1) (g : PYdd) :
    aug ((δ * g * δ⁻¹ : PYdd) : PX) = aug (g : PX) := by
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hδ, one_mul, inv_one, mul_one]

/-- An element acting trivially on `μ_N` still does so after conjugation by an element of trivial
augmentation. -/
lemma triv_conj {N : ℕ+} {δ : PYdd} (hδ : aug (δ : PX) = 1) {g : PYdd}
    (hg : ∀ z : μ N, ψ N (aug (g : PX)) z = z) :
    ∀ z : μ N, ψ N (aug ((δ * g * δ⁻¹ : PYdd) : PX)) z = z := by
  rw [aug_conj hδ]
  exact hg

/-- **A cocycle is invariant under conjugation by an element of trivial augmentation**, at an
element acting trivially (generic): `f(δgδ⁻¹) = f(δ)·f(g)·f(δ⁻¹) = f(g)`. -/
theorem cocycle_conj {N : ℕ+} {f : PYdd → μ N} (hf : IsCocycle (actDD aug (ψ N) PYdd) f)
    {δ : PYdd} (hδ : aug (δ : PX) = 1) {g : PYdd} (hg : ∀ z : μ N, ψ N (aug (g : PX)) z = z) :
    f (δ * g * δ⁻¹) = f g := by
  have hδa : ∀ z, actDD aug (ψ N) PYdd δ z = z := fun z => by
    change ψ N (aug (δ : PX)) z = z
    rw [hδ, map_one]
    rfl
  have hδg : ∀ z, actDD aug (ψ N) PYdd (δ * g) z = z := fun z => by
    change ψ N (aug ((δ * g : PYdd) : PX)) z = z
    rw [Subgroup.coe_mul, map_mul, hδ, one_mul]
    exact hg z
  have h1 : f 1 = 1 := by
    have e := hf 1 1
    rw [mul_one, map_one, MulAut.one_apply] at e
    exact mul_left_cancel (e.symm.trans (mul_one _).symm)
  have hinv : f δ * f δ⁻¹ = 1 := by
    have e := hf δ δ⁻¹
    rw [mul_inv_cancel, h1, hδa] at e
    exact e.symm
  rw [hf, hδg, hf, hδa, mul_comm (f δ) (f g), mul_assoc, hinv, mul_one]

/-- **The evaluation of the class of a cocycle is invariant under conjugation by an element of
trivial augmentation** (generic, from `cocycle_conj`). -/
theorem clsEvalTriv_conj_mk {N : ℕ+} {f : PYdd → μ N} (hf : IsCocycle (actDD aug (ψ N) PYdd) f)
    {δ : PYdd} (hδ : aug (δ : PX) = 1) (g : PYdd) (hg : ∀ z : μ N, ψ N (aug (g : PX)) z = z) :
    clsEvalTriv (δ * g * δ⁻¹) (triv_conj hδ hg) (QuotientGroup.mk f : Cls aug PYdd ψ N) =
      clsEvalTriv g hg (QuotientGroup.mk f : Cls aug PYdd ψ N) :=
  cocycle_conj hf hδ hg

/-- The same for classes of functions factoring through `aug` (**formal**). -/
theorem clsEvalTriv_conj_resAug {N : ℕ+} (κ : G → μ N) {δ : PYdd} (hδ : aug (δ : PX) = 1)
    (g : PYdd) (hg : ∀ z : μ N, ψ N (aug (g : PX)) z = z) :
    clsEvalTriv (δ * g * δ⁻¹) (triv_conj hδ hg)
        (QuotientGroup.mk (resAug aug PYdd κ) : Cls aug PYdd ψ N) =
      clsEvalTriv g hg (QuotientGroup.mk (resAug aug PYdd κ) : Cls aug PYdd ψ N) := by
  change κ (aug ((δ * g * δ⁻¹ : PYdd) : PX)) = κ (aug (g : PX))
  rw [aug_conj hδ]

/-- Two homomorphisms agreeing at `a` and `b` agree at `a·b⁻¹` (generic). -/
lemma map_mul_inv_congr {A B : Type*} [Group A] [Group B] (φ φ' : A →* B) (a b : A)
    (ha : φ a = φ' a) (hb : φ b = φ' b) : φ (a * b⁻¹) = φ' (a * b⁻¹) := by
  rw [map_mul, map_mul, map_inv, map_inv, ha, hb]

variable (r : ∀ {m n : ℕ+}, (m : ℕ) ∣ n → μ n →* μ m)
  (hr : ∀ {m n : ℕ+} (h : (m : ℕ) ∣ n) (g : G) (x : μ n), r h (ψ n g x) = ψ m g (r h x))

include hr in
/-- An element acting trivially on `μ_n` acts trivially on `μ_m`, `m ∣ n`, if `μ_n ↠ μ_m`. -/
lemma triv_of_dvd {m n : ℕ+} (h : (m : ℕ) ∣ n) (hs : Function.Surjective (r h)) {g : G}
    (hg : ∀ z : μ n, ψ n g z = z) : ∀ z : μ m, ψ m g z = z := by
  intro z
  obtain ⟨z', rfl⟩ := hs z
  rw [← hr, hg]

/-- **Evaluation commutes with the transitions** (generic, **by construction**). -/
lemma clsEvalTriv_clsTr {m n : ℕ+} (h : (m : ℕ) ∣ n) (g : PYdd)
    (hgn : ∀ z : μ n, ψ n (aug (g : PX)) z = z) (hgm : ∀ z : μ m, ψ m (aug (g : PX)) z = z)
    (c : Cls aug PYdd ψ n) :
    clsEvalTriv g hgm (clsTr aug PYdd ψ r hr h c) = r h (clsEvalTriv g hgn c) := by
  induction c using QuotientGroup.induction_on with
  | H f => rfl

end Generic

end Iut.EtaleTheta.Env.LimN

namespace Iut.Multiradial.Kummer

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN Iut.Multiradial.PrimeStrip
open Iut.Multiradial.MonoTheta KummerTheory KummerTheory.Curve TateCurvesTheta
open TemperedFundamentalGroups (canonicalValuationSubring)
open NumberField CurvesJacobian CurvesJacobian.Kummer CurvesJacobian.Cusp

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-! ### (D): `Θ̈(i)` is a unit, `θ° ∈ ∞Ψ_env` -/

/-- **`‖Θ̈(i)‖ = 1` at `v ∈ V^bad`** (proved; `norm_etaleTheta_sqrtNeg`, `‖2‖ = 1`). -/
theorem norm_thetaI {i : (Kv D v)ˣ} (hi : i ^ 2 = -1) : ‖etaleTheta (tateS hv).t i‖ = 1 :=
  norm_etaleTheta_sqrtNeg (tateS hv).t (norm_two_Kv hv) hi

/-- **`Θ̈(i) ∈ O^×_{K_v}`** (proved, from `norm_thetaI`). -/
theorem thetaI_mem_unitsSub {i : (Kv D v)ˣ} (hi : i ^ 2 = -1)
    (hθ : etaleTheta (tateS hv).t i ≠ 0) :
    ((Units.mk0 _ hθ : (Kv D v)ˣ) : Kv D v) ∈ canonicalValuationSubring (Kv D v) ∧
      (((Units.mk0 _ hθ)⁻¹ : (Kv D v)ˣ) : Kv D v) ∈ canonicalValuationSubring (Kv D v) := by
  have h1 := norm_thetaI hv hi
  refine ⟨(mem_canonical_iff _).2 (by simp [h1]), (mem_canonical_iff _).2 ?_⟩
  rw [Units.val_inv_eq_inv_val, norm_inv, Units.val_mk0, h1, inv_one]

/-- **`θ° ∈ ∞Ψ_env`** (proved): `kumV(Θ̈(i))⁻¹ ∈ M^×_TM` (`thetaI_mem_unitsSub`) and
`∞θ_env ∈ ∞Ψ_env`. -/
theorem thetaNormV_mem_infPsiEnv (h : ThetaYddCompatV hv) {i : (Kv D v)ˣ} (hi : i ^ 2 = -1)
    (hθ : etaleTheta (tateS hv).t i ≠ 0) : thetaNormV hv h i hθ ∈ infPsiEnv hv h := by
  have hk : (kumV hv (Units.mk0 _ hθ))⁻¹ ∈ infUnitKum hv :=
    inv_mem ⟨_, thetaI_mem_unitsSub hv hi hθ, rfl⟩
  exact mul_mem (infTheta_mem hv h) (le_envOf _ _ hk)

/-- **`⟨θ°⟩·∞Ψ^μ_env ⊆ ∞Ψ_env`** (proved, from `thetaNormV_mem_infPsiEnv`). -/
theorem infPsiPerpNormV_le (h : ThetaYddCompatV hv) {i : (Kv D v)ˣ} (hi : i ^ 2 = -1)
    (hθ : etaleTheta (tateS hv).t i ≠ 0) : infPsiPerpNormV hv h i hθ ≤ infPsiEnv hv h :=
  perpOf_le _ (thetaNormV_mem_infPsiEnv hv h hi hθ)

/-- **`θ°` is a compatible family in `N`** (proved: `infTheta_mem_infPsiLim`, WP-iii2, and
`kumHom_mem_limSub`). -/
theorem thetaNormV_mem_limSub (h : ThetaYddCompatV hv) (i : (Kv D v)ˣ)
    (hθ : etaleTheta (tateS hv).t i ≠ 0) :
    thetaNormV hv h i hθ ∈ limSub (fun {_ _} hmn => clsTrV hv hmn) :=
  mul_mem ((mem_limMonoid _).1 (infTheta_mem_infPsiLim hv h)).1
    (inv_mem (kumHom_mem_limSub (augV hv) (piYddV hv) (rootV D v) rootV_pow _))

/-! ### Compatibility of the restrictions in `N`; finite sets of levels -/

/-- An element of `Π_Ÿ̲` acting trivially on `μ_n` acts trivially on `μ_m`, `m ∣ n`. -/
lemma trivV_of_dvd {m n : ℕ+} (hmn : (m : ℕ) ∣ n) (g : piYddV hv)
    (hg : ∀ z : muV D v n, psiV D v n (augV hv (g : (Piv D v).carrier)) z = z) :
    ∀ z : muV D v m, psiV D v m (augV hv (g : (Piv D v).carrier)) z = z :=
  triv_of_dvd (fun {_ _} h => trV D v h) (fun h => trV_psiV h) hmn
    (transition_surjective hmn (NeZero.ne _)) hg

/-- **If `θ°` restricts to `1` at `g` at level `n`, it does at every level `m ∣ n`** (proved:
`thetaNormV_mem_limSub`, `clsEvalTriv_clsTr`). -/
theorem evalTriv_thetaNormV_of_dvd (h : ThetaYddCompatV hv) (i : (Kv D v)ˣ)
    (hθ : etaleTheta (tateS hv).t i ≠ 0) {m n : ℕ+} (hmn : (m : ℕ) ∣ n) (g : piYddV hv)
    (hg : ∀ z : muV D v n, psiV D v n (augV hv (g : (Piv D v).carrier)) z = z)
    (h1 : clsEvalTriv g hg (thetaNormV hv h i hθ n) = 1) :
    clsEvalTriv g (trivV_of_dvd hv hmn g hg) (thetaNormV hv h i hθ m) = 1 := by
  rw [← thetaNormV_mem_limSub hv h i hθ m n hmn, clsEvalTriv_clsTr _ _ hmn g hg, h1, map_one]

/-- **One zero-labelled evaluation section for a finite set of levels** (a definition, a
statement): for every finite set `F` of levels there are `i ∈ K_v` with `i² = −1`, a finite
`T ⊆ k̄` and a homomorphic section `s : Fix(T) →* Π_Ÿ̲ ⊆ Π_v` of `augV` along which `θ°`
restricts to `1` at every level `m ∈ F`. -/
def DvLevelsV (h : ThetaYddCompatV hv) : Prop :=
  ∀ F : Finset ℕ+, ∃ (i : (Kv D v)ˣ) (_ : i ^ 2 = -1) (hθ : etaleTheta (tateS hv).t i ≠ 0)
    (T : Finset (kbar (Kv D v) (OmV D v))) (s : fixSub T →* piYddV hv),
    (∀ σ, augV hv (s σ : (Piv D v).carrier) = σ) ∧
    ∀ m ∈ F, ∃ htriv : ∀ σ (z : muV D v m),
        psiV D v m (augV hv (s σ : (Piv D v).carrier)) z = z,
      ∀ σ, clsEvalTriv (s σ) (htriv σ) (thetaNormV hv h i hθ m) = 1

set_option maxHeartbeats 8000000 in
-- destructuring WP-DV's statement at the concrete objects of `D`
/-- **`DvLevelsV`** (proved from `PivCountable`, `PivGalSurj`; WP-DV's `dvSplitV` at the level
`∏_{m ∈ F} m` and `evalTriv_thetaNormV_of_dvd`). -/
theorem exists_evalSec_levels (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : DvLevelsV hv h := by
  intro F
  have hn0 : 0 < ∏ m ∈ F, (m : ℕ) := Finset.prod_pos fun m _ => m.pos
  obtain ⟨i, hi, hθ, T, s, haug, -, htriv, hnorm, -⟩ :=
    dvSplitV hv h hc hs ((∏ m ∈ F, (m : ℕ)) - 1)
  refine ⟨i, hi, hθ, T, s, haug, fun m hm => ?_⟩
  have hmn : (m : ℕ) ∣ (lvl ((∏ m ∈ F, (m : ℕ)) - 1) : ℕ+) := by
    change (m : ℕ) ∣ (∏ m ∈ F, (m : ℕ)) - 1 + 1
    rw [Nat.sub_add_cancel hn0]
    exact Finset.dvd_prod_of_mem _ hm
  exact ⟨fun σ => trivV_of_dvd hv hmn (s σ) (htriv σ),
    fun σ => evalTriv_thetaNormV_of_dvd hv h i hθ hmn (s σ) (htriv σ) (hnorm σ)⟩

/-! ### Conjugation by geometric elements of `Π_Ÿ̲` -/

set_option maxHeartbeats 1000000 in
-- unfolding `infTheta`, `kumV` to classes of cocycles at the concrete objects of `D`
/-- **The restriction of `θ°` is invariant under conjugation by `δ ∈ Π_Ÿ̲` with `augV δ = 1`**
(proved: `cocycle_conj` for MR14's theta cocycles, `isCocycle_thetaCocV`; the Kummer part factors
through `augV`). -/
theorem evalTriv_thetaNormV_conj (h : ThetaYddCompatV hv) (i : (Kv D v)ˣ)
    (hθ : etaleTheta (tateS hv).t i ≠ 0) (N : ℕ+) {δ : piYddV hv}
    (hδ : augV hv (δ : (Piv D v).carrier) = 1) (g : piYddV hv)
    (hg : ∀ z : muV D v N, psiV D v N (augV hv (g : (Piv D v).carrier)) z = z) :
    clsEvalTriv (δ * g * δ⁻¹) (triv_conj hδ hg) (thetaNormV hv h i hθ N) =
      clsEvalTriv g hg (thetaNormV hv h i hθ N) := by
  have e1 : clsEvalTriv (δ * g * δ⁻¹) (triv_conj hδ hg) (infTheta hv h N) =
      clsEvalTriv g hg (infTheta hv h N) :=
    clsEvalTriv_conj_mk (isCocycle_thetaCocV hv (N : ℕ) _) hδ g hg
  have e2 : clsEvalTriv (δ * g * δ⁻¹) (triv_conj hδ hg) (kumV hv (Units.mk0 _ hθ) N) =
      clsEvalTriv g hg (kumV hv (Units.mk0 _ hθ) N) :=
    clsEvalTriv_conj_resAug _ hδ g hg
  rw [thetaNormV_apply]
  exact map_mul_inv_congr _ _ _ _ e1 e2

/-- **The conjugate section `δ·s·δ⁻¹`** (a definition). -/
def conjSec (δ : piYddV hv) {T : Finset (kbar (Kv D v) (OmV D v))} (s : fixSub T →* piYddV hv) :
    fixSub T →* piYddV hv :=
  (MulAut.conj δ).toMonoidHom.comp s

lemma conjSec_apply (δ : piYddV hv) {T : Finset (kbar (Kv D v) (OmV D v))}
    (s : fixSub T →* piYddV hv) (σ : fixSub T) : conjSec hv δ s σ = δ * s σ * δ⁻¹ := rfl

/-- **(dv) along geometric conjugates of a section** (a definition, a statement): for every
section `s : Fix(T) →* Π_Ÿ̲` of `augV`, every level `N` at which `s` acts trivially on `μ_N` and
along which `θ°` restricts to `1`, and every `δ ∈ Π_Ÿ̲` with `augV δ = 1`, the conjugate
`δ·s·δ⁻¹` is a section of `augV` along which `θ°` restricts to `1` at level `N`. -/
def DvConjV (h : ThetaYddCompatV hv) : Prop :=
  ∀ (i : (Kv D v)ˣ) (hθ : etaleTheta (tateS hv).t i ≠ 0) (T : Finset (kbar (Kv D v) (OmV D v)))
    (s : fixSub T →* piYddV hv), (∀ σ, augV hv (s σ : (Piv D v).carrier) = σ) →
    ∀ (N : ℕ+) (htriv : ∀ σ (z : muV D v N), psiV D v N (augV hv (s σ : (Piv D v).carrier)) z = z),
    (∀ σ, clsEvalTriv (s σ) (htriv σ) (thetaNormV hv h i hθ N) = 1) →
    ∀ δ : piYddV hv, augV hv (δ : (Piv D v).carrier) = 1 →
      (∀ σ, augV hv (conjSec hv δ s σ : (Piv D v).carrier) = σ) ∧
      ∃ htriv' : ∀ σ (z : muV D v N),
          psiV D v N (augV hv (conjSec hv δ s σ : (Piv D v).carrier)) z = z,
        ∀ σ, clsEvalTriv (conjSec hv δ s σ) (htriv' σ) (thetaNormV hv h i hθ N) = 1

/-- **`DvConjV`** (proved, `evalTriv_thetaNormV_conj`). -/
theorem conjSec_dv (h : ThetaYddCompatV hv) : DvConjV hv h := by
  intro i hθ T s haug N htriv hnorm δ hδ
  refine ⟨fun σ => (aug_conj hδ (s σ)).trans (haug σ),
    fun σ => triv_conj hδ (htriv σ), fun σ => ?_⟩
  exact (evalTriv_thetaNormV_conj hv h i hθ N hδ (s σ) (htriv σ)).trans (hnorm σ)

/-! ### The statement -/

/-- **(dv) of IUT III Thm. 2.2 (ii) at `v ∈ V^bad`, WP-DV2 part** (a definition, a statement; a
companion conjunct of `Thm311iiicDvV`): (D) for every `i` with `i² = −1`, `‖Θ̈(i)‖ = 1`,
`θ° ∈ ∞Ψ_env`, `⟨θ°⟩·∞Ψ^μ_env ⊆ ∞Ψ_env`, and `θ°` is a compatible family in `N`; (A, finite
sets of levels) `DvLevelsV`; (B, geometric conjugates) `DvConjV`. -/
def Thm311iiicDv2V (h : ThetaYddCompatV hv) : Prop :=
  (∀ (i : (Kv D v)ˣ) (_ : i ^ 2 = -1) (hθ : etaleTheta (tateS hv).t i ≠ 0),
    ‖etaleTheta (tateS hv).t i‖ = 1 ∧ thetaNormV hv h i hθ ∈ infPsiEnv hv h ∧
      infPsiPerpNormV hv h i hθ ≤ infPsiEnv hv h ∧
      thetaNormV hv h i hθ ∈ limSub (fun {_ _} hmn => clsTrV hv hmn)) ∧
  DvLevelsV hv h ∧ DvConjV hv h

/-- **`Thm311iiicDv2V`** from `PivCountable D v`, `PivGalSurj D v` (and `ThetaYddCompatV`). -/
theorem thm311iiicDv2V (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    Thm311iiicDv2V hv h :=
  ⟨fun _ hi hθ => ⟨norm_thetaI hv hi, thetaNormV_mem_infPsiEnv hv h hi hθ,
      infPsiPerpNormV_le hv h hi hθ, thetaNormV_mem_limSub hv h _ hθ⟩,
    exists_evalSec_levels hv h hc hs, conjSec_dv hv h⟩

end Iut.Multiradial.Kummer

-- see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
