/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.ThetaGeomNontriv
import Iut.Multiradial.Kummer.Thm311iiicTors
import Iut.Multiradial.MonoTheta.EvalSectionPl
import Iut.Multiradial.MonoTheta.PsiGaussPiV
import Iut.Util.SkipPremiseIndex

/-!
# (dv) of IUT III Thm. 2.2 (ii) at `V^bad`: splitting by the zero-labelled evaluation sections
# (MR30 Phase I, WP-DV)

IUT III, Thm. 2.2 (ii) (`references/iut3.txt` l.3756–3758), the last of the objects on which
"the identity automorphism … is compatible … with … arbitrary automorphisms" (the clause that
Thm. 3.11 (iii)(c) invokes through (cR) of Cor. 2.3):

> (dv) the splittings `∞Ψ⊥_env(†D>)_v ↠ ∞Ψ_env(†D>)^μ_v` [cf. (av)] by means of restriction to
> zero-labeled evaluation points [cf. [IUTchII], Proposition 3.1, (i)].

IUT II, Cor. 2.8 (iii) (`references/iut2.txt` l.4915–4935): "suppose that `t` is taken to be the
zero element. Then … the second restriction operation discussed in (i) determines splittings
`M^{×μ}_TM((M^Θ_*)^γ) × {∞θ^ι_env((M^Θ_*)^γ)/M^μ_TM((M^Θ_*)^γ)}`"; the "second restriction
operation" of (i) is the restriction "to the decomposition groups `D_{t^δ,μ−}` of Corollary 2.4,
(ii), (c)" (l.4840–4846). The normalisation of `∞θ_env` that makes the zero-labelled restriction
torsion is [EtTh] Def. 1.9 (ii) ("standard type": the value at `√−1` is `±1`) and Rem. 5.10
("the monoid `(Θ̈(√−1)^{−1}·Θ̈)^ℕ`", `references/etth.txt` l.5834).

## What is constructed, and from which inputs (honesty requirement (1))

All at `v ∈ V^bad`, level `J = Π_v`, for WP-iii3's `∞Ψ_env = infPsiEnv hv h`
(`Kummer/ThetaLink3.lean`).

* `LimN.clsEvalTriv` (generic): evaluation of a class (functions `Π_Ÿ → μ_N` modulo coboundaries)
  at an element acting trivially on `μ_N` (coboundaries vanish there).
* **`thetaNormV hv h i hθ`** `= ∞θ_env · kumV(Θ̈(i))^{−1}`: MR14's theta classes divided by the
  Kummer class of the value `Θ̈(i)` (`i² = −1` in `K_v`) at the zero-labelled evaluation point;
  by definition. **`infPsiPerpNormV`** `= ⟨θ°⟩·∞Ψ^μ_env` (`perpOf`): the paper's `∞Ψ⊥_env` for the
  normalised theta (`∞Ψ⊥_env` of WP-iii3, `infPsiPerp`, uses the unnormalised `∞θ_env`, whose
  zero-labelled restriction is `κ(Θ̈(i))`, **not** torsion). That `θ° ∈ ∞Ψ_env`, i.e. that
  `Θ̈(i) ∈ O^×_{K_v}`, is **not** proved here; it is proved in WP-DV2 (`Kummer/Thm311iiicDv2.lean`,
  `thetaNormV_mem_infPsiEnv`, from `‖Θ̈(i)‖ = 1`, `EtaleTheta/ThetaUnitValue.lean`).
* The **zero-labelled evaluation sections** (`Kummer.DvSplitV`): for every level `j`, a finite
  `T ⊆ k̄`, and a **homomorphism** `s : Fix(T) →* Π^tp_Ÿ̲ ⊆ Π_v` (genuine `Π_v`, through
  `pivEquivTemp`) with `augV ∘ s = incl`, all of whose values are moved evaluation elements
  (`MovedEvalAtPl`) over one place `A₀` over a point `u₀` with `u₀^{2(j+1)} = i` of a finite
  extension `K'/K_v` (the evaluation point labelled `0` at level `j`; `evalPoint s i 0 = i`).
  Construction: WP-DV's `MonoTheta.evalSecZeroExtG_holds` (`MonoTheta/EvalSectionPl.lean`: the
  section of the place over the image of its decomposition group, `tempPlaceSection`, moved to the
  base point `Vv D v` along an adapted change of base point) — from `PivCountable`, `PivGalSurj`
  (changes of base point, `nonempty_fibreIso_V`; density, `tempDenseV_of_piv`).

## Results (honesty requirement (2))

`thm311iiicDvV` proves `Thm311iiicDvV hv h` (`∀ j, DvSplitV hv h j`) from `PivCountable`,
`PivGalSurj` and `ThetaYddCompatV` (`evalSecZeroV`: the section; `exists_decomp_perpNormV`,
`decomp_perpNormV_unique`: the decomposition; `dvSplitV`: assembly). Its clauses, and how each
holds:

1. `s` is a section of `augV` over `Fix(T)`, with values in `Π_Ÿ̲` (**proved**, above).
2. its values are moved evaluation elements over the zero-labelled point (**proved**, above).
3. **`θ°` restricts to `1` along `s` at level `j + 1`** (**proved**; the content): the value of
   MR14's theta class at `s(σ)` is `σ(β)/β` with `β^{j+1} = Θ̈(i)` (WP-PSI3/5's
   `thetaClassPull_movedEvalPl`: MR14's evaluation at the place, moved along the adapted change
   of base point), which is the value of the Kummer class of `Θ̈(i)`.
4. for `a ∈ K_v^×`, `kumV a` restricts along `s` to the Kummer cocycle of `a` (**formal**:
   `augV ∘ s = incl`).
5. **the splitting**: every `x ∈ ⟨θ°⟩·∞Ψ^μ_env` is `kumV(a)·θ°^k` with `a ∈ μ(K_v)`, `k ∈ ℕ`
   (decomposition: generic, **formal**; `∞Ψ^μ_env = kumV(μ(K_v))`: WP-GAP2, **proved**), the pair
   `(a, k)` is **unique** (**proved**: `θ°^k` is not a Kummer class for `k > 0`, from
   `ThetaGeomNontriv` (WP-F2, proved) since Kummer classes vanish at geometric elements; `kumV`
   injective, WP-KUMINJ), and the restriction of `x` along `s` equals that of its torsion part
   `kumV(a)` (**formal** from 3). So `x ↦ kumV(a)` is a well-defined splitting
   `⟨θ°⟩·∞Ψ^μ_env ↠ ∞Ψ^μ_env` (identity on `∞Ψ^μ_env`), and at level `j + 1` it is computed by
   restriction to the zero-labelled evaluation section.

## What this is not (precisely)

(WP-DV2, `Kummer/Thm311iiicDv2.lean`, adds: `θ° ∈ ∞Ψ_env`; one section for every finite set of
levels; invariance of the restriction under conjugation by `ker(augV) ∩ Π_Ÿ̲`. The points below
otherwise stand.)

* **Finite level, open subgroup**: the section exists for each level `j` separately (the adapted
  change of base point depends on `j`), on an open subgroup `Fix(T)` of `G_{K_v}` (`T` not
  explicit), and clause 3 is at level `j + 1` only; the passage to the limit over `N`, i.e. one
  section for all levels (the decomposition group of a point of `Ÿ̲` over `K_v`), is **not** done.
  The restriction at level `j + 1` does not determine the torsion part (only its Kummer character
  at level `j + 1` on `Fix(T)`); the splitting itself is defined algebraically (clause 5).
* **Conjugacy class**: the section is one choice (of the place `A₀`, the base point `V' ≤ A₀`,
  the adapted change of base point); the independence of the splitting of these choices
  (IUT II Cor. 2.8 (ii): "arbitrary `Δ^±_v`-conjugate") is not formalised.
* **Points over `K'`**: the evaluation point is over a finite extension `K'/K_v`, so the section
  is over `Fix(T) ⊆ G_{K'}`, not over all of `G_{K_v}` (over `K_v` the evaluation points are
  `K_v`-rational only if `ζ₈`-type conditions hold, WP-PSI5).
* **Normalisation**: `θ°` is normalised by dividing out `κ(Θ̈(i))`, i.e. by the same zero-labelled
  value (the paper's "standard type", [EtTh] Def. 1.9, normalises up to `±1`); the content of
  clause 3 is that the theta class *at the moved evaluation elements* equals this Kummer class,
  which is MR14's computation transported to the base point `Vv D v`, not a definition. That
  `θ° ∈ ∞Ψ_env` (`Θ̈(i)` a unit) is not proved, so `⟨θ°⟩·∞Ψ^μ_env` is a submonoid of the ambient
  `∏_N Cls_N`, not shown to lie in `∞Ψ_env`.
* `∞Ψ_env` over all open `J ⊆ Π_v` (WP-GAPJ has the torsion only), `ℚ_{≥0}`-exponents, the
  inversion automorphism `ι` (the paper's `∞θ^ι`), the compatibility with Cor. 1.12's splittings.
-/

noncomputable section

universe u

namespace Iut.EtaleTheta.Env.LimN

section Generic

variable {PX G : Type u} [Group PX] [Group G] {aug : PX →* G} {PYdd : Subgroup PX}
  {μ : ℕ+ → Type u} [∀ N, CommGroup (μ N)] {ψ : ∀ N, G →* MulAut (μ N)}

/-- **Evaluation of a class at an element acting trivially on `μ_N`**: coboundaries vanish at
`g`, so `f ↦ f(g)` is defined on classes (as `geomEval`, for `ψ(aug g) = id` in place of
`aug g = 1`). -/
def clsEvalTriv {N : ℕ+} (g : PYdd) (hg : ∀ z : μ N, ψ N (aug (g : PX)) z = z) :
    Cls aug PYdd ψ N →* μ N :=
  QuotientGroup.lift _ (Pi.evalMonoidHom (fun _ => μ N) g) (by
    rintro _ ⟨ζ, rfl⟩
    rw [MonoidHom.mem_ker]
    change ζ * (ψ N (aug (g : PX)) ζ)⁻¹ = 1
    rw [hg, mul_inv_cancel])

lemma clsEvalTriv_mk {N : ℕ+} (g : PYdd) (hg : ∀ z : μ N, ψ N (aug (g : PX)) z = z)
    (f : PYdd → μ N) : clsEvalTriv g hg (QuotientGroup.mk f : Cls aug PYdd ψ N) = f g := rfl

end Generic

section Perp

variable {Γ : Type*} [CommGroup Γ] {M : Submonoid Γ} {θ : Γ}

/-- **Elements of `⟨θ⟩·M^μ`**: every `x ∈ perpOf M θ` is `τ·θ^k` with `τ` torsion in `M`
(generic, formal). -/
lemma exists_of_mem_perpOf {x : Γ} (hx : x ∈ perpOf M θ) :
    ∃ τ ∈ torsionOf M, ∃ k : ℕ, x = τ * θ ^ k := by
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    rcases Set.mem_insert_iff.1 hy with rfl | hy
    · exact ⟨1, one_mem _, 1, by rw [pow_one, one_mul]⟩
    · exact ⟨y, hy, 0, by rw [pow_zero, mul_one]⟩
  | one => exact ⟨1, one_mem _, 0, by rw [pow_zero, mul_one]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨τ, hτ, k, rfl⟩ := hy
    obtain ⟨τ', hτ', k', rfl⟩ := hz
    exact ⟨τ * τ', mul_mem hτ hτ', k + k', by rw [pow_add, mul_mul_mul_comm]⟩

/-- **Uniqueness of `τ·θ^k`** when no positive power of `θ` lies in a subgroup `U` containing the
`τ`'s (generic). -/
lemma eq_of_mul_pow_eq {U : Subgroup Γ} (hθ : ∀ k : ℕ, 0 < k → θ ^ k ∉ U) {τ τ' : Γ}
    (hτ : τ ∈ U) (hτ' : τ' ∈ U) {k k' : ℕ} (h : τ * θ ^ k = τ' * θ ^ k') : τ = τ' ∧ k = k' := by
  have key : ∀ {a b : Γ} {m m' : ℕ}, a ∈ U → b ∈ U → a * θ ^ m = b * θ ^ m' → m' ≤ m → m = m' := by
    intro a b m m' ha hb hab hle
    by_contra hne
    have hlt : 0 < m - m' := Nat.sub_pos_of_lt (lt_of_le_of_ne hle (Ne.symm hne))
    refine hθ _ hlt ?_
    have e : θ ^ (m - m') = a⁻¹ * b := by
      have h1 : θ ^ m = θ ^ (m - m') * θ ^ m' := by rw [← pow_add, Nat.sub_add_cancel hle]
      rw [h1, ← mul_assoc] at hab
      have h2 := mul_right_cancel hab
      rw [← h2]
      group
    rw [e]
    exact mul_mem (inv_mem ha) hb
  have hk : k = k' := by
    rcases le_total k' k with hle | hle
    · exact key hτ hτ' h hle
    · exact (key hτ' hτ h.symm hle).symm
  subst hk
  exact ⟨mul_right_cancel h, rfl⟩

end Perp

/-- The value of a class at an element acting trivially is the value of its representative. -/
lemma _root_.Iut.EtaleTheta.Env.evalTriv_eq_repCocycle {P M : Type*} [Group P] [TopologicalSpace P]
    [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M] [MulDistribMulAction P M]
    (x : ContH1 P M) (g : P)
    (hg : ∀ m : M, g • m = m) : ContH1.evalTriv g hg x = repCocycle x g := by
  conv_lhs => rw [← mk_repCocycle x]
  rfl

section Hom

variable {G B : Type*} [CommGroup G] [CommGroup B]

/-- `φ(a·b⁻¹) = φ(a)` if `φ(b) = 1` (generic). -/
lemma map_mul_inv_of_eq_one (φ : G →* B) (a b : G) (hb : φ b = 1) : φ (a * b⁻¹) = φ a := by
  rw [map_mul, map_inv, hb, inv_one, mul_one]

/-- `φ((x·y^k)_N) = φ(x_N)` if `φ(y_N) = 1` (generic, families indexed by `N`). -/
lemma map_apply_mul_pow_of_eq_one {ι : Type*} {A : ι → Type*} [∀ n, CommGroup (A n)] (N : ι)
    (φ : A N →* B) (x y : ∀ n, A n) (hy : φ (y N) = 1) (k : ℕ) : φ ((x * y ^ k) N) = φ (x N) := by
  rw [Pi.mul_apply, Pi.pow_apply, map_mul, map_pow, hy, one_pow, mul_one]

end Hom

end Iut.EtaleTheta.Env.LimN

namespace Iut.Multiradial.MonoTheta

open Iut.EtaleTheta CurvesJacobian CurvesJacobian.Kummer CurvesJacobian.Cusp TateCurvesTheta

section ZeroPoint

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h12 : (12 : K) ≠ 0) {i : Kˣ}

/-- **`A₀` is a place over a point of a finite extension over the zero-labelled evaluation point
at level `j`** (a definition, a statement; as in `EvalSecZeroExtG`): there are a complete finite
extension `K'/K` and `u₀ ∈ K'^×` with `u₀^{2(j+1)} = i` (`evalPoint s i 0 = i`) such that `A₀`
lies over the Tate point `u₀` (`LiesOverExt`). -/
def ZeroPointPl (_hi : i ^ 2 = -1) (j : ℕ)
    (A₀ : ValuationSubring (FFClosure (curveE t.tateCurve))) : Prop :=
  ∃ (K' : Type u) (_ : NormedField K') (_ : NormedAlgebra K K') (_ : CompleteSpace K')
    (_ : IsUltrametricDist K') (_ : FiniteDimensional K K') (u₀ : K'ˣ)
    (_ : u₀ ^ (2 * (j + 1)) = unitsBC i) (hoff₀ : OffOrbit (t.bc K') u₀)
    (hψ₀ : evalTate (t.bc K') (twelve_ne_zero_bc h12) hoff₀
      (psiN (t.bc K').tateCurve (2 * (2 * (j + 1)))) ≠ 0),
    haveI : NeZero (2 * (2 * (j + 1))) := ⟨by omega⟩
    LiesOverExt h12 hoff₀ hψ₀ A₀

end ZeroPoint

end Iut.Multiradial.MonoTheta

namespace Iut.Multiradial.Kummer

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.Env.LimN Iut.Multiradial.PrimeStrip
open Iut.Multiradial.MonoTheta KummerTheory KummerTheory.Curve TateCurvesTheta
open TemperedFundamentalGroups (canonicalValuationSubring)
open NumberField CurvesJacobian CurvesJacobian.Kummer CurvesJacobian.Cusp

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

/-- **The normalised theta `θ° = ∞θ_env · kumV(Θ̈(i))^{−1}`** (a definition): MR14's theta classes
divided by the Kummer class of their value `Θ̈(i)` at the zero-labelled evaluation point. -/
def thetaNormV (h : ThetaYddCompatV hv) (i : (Kv D v)ˣ)
    (hθ : etaleTheta (tateS hv).t i ≠ 0) : ∀ N, ClsV hv N :=
  infTheta hv h * (kumV hv (Units.mk0 _ hθ))⁻¹

lemma thetaNormV_apply (h : ThetaYddCompatV hv) (i : (Kv D v)ˣ)
    (hθ : etaleTheta (tateS hv).t i ≠ 0) (N : ℕ+) :
    thetaNormV hv h i hθ N = infTheta hv h N * (kumV hv (Units.mk0 _ hθ) N)⁻¹ := rfl

/-- **`∞Ψ⊥_env` for the normalised theta**: the submonoid generated by `θ°` and `∞Ψ^μ_env`
(a definition; `perpOf`). -/
def infPsiPerpNormV (h : ThetaYddCompatV hv) (i : (Kv D v)ˣ)
    (hθ : etaleTheta (tateS hv).t i ≠ 0) : Submonoid (∀ N, ClsV hv N) :=
  perpOf (infPsiEnv hv h) (thetaNormV hv h i hθ)

/-- The level `j + 1` as an element of `ℕ+`. -/
abbrev lvl (j : ℕ) : ℕ+ := ⟨j + 1, Nat.succ_pos j⟩

set_option maxHeartbeats 2000000 in
-- the data of `D` in the types of the section and of the place are slow to unify
/-- **(dv) at level `j + 1`** (a definition, a statement; see the module docstring): for some
`i ∈ K_v` with `i² = −1` there are a zero-labelled evaluation section
`s : Fix(T) →* Π^tp_Ÿ̲ ⊆ Π_v` of `augV` (values: moved evaluation elements over a place `A₀` over
a point `u₀`, `u₀^{2(j+1)} = i`, of a finite extension of `K_v`), acting trivially on `μ_{j+1}`,
such that (3) `θ°` restricts to `1` along `s`, (4) `kumV a` restricts to the Kummer cocycle of `a`,
(5) every `x ∈ ⟨θ°⟩·∞Ψ^μ_env` is `kumV(a)·θ°^k`, `a ∈ μ(K_v)`, with the same restriction along `s`
as `kumV(a)`, and (6) `(a, k)` is unique. The statement records the values of `s` only as
`MovedEvalAtPl` (a base point `V' ≤ A₀`), not as members of the moved decomposition group of `A₀`,
although the construction does land there. -/
def DvSplitV (h : ThetaYddCompatV hv) (j : ℕ) : Prop :=
  ∃ (i : (Kv D v)ˣ) (hi : i ^ 2 = -1) (hθ : etaleTheta (tateS hv).t i ≠ 0)
    (T : Finset (kbar (Kv D v) (OmV D v))) (s : fixSub T →* piYddV hv),
    (∀ σ, augV hv (s σ : (Piv D v).carrier) = σ) ∧
    (∃ A₀ : ValuationSubring (FFClosure (curveE (tateS hv).t.tateCurve)),
      ZeroPointPl twelve_ne_zero_Kv hi j A₀ ∧
      ∀ σ, MovedEvalAtPl (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
        hgp_Xv_le (tateS hv).hC (Vv_comap D v) j A₀
        (pivEquivTemp D v hv (s σ : (Piv D v).carrier))) ∧
    ∃ htriv : ∀ σ (z : muV D v (lvl j)), psiV D v (lvl j) (augV hv (s σ : (Piv D v).carrier)) z = z,
      (∀ σ, clsEvalTriv (s σ) (htriv σ) (thetaNormV hv h i hθ (lvl j)) = 1) ∧
      (∀ (a : (Kv D v)ˣ) σ, clsEvalTriv (s σ) (htriv σ) (kumV hv a (lvl j)) =
        kummerCocycleK (j + 1) a (rootV D v (lvl j) a) (rootV_pow (lvl j) a) σ) ∧
      (∀ x ∈ infPsiPerpNormV hv h i hθ, ∃ a ∈ muKv D v, ∃ k : ℕ,
        x = kumV hv a * thetaNormV hv h i hθ ^ k ∧
        ∀ σ, clsEvalTriv (s σ) (htriv σ) (x (lvl j)) =
          clsEvalTriv (s σ) (htriv σ) (kumV hv a (lvl j))) ∧
      ∀ a ∈ muKv D v, ∀ a' ∈ muKv D v, ∀ k k' : ℕ,
        kumV hv a * thetaNormV hv h i hθ ^ k = kumV hv a' * thetaNormV hv h i hθ ^ k' →
          a = a' ∧ k = k'

/-- **Elements of `⟨θ°⟩·∞Ψ^μ_env`** (proved: generic decomposition `exists_of_mem_perpOf` and
WP-GAP2's `∞Ψ^μ_env = kumV(μ(K_v))`): every element is `kumV(a)·θ°^k` with `a ∈ μ(K_v)`. -/
theorem exists_decomp_perpNormV (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) (i : (Kv D v)ˣ) (hθ : etaleTheta (tateS hv).t i ≠ 0) :
    ∀ x ∈ infPsiPerpNormV hv h i hθ, ∃ a ∈ muKv D v, ∃ k : ℕ,
      x = kumV hv a * thetaNormV hv h i hθ ^ k := by
  intro x hx
  obtain ⟨τ, hτ, k, rfl⟩ := exists_of_mem_perpOf hx
  obtain ⟨a, ha, rfl⟩ := (SetLike.ext_iff.1 (infPsiTors_eq_map_kumV hv h hc hs) τ).1 hτ
  exact ⟨a, ha, k, rfl⟩

/-- **Uniqueness of the decomposition `kumV(a)·θ°^k`** (proved): no positive power of `θ°` is a
Kummer class — the Kummer classes vanish at geometric elements (`geomEval_kumHom`), so `θ°` and
`∞θ_env` agree there, and `∞θ_env^k` does not vanish at some geometric element (WP-F2's
`thetaGeomNontriv`) — and `kumV` is injective (WP-KUMINJ). -/
theorem decomp_perpNormV_unique (h : ThetaYddCompatV hv) (hc : PivCountable D v)
    (hs : PivGalSurj D v) (i : (Kv D v)ˣ) (hθ : etaleTheta (tateS hv).t i ≠ 0) :
    ∀ a ∈ muKv D v, ∀ a' ∈ muKv D v, ∀ k k' : ℕ,
      kumV hv a * thetaNormV hv h i hθ ^ k = kumV hv a' * thetaNormV hv h i hθ ^ k' →
        a = a' ∧ k = k' := by
  intro a _ a' _ k k' heq
  have hθk : ∀ k : ℕ, 0 < k → thetaNormV hv h i hθ ^ k ∉ (kumV hv).range := by
    intro k hk
    obtain ⟨N, g, hg, hne⟩ := thetaGeomNontriv hv h hc hs k hk
    have hU : ∀ u ∈ (kumV hv).range,
        ((geomEval g hg).comp (Pi.evalMonoidHom (fun N => ClsV hv N) N)) u = 1 := by
      rintro _ ⟨b, rfl⟩
      exact geomEval_kumHom (augV hv) (piYddV hv) (rootV D v) rootV_pow b N g hg
    refine pow_notMem_of_hom _ hU ?_
    have e := map_mul_inv_of_eq_one ((geomEval g hg).comp (Pi.evalMonoidHom (fun N => ClsV hv N) N))
      (infTheta hv h) (kumV hv (Units.mk0 _ hθ)) (hU _ ⟨_, rfl⟩)
    intro H
    exact hne ((congrArg (· ^ k) e).symm.trans H)
  obtain ⟨e1, e2⟩ := eq_of_mul_pow_eq hθk ⟨a, rfl⟩ ⟨a', rfl⟩ heq
  exact ⟨kumV_injective hv hc hs e1, e2⟩

set_option maxHeartbeats 4000000 in
-- unifying the generic statement with the data of `D` is slow
/-- **The zero-labelled evaluation section of `Π_v` at level `j`** (proved from `PivCountable`,
`PivGalSurj`; `MonoTheta.evalSecZeroExtG_holds` at the data of `D`, with `P = Π^tp_Ÿ̲`,
`T_E = {√(x − e)}` (`moved_mem_piYddTemp`), the changes of base point `nonempty_fibreIso_V` and the
density `pivTempDense_of_tempDenseV`, `tempDenseV_of_piv`). -/
theorem evalSecZeroV {i : (Kv D v)ˣ} (hi : i ^ 2 = -1) (h : ThetaYddCompatV hv)
    (hc : PivCountable D v) (hs : PivGalSurj D v) (j : ℕ) :
    EvalSecZeroExtG (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff hgp_Xv_le
      (tateS hv).hC (Vv_comap D v) hi (piYddTemp hv) h j :=
  evalSecZeroExtG_holds (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
    hgp_Xv_le (tateS hv).hC (Vv_comap D v) (DGv_HL D v)
    (fun V' hV' => nonempty_fibreIso_V V' hV' hc hs)
    (pivTempDense_of_tempDenseV (tempDenseV_of_piv hc hs) hc hs) hi (piYddTemp hv)
    {gammaV hv}
    (fun V' hV' ηF τ hτ => moved_mem_piYddTemp hv V' hV' ηF τ
      (hτ _ (Finset.mem_singleton_self _)))
    h j

set_option maxHeartbeats 12000000 in
-- not a loop: destructuring the section data at the concrete objects of `D` and the algebra on
-- `∏_N Cls_N` add up (measured: about 5 min on a loaded host); `rw` steps are avoided (their
-- closing `rfl` check unfolds the quotients)
/-- **(dv) at every level** (proved from `PivCountable D v`, `PivGalSurj D v` and the
`ThetaYddCompatV hv`; see the module docstring for what is and is not proved). -/
theorem dvSplitV (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v)
    (j : ℕ) : DvSplitV hv h j := by
  obtain ⟨i, hi⟩ := exists_sqrt_neg_one_Kv (D := D) (v := v)
  have hθ : etaleTheta (tateS hv).t i ≠ 0 := by
    simpa [evalPoint] using
      etaleTheta_evalPoint_ne_zero (t := (tateS hv).t) two_ne_zero (sv_sq hv) hi 0
  obtain ⟨K', iNF, iNA, iCS, iUD, iFD, u₀, hu₀, A₀, hoff₀, hψ₀, hlie₀, T, sec, hsec, hval⟩ :=
    evalSecZeroV hv hi h hc hs j
  have hP : ∀ σ, sec σ ∈ piYddTemp hv := fun σ => (hval σ).2.1
  -- the section in the genuine `Π_v`, with values in `Π_Ÿ̲`
  obtain ⟨s, hse⟩ : ∃ s : fixSub T →* piYddV hv,
      ∀ σ, pivEquivTemp D v hv (s σ : (Piv D v).carrier) = sec σ :=
    ⟨((pivEquivTemp D v hv).symm.toMulEquiv.toMonoidHom.comp sec).codRestrict (piYddV hv)
      fun σ => by
        change pivEquivTemp D v hv ((pivEquivTemp D v hv).symm (sec σ)) ∈ piYddTemp hv
        rw [ContinuousMulEquiv.apply_symm_apply]
        exact hP σ,
      fun σ => ContinuousMulEquiv.apply_symm_apply _ _⟩
  have haug : ∀ σ, augV hv (s σ : (Piv D v).carrier) = σ := fun σ => by
    change augTemp D v (pivEquivTemp D v hv (s σ : (Piv D v).carrier)) = σ
    rw [hse]
    exact hsec σ
  have htriv : ∀ σ (z : muV D v (lvl j)),
      psiV D v (lvl j) (augV hv (s σ : (Piv D v).carrier)) z = z := fun σ z => by
    obtain ⟨hγ, -, -⟩ := hval σ
    rw [haug, ← hsec σ]
    exact (act_augT_psiMu (DGv D v) (canonicalValuationSubring (Kv D v)) (Vv D v) (Vv_comap D v)
      (j + 1) (sec σ) z).trans (MovedEvalAtPl.smul_mu _ _ _ _ _ _ _ hγ z)
  -- (4) the Kummer classes along `s`
  have hkum : ∀ (a : (Kv D v)ˣ) σ, clsEvalTriv (s σ) (htriv σ) (kumV hv a (lvl j)) =
      kummerCocycleK (j + 1) a (rootV D v (lvl j) a) (rootV_pow (lvl j) a) σ := fun a σ => by
    change kummerCocycleK (j + 1) a (rootV D v (lvl j) a) (rootV_pow (lvl j) a)
      (augV hv (s σ : (Piv D v).carrier)) = _
    rw [haug]
  -- (3) the normalised theta along `s`
  have hnorm : ∀ σ, clsEvalTriv (s σ) (htriv σ) (thetaNormV hv h i hθ (lvl j)) = 1 := fun σ => by
    obtain ⟨_hγ, hPσ, hv0⟩ := hval σ
    refine (congrArg _ (thetaNormV_apply hv h i hθ (lvl j))).trans ?_
    simp only [map_mul, map_inv]
    refine mul_inv_eq_one.2 (Eq.trans ?_ (hkum _ σ).symm)
    have hα : ((rootV D v (lvl j) (Units.mk0 _ hθ) : kbar (Kv D v) (OmV D v)) : OmV D v) ^ (j + 1)
        = algebraMap (Kv D v) (OmV D v) (etaleTheta (tateS hv).t i) := by
      have e := congrArg (fun z : (kbar (Kv D v) (OmV D v))ˣ =>
        (((z : kbar (Kv D v) (OmV D v)) : OmV D v))) (rootV_pow (lvl j) (Units.mk0 _ hθ))
      simpa using e
    have hα0 : ((rootV D v (lvl j) (Units.mk0 _ hθ) : kbar (Kv D v) (OmV D v)) : OmV D v) ≠ 0 :=
      by simp
    have H := hv0 _ hα hα0
    have H2 : clsEvalTriv (s σ) (htriv σ) (infTheta hv h (lvl j)) =
        repCocycle (thetaClassV hv (j + 1) h) ⟨sec σ, hPσ⟩ := by
      change repCocycle (thetaClassV hv (j + 1) h)
        ⟨pivEquivTemp D v hv (s σ : (Piv D v).carrier), _⟩ = _
      exact congrArg _ (Subtype.ext (hse σ))
    refine H2.trans (Mu.ext (Units.ext ?_))
    refine Eq.trans ?_ (H.trans ?_)
    · exact congrArg (fun z => ((Mu.val z : (OmV D v)ˣ) : OmV D v))
        (evalTriv_eq_repCocycle _ _ _).symm
    · simp only [kummerCocycleK, val_muMap, val_kummerFun, Units.coe_map, MonoidHom.coe_coe,
        Units.val_div_eq_div_val, map_div₀]
      rfl
  refine ⟨i, hi, hθ, T, s, haug, ⟨A₀, ⟨K', iNF, iNA, iCS, iUD, iFD, u₀, hu₀, hoff₀, hψ₀, hlie₀⟩,
    fun σ => by simp only [hse]; exact (hval σ).1⟩, htriv, hnorm, hkum, ?_, ?_⟩
  · -- (5) the splitting
    intro x hx
    obtain ⟨a, ha, k, hx'⟩ := exists_decomp_perpNormV hv h hc hs i hθ x hx
    refine ⟨a, ha, k, hx', fun σ => ?_⟩
    exact (congrArg (fun y : ∀ N, ClsV hv N => clsEvalTriv (s σ) (htriv σ) (y (lvl j))) hx').trans
      (map_apply_mul_pow_of_eq_one (lvl j) (clsEvalTriv (s σ) (htriv σ)) _ _ (hnorm σ) k)
  · -- (6) uniqueness
    exact decomp_perpNormV_unique hv h hc hs i hθ

/-- **(dv) of IUT III Thm. 2.2 (ii) at `v ∈ V^bad`, at every finite level** (a definition, a
statement; the conjunct of `Thm311iii`): `DvSplitV hv h j` for every `j`. -/
def Thm311iiicDvV (h : ThetaYddCompatV hv) : Prop := ∀ j : ℕ, DvSplitV hv h j

/-- **`Thm311iiicDvV`** from `PivCountable D v`, `PivGalSurj D v` (and `ThetaYddCompatV`). -/
theorem thm311iiicDvV (h : ThetaYddCompatV hv) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    Thm311iiicDvV hv h :=
  dvSplitV hv h hc hs

end Iut.Multiradial.Kummer

-- the statements above are slow for Lean's premise-selection indexes (minutes each when the
-- `.olean` is written); see `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
