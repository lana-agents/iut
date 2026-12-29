/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import ContinuousKummerTheory.Curve.Kummer
import ContinuousKummerTheory.Kummer.Faithful
import Iut.LogLink.Split
import Iut.Multiradial.LogLink.Prop12
import Iut.ThetaLink.Gauss
import Iut.Wall.Rss

/-!
# The vertically coric splitting monoids `Ψ⊥_LGP` at `V^bad`, as Kummer classes (MR30 WP-PSI)

IUT III, Proposition 3.5 (`references/iut3.txt` l.5833–6000), (i): the vertically coric local
LGP-monoids `Ψ_LGP(n,◦HT^{D-Θ±ellNF})_v` are constructed from the `F`-prime-strips `F(n,◦D≻)_t`
associated to the labelled monoids `Ψ_cns(n,◦D≻)_t` of IUT II, Cor. 4.5 (iii), and there are
"Kummer isomorphisms of [collections of] monoids `Ψ_FLGP(n,mHT^{Θ±ellNF})_v ⥲
Ψ_LGP(n,◦HT^{D-Θ±ellNF})_v`". (ii)(c): "Write `Ψ⊥_FLGP(−)_v ⊆ Ψ_FLGP(−)_v`, […]
`Ψ⊥_LGP(−)_v ⊆ Ψ_LGP(−)_v` for the submonoids corresponding to these splittings […]. [Thus, the
subgroup of units of `Ψ⊥` consists of the `2l`-torsion subgroup of `Ψ` […]]".
IUT III, Theorem 3.11 (ii)(b) (l.9095–9100): "for `V^bad ∋ v`, isomorphisms of splitting monoids
`Ψ⊥_FLGP(n,mHT^{Θ±ellNF})_v ⥲ Ψ⊥_LGP(n,◦HT^{D-Θ±ellNF})_v`".

## What is constructed, and from which inputs

Throughout, `v ∈ V^non` (the results about units need `v ∈ V^bad`, hypothesis `hv`),
`Ω = \bar{ℚ}_p` with `K_v ⊆ Ω` through `ι` (`LogLink.algKv`), and `G_v` is read as
`Gal(Ω/K_v)` through WP-L's `LogLink.gvEquivKv : G_v ≃ Gal(\bar{ℚ}_p/K_v)`.

* **`HG v = H¹_cont(Gal(Ω/K_v), Ẑ(1))`** (continuous-kummer-theory's `ContH1`, `ZHatOne`) and the
  **Kummer map `kum v = kummerZHat : K_v^× → H¹(G_v, Ẑ(1))`**. **Proved:** `kum_injective`
  (`K_v` is Kummer-faithful: `kummerZHat_injective_iff` with
  `isTorallyKummerFaithful_padic` for the finite extension `K_v/ℚ_p`).
* **`gaussUnit v j = q_v^{(j+1)²}`** (`ThetaLink.gaussGen`, label `j + 1 ∈ F*_l` at the index
  `j`), **`perpUnits v = μ_{2l}(K_v) · (q_v^{j²})_j^ℕ ⊆ ∏_{j ∈ F*_l} K_v^×`**: the field-side
  splitting monoid `Ψ⊥_FLGP` (`D.qroot`; the same monoid as WP-RAW3's `Raw.perpAt`,
  `coe_mem_perpUnits`).
* **`gaussEt v = (κ(q_v^{j²}))_j`**, the étale-like Gaussian element (Kummer classes), and
  **`psiLGP v ⊆ ∏_{j ∈ F*_l} H¹(G_v, Ẑ(1))`**: the image of `perpUnits v` under the Kummer map
  in every component (`kumVec`). `mem_psiLGP_iff`: its elements are exactly
  `(c · γ_j^N)_j` with `c` a Kummer class of order dividing `2l` and `γ = gaussEt v`, i.e.
  `psiLGP v = κ(μ_{2l}) · γ^ℕ`.
* **`psiLGPEquiv v : perpUnits v ≃* psiLGP v`**, the Kummer isomorphism of splitting monoids of
  Thm 3.11 (ii)(b): it is the restriction of the Kummer map **by construction**
  (`psiLGPEquiv_apply`, `rfl`); that it is an isomorphism is **proved** from `kum_injective`.
* **`isUnit_psiLGP_iff`** (proved, `v ∈ V^bad`): the units of `psiLGP v` are exactly the
  diagonal Kummer classes of `μ_{2l}(K_v)` (the bracket of Prop. 3.5 (ii)(c) quoted above), from
  `‖q_v‖ < 1`. `perpUnits_norm_eq_one` (proved, `v ∈ V^bad`): an element of `Ψ⊥_FLGP` with a
  component in `O^×_{K_v}` is the diagonal of a root of unity (used for the roots-of-unity clause
  of Thm 3.11 (ii)(b), `Kummer/PsiLGPKummer.lean`).

**Inputs actually used.** `psiLGP v` depends on `D` only through `K_v` with
`ι : K_v → \bar{ℚ}_p`, the prime `l`, and `D.qroot` at the place of `K` over `v`; it does not
depend on any Hodge theater, strip or vertex of the log-theta-lattice (so it is "vertically
coric" **by construction**, not by a proof).

## Deviations and gaps (honest scope)

* **The Gaussian element is not obtained from the theta class.** In the paper the Gaussian
  monoids `Ψ_cns(n,◦D≻)_v` (IUT II, Cor. 3.5, Prop. 4.1, Cor. 4.5) are built from the étale theta
  class of `Π_v` (IUT II, Prop. 1.4) restricted along the evaluation sections at the labels
  `j ∈ F*_l` (IUT II, Cor. 2.4 (ii)(c)), so that `Ψ⊥_LGP` is computed from `Π_v` alone; the
  Kummer isomorphism of Thm 3.11 (ii)(b) then compares two independent constructions. Here
  `gaussEt v` is **defined** as the Kummer class of the field-side values `q_v^{j²}` (from
  `D.qroot`), so `psiLGPEquiv` is an isomorphism onto its own image, and the content of the
  comparison is only the injectivity of the Kummer map. What the library has towards the
  algorithm from `Π_v`: WP-B2c's `MonoTheta.thetaClassAtV_evalPoint` (the theta class of
  `X̲_v` at a base point `V'` lying over MR14's evaluation point labelled `a` is, on an open
  subgroup of the decomposition group of `V'` and mod `n`, the Kummer class of an `n`-th root of
  `s_v^{−a²}·Θ̈(√−1)`), and `ThetaLink.sqrtQ_zpow_neg_sq` (`s^{−(j+1)²} = (q_v^{(j+1)²})^{−ℓ}` for
  `s = q_v^ℓ`). The remaining gaps are precisely:
  (1) **base points**: the evaluation is computed at base points `V'` depending on `a`, not at
  the fixed base point `Vv D v` of `Π_v`; base-point independence of `thetaClassV` is not
  proved (WP-B2c), and `thetaClassV` itself exists only under WP-B0c's compatibility
  hypothesis `ThetaYddCompatV` (proved since, `thetaYddCompatV`);
  (2) **sections**: rational points over the evaluation points exist over `K_v` only given an
  `N`-th root `u ∈ K_v` of `s_v^a·√−1`, so genuine evaluation sections `G_v → Π_v` at all labels
  are not constructed (WP-B2c's `evalSecV` is for arbitrary rational points);
  (3) **the `l`-th root**: the evaluated value is `(q_v^{j²})^{−ℓ}·Θ̈(√−1)`; IUT's `Π_v` is the
  `l`-cover `X̿_v`, which yields `q_v^{j²}` itself; the repo's `Π_v` is `X̲_v` (WP-B0b), so only
  `γ^{−ℓ}` (after dividing by the label-`0` value, IUT II Cor. 3.5 (ii)) is accessible;
  (4) (closed by WP-PSI2) the identification of WP-B2c's `s_v` (a chosen `2l`-th root of the
  Tate parameter, to the power `ℓ`) with `q_v^ℓ` from `D.qroot` (they agree up to sign) is not
  formalised;
  (5) **coefficients**: `Ẑ(1)` is `lim_n μ_n(\bar{ℚ}_p)`, not the group-theoretic cyclotome of
  `Π_v` (the cyclotomic rigidity of the mono-theta environment, [EtTh] Cor. 2.19 (i), a debt of
  WP-B0b, is not used); and the classes live on `G_v` (the decomposition groups of the evaluation
  points), not on `Π_v`: inflation along `Π_v ↠ G_v` would need the surjectivity of
  `Π_v → G_v` at `V^bad` (debt H3, `PrimeStrip.PiToGQuotient`, not proved at `V^bad`).
* **WP-PSI2** (`Multiradial/PsiLGPTheta.lean`, `MonoTheta/GaussThetaV.lean`): gap (4) is
  closed (`PsiLGPTheta.svSign_sq`: `s_v = ±q_v^ℓ`, from the uniqueness of the Tate parameter),
  and `MonoTheta.thetaEvalKummer_gaussEt` proves that the theta class of `X̲_v`, on the open
  subgroup of the decomposition group of a base point over the evaluation point labelled `j + 1`
  that fixes the levels, is the pull-back (along any `K_v`-embedding `\bar{ℚ}_p → Ω_v`) of the
  mod-`n` reduction of `(κ(±1)^{j+1} · gaussEt_j^ℓ)^{−1} · κ(Θ̈(i))`; at the label `0` it is the
  pull-back of `κ(Θ̈(i))`. Gaps (1), (2), (3), (5) remain, as listed in the module docstring of
  `GaussThetaV.lean`; `gaussEt` is still **defined** from `D.qroot`.
* The splitting is the one of `Ψ⊥` (`μ_{2l} · γ^ℕ`), not of `∞Ψ⊥` (`ℚ_{≥0}`-exponents and all
  roots of unity), and only the units of `psiLGP` are computed (no `Ψ_LGP ⊇ Ψ⊥_LGP`, no
  `Ψ^×_LGP`).
-/

noncomputable section

namespace Iut.Multiradial.PsiLGP

open KummerTheory NumberField Iut.Multiradial.PrimeStrip

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv LogLink.algKv

variable {D : InitialThetaData.{0}} (v : Vnon D)

/-! ### The Kummer theory of `G_v` -/

/-- **`H¹_cont(G_v, Ẑ(1))`**, with `G_v` read as `Gal(\bar{ℚ}_p/K_v)` (`LogLink.gvEquivKv`) and
`Ẑ(1) = lim_n μ_n(\bar{ℚ}_p)`. -/
abbrev HG : Type :=
  ContH1 (PadicAlgCl (pv D v) ≃ₐ[Kv D v] PadicAlgCl (pv D v))
    (ZHatOne (Kv D v) (PadicAlgCl (pv D v)))

/-- **The Kummer map `K_v^× → H¹(G_v, Ẑ(1))`** (`kummerZHat`). -/
def kum : (Kv D v)ˣ →* HG v := kummerZHat (Kv D v) (PadicAlgCl (pv D v))

/-- **The Kummer map of `K_v` is injective** (proved): `K_v` is a finite extension of `ℚ_p`,
hence Kummer-faithful (`isTorallyKummerFaithful_padic`), and `kummerZHat_injective_iff`. -/
theorem kum_injective : Function.Injective (kum v) :=
  (kummerZHat_injective_iff (Kv D v) (PadicAlgCl (pv D v))).2
    ((isTorallyKummerFaithful_padic (pv D v)).of_finite (Kv D v)).isKummerFaithfulGm

/-- **The Kummer map in every component `j ∈ F*_l`.** -/
def kumVec : (Fin (Iut.Wall.nC D) → (Kv D v)ˣ) →* (Fin (Iut.Wall.nC D) → HG v) :=
  MonoidHom.compLeft (kum v) _

@[simp] lemma kumVec_apply (x : Fin (Iut.Wall.nC D) → (Kv D v)ˣ) (j : Fin (Iut.Wall.nC D)) :
    kumVec v x j = kum v (x j) := rfl

theorem kumVec_injective : Function.Injective (kumVec v) := fun _ _ h =>
  funext fun j => kum_injective v (congrFun h j)

/-! ### The field-side splitting monoid `Ψ⊥_FLGP = μ_{2l} · (q_v^{j²})^ℕ` -/

lemma gaussGen_ne_zero (j : Fin (Iut.Wall.nC D)) :
    Iut.ThetaLink.gaussGen D (D.V.sectFin v) j ≠ 0 :=
  pow_ne_zero _ (D.qroot_ne_zero _)

/-- **The Gaussian value `q_v^{(j+1)²}`** at the label `j + 1 ∈ F*_l` (`ThetaLink.gaussGen`). -/
def gaussUnit (j : Fin (Iut.Wall.nC D)) : (Kv D v)ˣ :=
  Units.mk0 (Iut.ThetaLink.gaussGen D (D.V.sectFin v) j) (gaussGen_ne_zero v j)

@[simp] lemma coe_gaussUnit (j : Fin (Iut.Wall.nC D)) :
    ((gaussUnit v j : (Kv D v)ˣ) : Kv D v) = Iut.ThetaLink.gaussGen D (D.V.sectFin v) j := rfl

/-- **The field-side splitting monoid `Ψ⊥_FLGP = μ_{2l}(K_v) · (q_v^{j²})_j^ℕ`** (IUT III,
Prop. 3.5 (ii)(c); IUT III, Def. 2.4 (i)), as families of units. -/
def perpUnits : Submonoid (Fin (Iut.Wall.nC D) → (Kv D v)ˣ) where
  carrier := {x | ∃ ζ : (Kv D v)ˣ, ζ ^ (2 * D.ℓ) = 1 ∧ ∃ N : ℕ, x = fun j => ζ * gaussUnit v j ^ N}
  mul_mem' := by
    rintro _ _ ⟨ζ, hζ, N, rfl⟩ ⟨ζ', hζ', N', rfl⟩
    refine ⟨ζ * ζ', by rw [mul_pow, hζ, hζ', one_mul], N + N', funext fun j => ?_⟩
    simp only [Pi.mul_apply, pow_add]
    exact mul_mul_mul_comm _ _ _ _
  one_mem' := ⟨1, one_pow _, 0, funext fun _ => by simp⟩

lemma mem_perpUnits_iff {x : Fin (Iut.Wall.nC D) → (Kv D v)ˣ} :
    x ∈ perpUnits v ↔ ∃ ζ : (Kv D v)ˣ, ζ ^ (2 * D.ℓ) = 1 ∧ ∃ N : ℕ,
      x = fun j => ζ * gaussUnit v j ^ N := Iff.rfl

lemma two_mul_ell_ne_zero : 2 * D.ℓ ≠ 0 :=
  mul_ne_zero two_ne_zero (by have := D.prime.five_le; change D.prime.ℓ ≠ 0; omega)

/-- **`perpUnits` is WP-RAW3's `Raw.perpAt`** (`LogLink.perpMonoid (2l)` of `gaussGen`): a family
of elements of `K_v` lies in the latter iff it is the family of values of an element of
`perpUnits v`. -/
theorem coe_mem_perpUnits (y : Fin (Iut.Wall.nC D) → Kv D v) :
    y ∈ Iut.LogLink.perpMonoid (2 * D.ℓ) (Iut.ThetaLink.gaussGen D (D.V.sectFin v)) ↔
      ∃ x ∈ perpUnits v, ∀ j, ((x j : (Kv D v)ˣ) : Kv D v) = y j := by
  constructor
  · rintro ⟨ζ, hζ, N, rfl⟩
    have hζ0 : ζ ≠ 0 := by
      rintro rfl
      rw [zero_pow (two_mul_ell_ne_zero (D := D))] at hζ
      exact zero_ne_one hζ
    refine ⟨fun j => Units.mk0 ζ hζ0 * gaussUnit v j ^ N,
      ⟨Units.mk0 ζ hζ0, Units.ext (by simpa using hζ), N, rfl⟩, fun j => ?_⟩
    simp
  · rintro ⟨x, ⟨ζ, hζ, N, rfl⟩, hx⟩
    refine ⟨(ζ : Kv D v), by rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one], N,
      funext fun j => ?_⟩
    rw [← hx j]
    simp

/-! ### The étale-like splitting monoid `Ψ⊥_LGP` -/

/-- **The étale-like Gaussian element** `γ = (κ(q_v^{j²}))_{j ∈ F*_l}`: the Kummer classes of the
Gaussian values. **Defined** from the field-side values (module docstring: it is not computed
from the theta class of `Π_v`). -/
def gaussEt : Fin (Iut.Wall.nC D) → HG v := fun j => kum v (gaussUnit v j)

/-- **The vertically coric splitting monoid `Ψ⊥_LGP(n,◦HT^{D-Θ±ellNF})_v ⊆ ∏_{j ∈ F*_l}
H¹(G_v, Ẑ(1))`** (IUT III, Prop. 3.5 (i), (ii)(c)), as the Kummer image of `Ψ⊥_FLGP`. Depends
on `D` only through `K_v ⊆ \bar{ℚ}_p`, `l` and `D.qroot` (module docstring). -/
def psiLGP : Submonoid (Fin (Iut.Wall.nC D) → HG v) := (perpUnits v).map (kumVec v)

/-- **`Ψ⊥_LGP = κ(μ_{2l}) · γ^ℕ`** (proved): its elements are exactly the families `(c · γ_j^N)_j`
with `c` a Kummer class of order dividing `2l` (by `kum_injective`, these are the classes of
`μ_{2l}(K_v)`) and `N ∈ ℕ`. -/
theorem mem_psiLGP_iff (y : Fin (Iut.Wall.nC D) → HG v) :
    y ∈ psiLGP v ↔ ∃ c ∈ Set.range (kum v), c ^ (2 * D.ℓ) = 1 ∧ ∃ N : ℕ,
      y = fun j => c * gaussEt v j ^ N := by
  constructor
  · rintro ⟨_, ⟨ζ, hζ, N, rfl⟩, rfl⟩
    refine ⟨kum v ζ, ⟨ζ, rfl⟩, by rw [← map_pow, hζ, map_one], N, funext fun j => ?_⟩
    simp [gaussEt]
  · rintro ⟨_, ⟨ζ, rfl⟩, hc, N, rfl⟩
    refine ⟨fun j => ζ * gaussUnit v j ^ N,
      ⟨ζ, kum_injective v (by rw [map_pow, hc, map_one]), N, rfl⟩, funext fun j => ?_⟩
    simp [gaussEt]

/-- **The Gaussian element lies in `Ψ⊥_LGP`.** -/
theorem gaussEt_mem : gaussEt v ∈ psiLGP v :=
  ⟨fun j => gaussUnit v j, ⟨1, one_pow _, 1, funext fun _ => by simp⟩, rfl⟩

/-- **The Kummer isomorphism of splitting monoids `Ψ⊥_FLGP ⥲ Ψ⊥_LGP`** (IUT III, Thm 3.11
(ii)(b)): the restriction of the Kummer map (by construction); bijective by `kum_injective`. -/
def psiLGPEquiv : perpUnits v ≃* psiLGP v :=
  Submonoid.equivMapOfInjective (perpUnits v) (kumVec v) (kumVec_injective v)

/-- `psiLGPEquiv` is the Kummer map in every component (**by construction**, `rfl`). -/
theorem psiLGPEquiv_apply (x : perpUnits v) (j : Fin (Iut.Wall.nC D)) :
    (psiLGPEquiv v x : Fin (Iut.Wall.nC D) → HG v) j = kum v ((x : Fin (Iut.Wall.nC D) → _) j) :=
  rfl

/-! ### Units of `Ψ⊥` at `V^bad` -/

variable {v}

lemma norm_gaussUnit_lt_one (hv : IsBadK D (D.V.sectFin v)) (j : Fin (Iut.Wall.nC D)) :
    ‖((gaussUnit v j : (Kv D v)ˣ) : Kv D v)‖ < 1 := by
  rw [coe_gaussUnit, Iut.ThetaLink.gaussGen, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (Iut.ThetaLink.norm_qroot_lt_one D hv) (by positivity)

lemma norm_root_of_unity {ζ : (Kv D v)ˣ} (hζ : ζ ^ (2 * D.ℓ) = 1) :
    ‖((ζ : (Kv D v)ˣ) : Kv D v)‖ = 1 := by
  have h : ((ζ : Kv D v)) ^ (2 * D.ℓ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, hζ, Units.val_one]
  have h2 := congrArg norm h
  rw [norm_pow, norm_one] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (two_mul_ell_ne_zero (D := D))).1 h2

/-- **At `v ∈ V^bad`, an element `ζ·γ^N` of `Ψ⊥_FLGP` with a component of norm `1` has
`N = 0`** (proved, from `‖q_v‖ < 1`). -/
theorem eq_zero_of_norm_eq_one (hv : IsBadK D (D.V.sectFin v)) {ζ : (Kv D v)ˣ}
    (hζ : ζ ^ (2 * D.ℓ) = 1) {N : ℕ} (j : Fin (Iut.Wall.nC D))
    (h : ‖((ζ * gaussUnit v j ^ N : (Kv D v)ˣ) : Kv D v)‖ = 1) : N = 0 := by
  by_contra hN
  rw [Units.val_mul, norm_mul, norm_root_of_unity hζ, one_mul, Units.val_pow_eq_pow_val,
    norm_pow] at h
  exact (pow_lt_one₀ (norm_nonneg _) (norm_gaussUnit_lt_one hv j) hN).ne h

/-- **The elements of `Ψ⊥_FLGP` with a unit component are the diagonals of `μ_{2l}`**
(proved, `v ∈ V^bad`). -/
theorem perpUnits_norm_eq_one (hv : IsBadK D (D.V.sectFin v)) {x : Fin (Iut.Wall.nC D) → (Kv D v)ˣ}
    (hx : x ∈ perpUnits v) (j : Fin (Iut.Wall.nC D)) (h : ‖((x j : (Kv D v)ˣ) : Kv D v)‖ = 1) :
    ∃ ζ : (Kv D v)ˣ, ζ ^ (2 * D.ℓ) = 1 ∧ x = fun _ => ζ := by
  obtain ⟨ζ, hζ, N, rfl⟩ := hx
  obtain rfl := eq_zero_of_norm_eq_one hv hζ j h
  exact ⟨ζ, hζ, funext fun _ => by simp⟩

/-- **The units of `Ψ⊥_FLGP` are the diagonals of `μ_{2l}(K_v)`** (proved, `v ∈ V^bad`). -/
theorem isUnit_perpUnits_iff (hv : IsBadK D (D.V.sectFin v)) (x : perpUnits v) :
    IsUnit x ↔ ∃ ζ : (Kv D v)ˣ, ζ ^ (2 * D.ℓ) = 1 ∧ (x : Fin (Iut.Wall.nC D) → (Kv D v)ˣ) =
      fun _ => ζ := by
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨ζ, hζ, N, hN⟩ := (u : perpUnits v).2
    obtain ⟨ζ', hζ', N', hN'⟩ := (↑u⁻¹ : perpUnits v).2
    have h1 : ((u : perpUnits v) : Fin (Iut.Wall.nC D) → (Kv D v)ˣ) *
        ((↑u⁻¹ : perpUnits v) : Fin (Iut.Wall.nC D) → (Kv D v)ˣ) = 1 := by
      rw [← Submonoid.coe_mul, Units.mul_inv, Submonoid.coe_one]
    rw [hN, hN'] at h1
    have j0 : Fin (Iut.Wall.nC D) := ⟨0, Iut.Wall.nC_pos D⟩
    have h2 := congrFun h1 j0
    simp only [Pi.mul_apply, Pi.one_apply] at h2
    have h3 : (ζ * ζ') * gaussUnit v j0 ^ (N + N') = 1 := by
      rw [pow_add, ← h2]
      exact mul_mul_mul_comm _ _ _ _
    have hζζ' : (ζ * ζ') ^ (2 * D.ℓ) = 1 := by rw [mul_pow, hζ, hζ', one_mul]
    have hsum := eq_zero_of_norm_eq_one hv hζζ' j0 (by rw [h3, Units.val_one, norm_one])
    have hN0 : N = 0 := by omega
    refine ⟨ζ, hζ, ?_⟩
    rw [hN, hN0]
    exact funext fun _ => by simp
  · rintro ⟨ζ, hζ, hx⟩
    refine ⟨⟨x, ⟨fun _ => ζ⁻¹, ⟨ζ⁻¹, by rw [inv_pow, hζ, inv_one], 0, funext fun _ => by simp⟩⟩,
      Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · change (x : Fin (Iut.Wall.nC D) → (Kv D v)ˣ) * (fun _ => ζ⁻¹) = 1
      rw [hx]
      exact funext fun _ => mul_inv_cancel ζ
    · change (fun _ => ζ⁻¹) * (x : Fin (Iut.Wall.nC D) → (Kv D v)ˣ) = 1
      rw [hx]
      exact funext fun _ => inv_mul_cancel ζ

/-- **The units of `Ψ⊥_LGP` are the diagonal Kummer classes of `μ_{2l}(K_v)`** (IUT III,
Prop. 3.5 (ii)(c): "the subgroup of units of `Ψ⊥` consists of the `2l`-torsion subgroup of
`Ψ`"; proved, `v ∈ V^bad`, via `psiLGPEquiv` and `isUnit_perpUnits_iff`). -/
theorem isUnit_psiLGP_iff (hv : IsBadK D (D.V.sectFin v)) (y : psiLGP v) :
    IsUnit y ↔ ∃ ζ : (Kv D v)ˣ, ζ ^ (2 * D.ℓ) = 1 ∧ (y : Fin (Iut.Wall.nC D) → HG v) =
      fun _ => kum v ζ := by
  obtain ⟨x, rfl⟩ := (psiLGPEquiv v).surjective y
  rw [MulEquiv.isUnit_map, isUnit_perpUnits_iff hv]
  refine exists_congr fun ζ => and_congr_right fun _ => ?_
  constructor
  · intro h
    funext j
    rw [psiLGPEquiv_apply, h]
  · intro h
    funext j
    apply kum_injective v
    rw [← psiLGPEquiv_apply, h]

end Iut.Multiradial.PsiLGP
