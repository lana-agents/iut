/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.PivTate
import Iut.Frobenioid.Tempered.EllTateCusp
import Iut.Frobenioid.Tempered.TateFrobK
import Iut.Frobenioid.Tempered.KbarCompletion

/-!
# Tempered Frobenioid data on the genuine `Π_v` at `v ∈ V^bad` (MR18 run 17, T10)

MR18's B-an tempered Frobenioid data `radDataL` (`EllDescent.lean`) only need an action
`γ : G →* GalDeck t` of the group `G` on `Ÿ_∞ = 𝔾_m^an` that is defined over the base field
(`IsLRat`). `TateFrobK.lean` builds it on tfg's Tate objects from `character₂`, which does not
exist for `X̲_v` (tfg's `DoubleData` needs `x − e ∈ R^×`). This file builds it on the genuine
`Π_v` from the characters of `PivTate.lean`:

* `galDeckOfChar ψ σ`: `g ↦ ((−1)^{ε(g)} s^{−χ(g)}, σ(g))` for any `ψ = (χ, ε) : G →* ℤ × ℤ/2`
  and Galois part `σ` fixing `s` (the formula of `tateGalDeck`, with `ψ` in place of
  `character₂`), `isLRat_galDeckOfChar`;
* `tateParamK`: the Tate parameter `q_v` of `X̲_v` in an analytic field `𝕂 ⊇ K_v`;
* `tempFrobVK`: the tempered Frobenioid data on `Π_v` (`G = (Piv D v).carrier`) with
  `ψ = psiV` (graph character and `√(x − e)`-character of `X̲_v`) and `σ = sigmaTemp ∘ (Π_v ≃ Π^tp)`
  (the Galois action of `Π_v → G_{K_v}` extended isometrically to `𝕂`), for any analytic field
  `𝕂` as below, `tempFrobVK_isFrobenioid`;
* **`tempFrobV`**: `tempFrobVK` for `𝕂 = 𝕂_v` the completion of `k̄_v` (`CKv D v`, built in
  `KbarCompletion.lean`), with no analytic parameter left (`valueGroupRat_CKv`: `ValueGroupRat`
  holds for `𝕂_v` since the values of `K_v^×` are `N(v)^ℤ`), `tempFrobV_isFrobenioid`.

**Superseded as the genuine tempered slot (WP-H2d).** `AutRigid` fails for `tempFrobV` given a
trivial centre of `Π_v` (PR #67, `TempDeckAut.lean`). The genuine slot `tempSlotV`
(`Theater/HT.lean`) now uses the faithful model `tempFrobVF` (`FaithfulTempFrob.lean`).

**Analytic setup.** As in `TateGalSigma`/`TateFrobK`, `tempFrobVK` takes a complete
nonarchimedean field `𝕂` with an isometric `K_v`-algebra structure, a dense `K_v`-embedding
`ι : k̄ → 𝕂` of the algebraic closure of `K_v` in `Ω`, and `ValueGroupRat` (values of `𝕂` in
`‖q_v‖^ℚ`). `PadicEmbed`'s `ℂ_p` does not fit directly: the norm of `adicCompletion` is
`|·|_p^{[K_v : ℚ_p]}`, so `K_v → ℂ_p` is not isometric. The intended instance is the completion
of `k̄` with the spectral norm (Mathlib `spectralNorm.normedField`); `tempFrobV` uses it.
-/

namespace Iut.Multiradial.PrimeStrip

open NumberField TemperedFundamentalGroups Pi1.Orbifold Iut.Anabelian TateCurvesTheta
  Iut.Frobenioid Iut.Frobenioid.BAn KummerTheory.Curve
open scoped Valued

noncomputable section

universe u

/-! ### The Galois × deck action from a character `ψ = (χ, ε)` -/

section Generic

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  {t : TateParameter K} {G : Type u} [Group G]

/-- **The Galois × deck action of `G` from `ψ = (χ, ε)`**: `g ↦ ((−1)^ε s^{−χ}, σ g)`. -/
def galDeckOfChar {s : Kˣ} (hs : (s : K) ^ 2 = t.q)
    (ψ : G →* Multiplicative ℤ × Multiplicative (ZMod 2)) (σ : G →* IsoAut t)
    (hσ : ∀ g, ((σ g : IsoAut t) : RingAut K) s = s) : G →* GalDeck t where
  toFun g := ⟨(tateDeckOfChar hs).comp ψ g, σ g⟩
  map_one' := SemidirectProduct.ext (map_one _) (map_one _)
  map_mul' g h := SemidirectProduct.ext (by
      rw [SemidirectProduct.mul_left, map_mul]
      change _ = _ * galOnDeck t (σ g) (tateDeckOfChar hs _)
      rw [gal_tateDeckOfChar hs (hσ g)]
      rfl) (map_mul σ g h)

lemma galDeckOfChar_left {s : Kˣ} (hs : (s : K) ^ 2 = t.q)
    (ψ : G →* Multiplicative ℤ × Multiplicative (ZMod 2)) (σ : G →* IsoAut t)
    (hσ : ∀ g, ((σ g : IsoAut t) : RingAut K) s = s) (g : G) :
    (galDeckOfChar hs ψ σ hσ g).left = tateDeckOfChar hs (ψ g) := rfl

lemma galDeckOfChar_right {s : Kˣ} (hs : (s : K) ^ 2 = t.q)
    (ψ : G →* Multiplicative ℤ × Multiplicative (ZMod 2)) (σ : G →* IsoAut t)
    (hσ : ∀ g, ((σ g : IsoAut t) : RingAut K) s = s) (g : G) :
    (galDeckOfChar hs ψ σ hσ g).right = σ g := rfl

/-- **`g` fixes a cusp of `Ÿ_∞` under `galDeckOfChar` iff its deck part `(−1)^ε s^{−χ}` is
trivial** (`galDeck_smul_inr_eq_iff`; independent of the cusp). The analogue at `Π_v` of
`cuspDecompFix_tateGalDeck_iff`: a cusp decomposition group fixes its analytic cusp iff it lies
in the kernel of `tateDeckOfChar ∘ ψ`. -/
lemma galDeckOfChar_smul_inr_eq_iff {s : Kˣ} (hs : (s : K) ^ 2 = t.q)
    (ψ : G →* Multiplicative ℤ × Multiplicative (ZMod 2)) (σ : G →* IsoAut t)
    (hσ : ∀ g, ((σ g : IsoAut t) : RingAut K) s = s) (g : G) (β : Cusp t) :
    galDeckOfChar hs ψ σ hσ g • (Sum.inr β : EllPrime t) = Sum.inr β ↔
      tateDeckOfChar hs (ψ g) = 1 :=
  galDeck_smul_inr_eq_iff hs _ (hσ g) β

variable {k : Type u} [NontriviallyNormedField k] [NormedAlgebra k K]

/-- **The action is defined over `k`** when `s ∈ k` and `σ` fixes `k`. -/
theorem isLRat_galDeckOfChar [TopologicalSpace G] [IsTopologicalGroup G] {s : Kˣ}
    (hs : (s : K) ^ 2 = t.q) {s₀ : k} (hs₀ : algebraMap k K s₀ = s)
    (ψ : G →* Multiplicative ℤ × Multiplicative (ZMod 2)) (σ : G →* IsoAut t)
    (hσ : ∀ g, ((σ g : IsoAut t) : RingAut K) s = s)
    (hσk : ∀ g, ((σ g : IsoAut t) : RingAut K) ∈ galL (algebraMap k K)) :
    IsLRat (algebraMap k K) (galDeckOfChar hs ψ σ hσ) := fun g =>
  ⟨hσk g, tateDeckOfChar_mem_range hs hs₀ _⟩

end Generic

/-! ### The genuine data at `v ∈ V^bad` -/

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)} (hv : v ∈ D.VBad)

section Field

variable (K : Type) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
  [NormedAlgebra (Kv D v) K]

/-- **The Tate parameter `q_v` of `X̲_v` in `𝕂`.** -/
def tateParamK : TateParameter K where
  q := Units.map (algebraMap (Kv D v) K).toMonoidHom (qv D v hv)
  norm_lt_one := by
    rw [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, norm_algebraMap']
    exact (tateS hv).t.norm_lt_one

/-- `s_v ∈ 𝕂^×`. -/
def svK : Kˣ := Units.map (algebraMap (Kv D v) K).toMonoidHom (sv hv)

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma svK_sq : ((svK hv K : Kˣ) : K) ^ 2 = (tateParamK hv K).q := by
  change algebraMap (Kv D v) K (sv hv) ^ 2 = algebraMap (Kv D v) K (qv D v hv)
  rw [← map_pow, sv_sq_val]

omit [CompleteSpace K] [IsUltrametricDist K] in
lemma exists_q₀ : ∃ q₀ : Kv D v, algebraMap (Kv D v) K q₀ = (tateParamK hv K).q :=
  ⟨qv D v hv, rfl⟩

variable {K} {ι : KummerTheory.Curve.kbar (Kv D v) (Genuine.Ω (Xv D v).E) →ₐ[Kv D v] K}
  (hι : DenseRange ι)

/-- **The Galois part `Π_v → IsoAut`**: `Π_v ≃ Π^tp → G_{K_v}` extended isometrically to `𝕂`. -/
def sigmaV : (Piv D v).carrier →* IsoAut (tateParamK hv K) :=
  (sigmaTemp (DGv D v) _ (Vv D v) (Vv_comap D v) hι (exists_q₀ hv K)).comp
    (pivEquivTemp D v hv).toMulEquiv.toMonoidHom

lemma sigmaV_algebraMap (g : (Piv D v).carrier) (a : Kv D v) :
    ((sigmaV hv hι g : IsoAut (tateParamK hv K)) : RingAut K) (algebraMap (Kv D v) K a) =
      algebraMap (Kv D v) K a :=
  sigmaTemp_algebraMap hι (exists_q₀ hv K) _ a

lemma sigmaV_s (g : (Piv D v).carrier) :
    ((sigmaV hv hι g : IsoAut (tateParamK hv K)) : RingAut K) (svK hv K) = svK hv K :=
  sigmaV_algebraMap hv hι g _

/-- **The Galois × deck action of `Π_v` on `Ÿ_∞`** from `ψ_v = (χ_v, ε_v)`. -/
def galDeckV : (Piv D v).carrier →* GalDeck (tateParamK hv K) :=
  galDeckOfChar (svK_sq hv K) (psiV hv) (sigmaV hv hι) (sigmaV_s hv hι)

theorem isLRat_galDeckV : IsLRat (algebraMap (Kv D v) K) (galDeckV hv hι) :=
  isLRat_galDeckOfChar (svK_sq hv K) (s₀ := (sv hv : Kv D v)) rfl _ _ _ fun g =>
    ⟨((sigmaV hv hι g : IsoAut (tateParamK hv K))).2.1, sigmaV_algebraMap hv hι g⟩

/-- **The tempered Frobenioid data on the genuine `Π_v`** at `v ∈ V^bad` (unramified layer,
`B₀` = log-meromorphic functions on `Ÿ_∞` defined over `K_v`), from the characters of `X̲_v`, for
an analytic field `𝕂` (see `tempFrobV` for `𝕂 = 𝕂_v`). -/
abbrev tempFrobVK (hval : ValueGroupRat (tateParamK hv K)) :
    TemperedFrobenioidData (Piv D v).carrier :=
  radDataL (algebraMap (Kv D v) K) norm_algebraMap_k (galDeckV hv hι) (svK hv K) hval
    (svK_sq hv K) (isLRat_galDeckV hv hι)

theorem tempFrobVK_isFrobenioid (hval : ValueGroupRat (tateParamK hv K)) :
    IsFrobenioid (Model.toElem (tempFrobVK hv hι hval).Φ₀ (tempFrobVK hv hι hval).B₀
      (tempFrobVK hv hι hval).div₀) :=
  radDataL_isFrobenioid _ hval _ _

end Field

/-! ### The analytic field `𝕂_v` = the completion of `k̄_v` -/

variable (D v) in
/-- **`𝕂_v`**: the completion of the algebraic closure `k̄_v` of `K_v` in `Ω` for the spectral
norm (`KbarCompl`). -/
abbrev CKv : Type := KbarCompl (Kv D v) (Genuine.Ω (Xv D v).E)

/-- **`ValueGroupRat` for `𝕂_v`**: the values of `𝕂_v^×` lie in `‖q_v‖^ℚ`. -/
theorem valueGroupRat_CKv : ValueGroupRat (tateParamK hv (CKv D v)) :=
  valueGroupRat_kbarCompl _ (q₀ := (qv D v hv : Kv D v)) rfl
    (adicCompletion_logb_rat _ (q_ne_zero hv) (tateS hv).t.norm_lt_one)

/-- **The tempered Frobenioid data on the genuine `Π_v`** at `v ∈ V^bad` (unramified layer,
`B₀` = log-meromorphic functions on `Ÿ_∞` defined over `K_v`), from the characters of `X̲_v`,
over `𝕂_v` = the completion of `k̄_v` (no analytic parameter). -/
abbrev tempFrobV : TemperedFrobenioidData (Piv D v).carrier :=
  tempFrobVK hv (denseRange_kbarToCompl (Kv D v) (Genuine.Ω (Xv D v).E)) (valueGroupRat_CKv hv)

theorem tempFrobV_isFrobenioid :
    IsFrobenioid (Model.toElem (tempFrobV hv).Φ₀ (tempFrobV hv).B₀ (tempFrobV hv).div₀) :=
  tempFrobVK_isFrobenioid hv _ _

/-! ### `ActCompat` at the genuine `Π_v` -/

/-- **`ActCompat` at the genuine `Π_v`** (`v ∈ V^bad`, over `𝕂_v`): the action of `Π_v` on
`Mero 𝕂_v` through `galDeckV` and its action on the elliptic prime set `ℤ ⊕ Cusps` are compatible
(log-meromorphic radicals go to log-meromorphic radicals, `div(g • y) = div(y) ∘ g⁻¹`).

This is a *specialisation*, nothing new is proved: `actCompat_galDeck` (`EllGal.lean`) is a
theorem for every `γ : G →* GalDeck t`, here `γ = galDeckV`; `radDataL` already applies it inside
`tempFrobV`. It depends on `Π_v` only through the homomorphism `galDeckV` (the characters `ψ_v`
and the Galois part `sigmaV`). -/
theorem actCompat_tempFrobV :
    ActCompat (tateParamK hv (CKv D v)) (svK hv (CKv D v))
      ((galDeckPerm _).comp
        (galDeckV hv (denseRange_kbarToCompl (Kv D v) (Genuine.Ω (Xv D v).E))))
      (GalDeckMero (galDeckV hv (denseRange_kbarToCompl (Kv D v) (Genuine.Ω (Xv D v).E)))) :=
  actCompat_galDeck _ (valueGroupRat_CKv hv) (svK_sq hv (CKv D v))

end

end Iut.Multiradial.PrimeStrip
