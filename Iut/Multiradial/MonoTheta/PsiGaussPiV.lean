/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.MonoTheta.TempEtaleDense
import Iut.Multiradial.MonoTheta.ThetaEvalExtV
import Iut.Multiradial.MonoTheta.ThetaYddV
import Iut.Util.SkipPremiseIndex

/-!
# The Gaussian element of `Ψ⊥_LGP` against the theta class of `Π_v` (MR30 Phase I, WP-GAP)

IUT III, Thm. 3.11 (i)(b) (`references/iut3.txt` l.8964–8990) takes the splitting monoid
`Ψ⊥_LGP(n,◦HT D-Θ±ellNF)_v` of Prop. 3.5 (ii)(c) (l.5832–6000), constructed from the theta monoids
of `Π_v`. WP-PSI's `PsiLGP.psiLGP v` is the Kummer image of `μ_{2l}·(q_v^{j²})^ℕ`; its Gaussian
element `PsiLGP.gaussEt v j = κ(gaussUnit v j)` is **defined** from `D.qroot`
(`PsiLGP.lean`). WP-PSI4/WP-PSI5 proved two facts that relate it to `Π_v`, but neither was part
of `thm311`:

* `exists_thetaGaussRecoveredExt` (`ThetaEvalExtV.lean`): on an open subgroup `Fix(T)` of
  `G_{K_v}`, the ratio of the theta class `thetaClassV` of `Π_v` at moved evaluation elements
  labelled `j + 1` and `0` is `σ(β)/β` for every `(m+1)`-th root `β` of
  `(svSign^{j+1}·gaussUnit_j^ℓ)^{−1}`;
* `gaussKummer_eval` (`ThetaEvalAdapted.lean`): for `σ` fixing `μ_{m+1}`, `σ(β)/β` is the value at
  `σ|_{\bar{ℚ}_p}` of the mod-`(m+1)` reduction of `(κ(svSign)^{j+1}·gaussEt_j^ℓ)^{−1}`.

This file eliminates `β` (an `(m+1)`-th root exists in `k̄`) and states the result directly in
terms of `gaussEt`:

* `ThetaGaussValuedPl`, `ThetaGaussValuedExtG` (generic; **definitions, statements**): as
  WP-PSI5's `ThetaGaussRecoveredPl`, `ThetaGaussRecoveredExtG`, with `σ(β)/β` replaced by a given
  family of values `c x σ` on `Fix(μ_{j+1})`; `thetaGaussValuedPl_of_recovered`,
  `thetaGaussValuedExtG_of_recovered` (proved, formal: substitution of `c x σ = σ(β)/β`).
* `gaussValPiV hv j m ψ σ hσ` (a **definition**): the value `ψ(y(σ|_{\bar{ℚ}_p}))` of the
  Kummer class `y` (mod `m + 1`) of `(κ(svSign)^{j+1}·gaussEt_j^ℓ)^{−1}` at `σ` (in `Ω_v`).
* **`PsiGaussFromPiV hv j m`** (a **definition**, a statement) and **`psiGaussFromPiV`**
  (**proved** from `PivCountable D v`, `PivGalSurj D v`; `TempDenseV` by `tempDenseV_of_piv`,
  `ThetaYddCompatV` by `thetaYddCompatV`): for every `v ∈ V^bad`, label `j` and level `m` there
  are `i ∈ K_v` (`i² = −1`), a complete finite `K'/K_v`, points `u, u₀ ∈ K'^×` over the evaluation
  points labelled `j + 1` and `0` at level `m`, places `A`, `A₀` of `Ω_v` over them and a finite
  `T ⊆ k̄` such that for every `σ ∈ G_{K_v}` fixing `T` there are moved evaluation elements
  `γ, γ₀ ∈ Π^tp_Ÿ̲ ⊆ Π_v` over `A`, `A₀` with `augTemp γ = augTemp γ₀ = σ` and, if `σ` fixes
  `μ_{m+1}`, for **every** `K_v`-embedding `ψ : \bar{ℚ}_p → k̄`:
  `θ(γ) = gaussValPiV hv j m ψ σ · θ(γ₀)`, where `θ = thetaClassV hv (m+1)`.

**What this is.** A comparison of the theta class of the genuine `Π_v` (MR14's chosen system
pulled back to `Π^tp_Ÿ̲`, WP-B0c) with the Gaussian element `gaussEt` of WP-PSI's `Ψ⊥_LGP` (from
`K_v ⊆ \bar{ℚ}_p`, `l`, `D.qroot`). It is a property of `gaussEt` that the paper's construction
(Prop. 3.5 (i)) has; it is **not** a computation of `Ψ⊥_LGP` from `Π_v` alone. **What `svSign`
is:** `svSign = s_v·q_v^{-ℓ}`, built from the theta side's `s_v` and `D.qroot`; by the proved
`kum_sv_zpow_neg_sq` the right-hand side is `κ(s_v^{-(j+1)²})` mod `m + 1`, and the link to
`gaussEt` is the proved identity `s_v² = q_v^{2ℓ}` (`qv_eq_qroot_pow`). So the two sides are not
fully independent constructions: `svSign` is a theta-side datum. **Inputs actually used:** the
theta class depends on `Π_v` through MR14's chosen theta system of `X̲_v` (`K_v`, the Tate
structure, `s_v`, `O_v`, the base point `Vv D v`); `gaussEt` depends on `D.qroot` and `l`;
`gaussValPiV` depends on `gaussEt`, the theta-side `svSign` and the quantified `ψ`.

**Gaps (precise).** Only `gaussEt_j^ℓ` (`Π_v` is `X̲_v`, not `X̿_v`), times the undetermined sign
`κ(svSign)^{j+1}` (`svSign = ±1`); only on `Fix(T) ∩ Fix(μ_{m+1})` (`T` not explicit) and modulo
`m + 1`; this does **not** determine `gaussEt` (restriction to open subgroups is not injective on
`H¹`); the points are points of MR14's finite levels over a finite extension `K'/K_v`, not IUT's
`(μ−)_Ÿ̈`; the classes on `G_{K_v} = Gal(k̄/K_v)` are compared with `H¹(Gal(\bar{ℚ}_p/K_v), Ẑ(1))`
through the quantified `ψ` (`resOf`), not through `piToG`.
-/

universe u

open WeierstrassCurve CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold
open AffOrbicurve IsLocalRing KummerTheory KummerTheory.Curve CurvesJacobian.Kummer
open CurvesJacobian.Cusp TateCurvesTheta TemperedFundamentalGroups TemperedFundamentalGroups.Kummer

noncomputable section

namespace Iut.Multiradial.MonoTheta

attribute [local instance low] Classical.propDecidable

open Iut.EtaleTheta Iut.EtaleTheta.Env Iut.EtaleTheta.CoordChange

/-- **An `n`-th root of a nonzero `g ∈ k` in `k̄ ⊆ Ω`** (proved; `Ω` algebraically closed). -/
theorem exists_kbar_root {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    {n : ℕ} (hn : 0 < n) {g : k} (hg : g ≠ 0) :
    ∃ β : kbar k Ω, (β : Ω) ^ n = algebraMap k Ω g ∧ (β : Ω) ≠ 0 := by
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k (kbar k Ω) g) hn
  have hβ' : (β : Ω) ^ n = algebraMap k Ω g := by
    rw [← IntermediateField.coe_pow, hβ]; rfl
  refine ⟨β, hβ', fun h0 => hg ?_⟩
  rw [h0, zero_pow hn.ne'] at hβ'
  exact (map_eq_zero_iff _ (algebraMap k Ω).injective).1 hβ'.symm

section Pl

open Anabelian Anabelian.Genuine CurvesJacobian Reconstruction.HemiGenuine

variable {K : Type u} [NormedField K] [CompleteSpace K] [IsUltrametricDist K] [CharZero K]
  {t : TateParameter K} [t.tateCurve.IsElliptic] (h2 : ‖(2 : K)‖ = 1) (h12 : (12 : K) ≠ 0)
  {s : Kˣ} (hs : s ^ 2 = t.q) {O : ValuationSubring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
  {E : WeierstrassCurve K} [E.IsElliptic]
  {ℓ : ℕ} {M : AddSubgroup E.toAffine.Point} (hgp : Hgp E ℓ M false ≤ Hgp E 1 ⊥ false)
  {C : VariableChange K} (hC : C • E = t.tateCurve)
  {V : ValuationSubring (Ω E)} (hV : V.comap (algebraMap K (Ω E)) = O)

local notation "Ωq" => FFClosure (curveE t.tateCurve)

/-- **"The ratio of the theta class at moved evaluation elements over `A` and `A₀` is the given
value `c x σ`"** (a definition, a statement; generic): as `ThetaGaussRecoveredPl`, with
`σ(β)/β` replaced by `c x σ hσ` for every index `x`, on the `σ ∈ Fix(T)` that also fix
`μ_{j+1}(k̄)`. -/
def ThetaGaussValuedPl (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (j : ℕ) (A A₀ : ValuationSubring Ωq)
    {ι : Sort*}
    (c : ι → (σ : Gk K (Ω E)) → (∀ y : kbar K (Ω E), y ^ (j + 1) = 1 → σ y = y) → Ω E) :
    Prop :=
  ∃ T : Finset (kbar K (Ω E)), ∀ σ : Gk K (Ω E), (∀ y ∈ T, σ y = y) →
    ∃ (γ γ₀ : TempPi (galoisData E ℓ M false) O V hV)
      (hγ : MovedEvalAtPl h2 h12 hs hO hgp hC hV j A γ)
      (hγ₀ : MovedEvalAtPl h2 h12 hs hO hgp hC hV j A₀ γ₀) (hP : γ ∈ P) (hP₀ : γ₀ ∈ P),
      augT (galoisData E ℓ M false) O V hV γ = σ ∧
      augT (galoisData E ℓ M false) O V hV γ₀ = σ ∧
      ∀ (hσ : ∀ y : kbar K (Ω E), y ^ (j + 1) = 1 → σ y = y) (x : ι),
          ((Mu.val (ContH1.evalTriv (⟨γ, hP⟩ : P) (MovedEvalAtPl.smul_mu h2 h12 hs hO hgp hC hV hγ)
            (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E) =
            c x σ hσ *
            ((Mu.val (ContH1.evalTriv (⟨γ₀, hP₀⟩ : P)
              (MovedEvalAtPl.smul_mu h2 h12 hs hO hgp hC hV hγ₀)
              (thetaClassPull h2 h12 hs hO hgp hC hV P h1 (j + 1))) : (Ω E)ˣ) : Ω E)

set_option maxHeartbeats 4000000 in
-- the theta class values at moved evaluation elements are slow to unify
/-- **`ThetaGaussRecoveredPl` gives `ThetaGaussValuedPl`** for values `c` that are `σ(β)/β` for
the `(j+1)`-th roots `β` of `g` (proved, formal: one root exists by `hroot`, and both equations
are rewritten with it). -/
theorem thetaGaussValuedPl_of_recovered (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (j : ℕ) (A A₀ : ValuationSubring Ωq) (g : K)
    {ι : Sort*}
    (c : ι → (σ : Gk K (Ω E)) → (∀ y : kbar K (Ω E), y ^ (j + 1) = 1 → σ y = y) → Ω E)
    (hroot : ∃ β : kbar K (Ω E), (β : Ω E) ^ (j + 1) = algebraMap K (Ω E) g ∧ (β : Ω E) ≠ 0)
    (hc : ∀ x σ hσ (β : kbar K (Ω E)), (β : Ω E) ^ (j + 1) = algebraMap K (Ω E) g →
      (β : Ω E) ≠ 0 → c x σ hσ = ((σ β : kbar K (Ω E)) : Ω E) / β)
    (h : ThetaGaussRecoveredPl h2 h12 hs hO hgp hC hV P h1 j A A₀ g) :
    ThetaGaussValuedPl h2 h12 hs hO hgp hC hV P h1 j A A₀ c := by
  obtain ⟨T, hT⟩ := h
  obtain ⟨β, hβ, hβ0⟩ := hroot
  refine ⟨T, fun σ hσT => ?_⟩
  obtain ⟨γ, γ₀, hγ, hγ₀, hP, hP₀, hγσ, hγ₀σ, hθ⟩ := hT σ hσT
  exact ⟨γ, γ₀, hγ, hγ₀, hP, hP₀, hγσ, hγ₀σ, fun hσ x =>
    (hθ β hβ hβ0).trans (congrArg (· * _) (hc x σ hσ β hβ hβ0).symm)⟩

variable {i : Kˣ} (hi : i ^ 2 = -1)

/-- **`ThetaGaussRecoveredExtG` with prescribed values** (a definition, a statement; generic):
the data of `ThetaGaussRecoveredExtG` (finite `K'/K`, points `u, u₀`, places `A`, `A₀` lying over
them) with `ThetaGaussValuedPl` in place of `ThetaGaussRecoveredPl`. -/
def ThetaGaussValuedExtG (_hi : i ^ 2 = -1)
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (a : ℤ) (j : ℕ) {ι : Sort*}
    (c : ι → (σ : Gk K (Ω E)) → (∀ y : kbar K (Ω E), y ^ (j + 1) = 1 → σ y = y) → Ω E) :
    Prop :=
  ∃ (K' : Type u) (_ : NormedField K') (_ : NormedAlgebra K K') (_ : CompleteSpace K')
    (_ : IsUltrametricDist K') (_ : FiniteDimensional K K') (u u₀ : K'ˣ)
    (_ : u ^ (2 * (j + 1)) = unitsBC (evalPoint s i a)) (_ : u₀ ^ (2 * (j + 1)) = unitsBC i)
    (A A₀ : ValuationSubring Ωq) (hoff : OffOrbit (t.bc K') u) (hoff₀ : OffOrbit (t.bc K') u₀)
    (hψ : evalTate (t.bc K') (twelve_ne_zero_bc h12) hoff
      (psiN (t.bc K').tateCurve (2 * (2 * (j + 1)))) ≠ 0)
    (hψ₀ : evalTate (t.bc K') (twelve_ne_zero_bc h12) hoff₀
      (psiN (t.bc K').tateCurve (2 * (2 * (j + 1)))) ≠ 0),
    haveI : NeZero (2 * (2 * (j + 1))) := ⟨by omega⟩
    LiesOverExt h12 hoff hψ A ∧ LiesOverExt h12 hoff₀ hψ₀ A₀ ∧
      ThetaGaussValuedPl h2 h12 hs hO hgp hC hV P h1 j A A₀ c

/-- **`ThetaGaussRecoveredExtG` gives `ThetaGaussValuedExtG`** (proved, formal;
`thetaGaussValuedPl_of_recovered`). -/
theorem thetaGaussValuedExtG_of_recovered
    (P : Subgroup (TempPi (galoisData E ℓ M false) O V hV))
    (h1 : ThetaYddCompat h2 h12 hs hO hgp hC hV P) (a : ℤ) (j : ℕ) (g : K) {ι : Sort*}
    (c : ι → (σ : Gk K (Ω E)) → (∀ y : kbar K (Ω E), y ^ (j + 1) = 1 → σ y = y) → Ω E)
    (hroot : ∃ β : kbar K (Ω E), (β : Ω E) ^ (j + 1) = algebraMap K (Ω E) g ∧ (β : Ω E) ≠ 0)
    (hc : ∀ x σ hσ (β : kbar K (Ω E)), (β : Ω E) ^ (j + 1) = algebraMap K (Ω E) g →
      (β : Ω E) ≠ 0 → c x σ hσ = ((σ β : kbar K (Ω E)) : Ω E) / β)
    (h : ThetaGaussRecoveredExtG h2 h12 hs hO hgp hC hV hi P h1 a j g) :
    ThetaGaussValuedExtG h2 h12 hs hO hgp hC hV hi P h1 a j c := by
  obtain ⟨K', iNF, iNA, iCS, iUD, iFD, u, u₀, hu, hu₀, A, A₀, hoff, hoff₀, hψ, hψ₀, hA, hA₀, hR⟩ :=
    h
  exact ⟨K', iNF, iNA, iCS, iUD, iFD, u, u₀, hu, hu₀, A, A₀, hoff, hoff₀, hψ, hψ₀, hA, hA₀,
    thetaGaussValuedPl_of_recovered h2 h12 hs hO hgp hC hV P h1 j A A₀ g c hroot hc hR⟩

end Pl

section Genuine

open NumberField Anabelian Anabelian.Genuine Iut.Multiradial.PrimeStrip
open Iut.Multiradial.PsiLGP Iut.Multiradial.PsiLGPTheta

attribute [local instance] Iut.Multiradial.PrimeStrip.padicAlg
  Iut.Multiradial.LogLink.finiteDimensional_Kv Iut.Multiradial.LogLink.algKv

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}
variable (hv : v ∈ D.VBad)

/-- **The value of the Gaussian element at `σ`** (a definition): for a `K_v`-embedding
`ψ : \bar{ℚ}_p → k̄` and `σ ∈ G_{K_v}` fixing `μ_{m+1}(k̄)`, the image under `ψ` of the value at
`σ|_{\bar{ℚ}_p} = resOf ψ σ` of the mod-`(m+1)` reduction (`h1Proj`) of
`(κ(svSign)^{j+1}·gaussEt_j^ℓ)^{−1} ∈ H¹(Gal(\bar{ℚ}_p/K_v), Ẑ(1))` (`gaussEt` = the Gaussian
element of WP-PSI's `Ψ⊥_LGP`, defined from `D.qroot`). As in `gaussKummer_eval`. -/
def gaussValPiV (j : Fin (Iut.Wall.nC D)) (m : ℕ)
    (ψ : PadicAlgCl (pv D v) →ₐ[Kv D v] kbar (Kv D v) (OmV D v)) (σ : GKV D v)
    (hσ : ∀ y : kbar (Kv D v) (OmV D v), y ^ (m + 1) = 1 → σ y = y) : OmV D v :=
  ((ψ ((Mu.val (ContH1.evalTriv (resOf ψ σ) (resOf_smul_mu ψ σ (m + 1) hσ)
    (h1Proj (Kv D v) (PadicAlgCl (pv D v)) ⟨m + 1, Nat.cast_add_one_ne_zero m⟩
      (kum v (svSign hv) ^ (j.1 + 1) * gaussEt v j ^ D.ℓ)⁻¹)) :
      (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v)) : kbar (Kv D v) (OmV D v)) : OmV D v)

set_option maxHeartbeats 4000000 in
-- unifying the generic statement with the data of `D` is slow
/-- **"The theta class of `Π_v` evaluates to the Gaussian element of `Ψ⊥_LGP`"** (a definition,
a statement; see the module docstring): `ThetaGaussValuedExtG` at the data of `D` (as
`ThetaGaussRecoveredExt`: `K_v`, `X̲_v`, its Tate structure, `s_v`, `O_v`, base point `Vv D v`,
`P = Π^tp_Ÿ̲ = piYddTemp hv`, class `thetaClassV hv (m+1)` with the proved compatibility
`thetaYddCompatV hv`), labels `j + 1` and `0`, level `m`, values `gaussValPiV hv j m ψ`
indexed by all `ψ`, for some `i ∈ K_v` with `i² = −1`. -/
abbrev PsiGaussFromPiV (j : Fin (Iut.Wall.nC D)) (m : ℕ) : Prop :=
  ∃ (i : (Kv D v)ˣ) (hi : i ^ 2 = -1),
    ThetaGaussValuedExtG (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv) mem_canonical_iff
      hgp_Xv_le (tateS hv).hC (Vv_comap D v) hi (piYddTemp hv) (thetaYddCompatV hv)
      ((j.1 + 1 : ℕ) : ℤ) m (gaussValPiV hv j m)

set_option maxHeartbeats 4000000 in
-- unifying the generic statement with the data of `D` is slow
/-- **The theta class of `Π_v` evaluates to the Gaussian element of `Ψ⊥_LGP`** (proved from
`PivCountable D v`, `PivGalSurj D v`; see the module docstring for what this does and does not
say): `exists_thetaGaussRecoveredExt_of_tempDenseV` (WP-PSI5) with `tempDenseV_of_piv` (WP-TED)
and `thetaYddCompatV` (WP-YDD), and `gaussKummer_eval` (WP-PSI4), through
`thetaGaussValuedExtG_of_recovered`; the root `β` exists in `k̄` (`exists_kbar_root`). -/
theorem psiGaussFromPiV (hc : PivCountable D v) (hsurj : PivGalSurj D v)
    (j : Fin (Iut.Wall.nC D)) (m : ℕ) : PsiGaussFromPiV hv j m :=
  (exists_thetaGaussRecoveredExt_of_tempDenseV hv hc hsurj (tempDenseV_of_piv hc hsurj)
    (thetaYddCompatV hv) j m).imp fun _ => Exists.imp fun hi h =>
      thetaGaussValuedExtG_of_recovered (norm_two_Kv hv) twelve_ne_zero_Kv (sv_sq hv)
        mem_canonical_iff hgp_Xv_le (tateS hv).hC (Vv_comap D v) hi (piYddTemp hv)
        (thetaYddCompatV hv) ((j.1 + 1 : ℕ) : ℤ) m _ (gaussValPiV hv j m)
        (exists_kbar_root (Nat.succ_pos m) (Units.ne_zero _))
        (fun ψ σ hσ β hβ hβ0 => gaussKummer_eval hv j m ψ σ hσ β hβ hβ0) h

end Genuine

end Iut.Multiradial.MonoTheta

-- the statements above are slow for Lean's premise-selection indexes (see
-- `Iut/Util/SkipPremiseIndex.lean`)
skip_premise_index
