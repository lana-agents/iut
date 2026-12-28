/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Cor312.ThetaData.LocalTateOfExistence
import Iut.Cor312.ThetaData.TateStructureUnique
import Iut.EtaleTheta.ThetaEvalPoints
import Iut.LogLink.Thm311LGP
import Iut.Multiradial.PrimeStrip.PivTate
import Iut.Multiradial.PsiLGP

/-!
# `s_v` versus `q_v^ℓ`, and the evaluated Gaussian factor as a Kummer class (MR30 WP-PSI2)

WP-PSI (`Multiradial/PsiLGP.lean`) defines the étale-like Gaussian element
`gaussEt v = (κ(q_v^{j²}))_j` from the chosen root `q_v = D.qroot` of the Tate parameter of the
Tate family `D.tate`, while the theta class of `X̲_v` is evaluated (WP-B2c,
`MonoTheta.thetaClassAtV_evalPoint`) with `s_v = sv hv`, a square root of the Tate parameter
`qv D v hv` of the Tate structure `D.localData.tateX v hv` of `X̲_v`. These are two Tate
structures on two (equal) curves, and two independently chosen roots. This file proves that
they are compatible, closing gap (4) of the module docstring of `PsiLGP.lean`:

* `xv_E_eq`: `E(X̲_v) = E ×_F K_v` (the curve equality of the cover `X̲_K → X_K`, base-changed);
* **`qv_eq_qroot_pow`** (proved): `q_v^{Tate}(X̲_v) = D.qroot^{2ℓ}`, by the uniqueness of the
  Tate parameter (`Iut.TateStructure.t_eq`: `j(E_q)` determines `q`) and `qrootOf_spec`;
* **`svSign hv = s_v / q_v^ℓ`** and `svSign_sq` (proved): `svSign hv ∈ {±1}`, i.e.
  `s_v = ±q_v^ℓ`; which sign occurs is not determined (both roots are `Classical.choose`s);
* **`sv_zpow_neg_sq`** (proved): the Gaussian factor of the evaluated theta class at the label
  `j + 1` is `s_v^{−(j+1)²} = svSign^{j+1} · (q_v^{(j+1)²})^{−ℓ}`;
* **`kum_sv_zpow_neg_sq`** (proved): in `H¹(G_v, Ẑ(1))`,
  `κ(s_v^{−(j+1)²}) = κ(svSign)^{j+1} · gaussEt_j^{−ℓ}`, and `κ(svSign)` is `2`-torsion, a
  Kummer class of `μ_2 ⊆ μ_{2l}` (`kum_svSign_sq`).

**Inputs.** Only the Θ-data `D` at `v`: the two Tate structures, the two chosen roots and the
curve equality of `D.orb`. No Hodge theater, strip, or theta class.

**What this is, and what it is not.** These are identities in `K_v^×` (and their Kummer
images); they relate the field-side values used in the evaluated theta class to the field-side
values used by `gaussEt`. They do not by themselves compute anything from `Π_v`. The comparison
with the theta class of `X̲_v` is in `MonoTheta/GaussThetaV.lean`.
-/

noncomputable section

namespace Iut.Multiradial.PsiLGPTheta

open NumberField KummerTheory Iut.Multiradial.PrimeStrip Iut.Multiradial.PsiLGP

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv LogLink.algKv

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-- **`E(X̲_v) = E ×_F K_v`**: the curve equality of the cover `X̲_K → X_K` (IUT I, Def. 3.1 (d)),
base-changed to `K_v` (as in `IsInitialThetaGlobalData.canonicalTateX`). -/
lemma xv_E_eq : (Xv D v).E = curveKw D.E D.prime.torsionField (D.V.sectFin v) :=
  congrArg (·.map (emb D.prime.torsionField (D.V.sectFin v))) D.orb.XKu_to_XK.E_eq

/-- Transport of a Tate structure along an equality of curves does not change the parameter. -/
lemma ofEq_t {k : Type*} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
    [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))] [CompleteSpace k]
    {E E' : WeierstrassCurve k} (h : E = E') (S : TateStructure E) :
    (TateStructure.ofEq h S).t = S.t := by
  subst h
  rfl

variable (hv : v ∈ D.VBad)

/-- **The Tate parameter of `X̲_v` is the Tate parameter of the Tate family** (proved): both are
Tate structures on `E ×_F K_v` (`xv_E_eq`), and the Tate parameter is unique
(`Iut.TateStructure.t_eq`). -/
theorem qv_eq_tate :
    ((qv D v hv : (Kv D v)ˣ) : Kv D v) =
      (((D.tate.S (D.V.sectFin v) (LogLink.isBadK_sectFin hv)).t.q : (Kv D v)ˣ) : Kv D v) := by
  have h := TateStructure.t_eq (TateStructure.ofEq xv_E_eq.symm
    (D.tate.S (D.V.sectFin v) (LogLink.isBadK_sectFin hv))) (D.localData.tateX v hv)
    (by norm_num)
  rw [ofEq_t] at h
  exact congrArg (fun t : TateCurvesTheta.TateParameter (Kv D v) => ((t.q : (Kv D v)ˣ) : Kv D v)) h

/-- **`q_v^{Tate}(X̲_v) = D.qroot^{2ℓ}`** (proved; `qv_eq_tate` and `qrootOf_spec`). -/
theorem qv_eq_qroot_pow :
    ((qv D v hv : (Kv D v)ˣ) : Kv D v) = D.qroot (D.V.sectFin v) ^ (2 * D.ℓ) := by
  rw [qv_eq_tate]
  exact (qrootOf_spec D (LogLink.isBadK_sectFin hv)).symm

/-- `q_v = D.qroot` as a unit of `K_v`. -/
def qrootUnit : (Kv D v)ˣ := Units.mk0 (D.qroot (D.V.sectFin v)) (D.qroot_ne_zero _)

@[simp] lemma coe_qrootUnit : ((qrootUnit : (Kv D v)ˣ) : Kv D v) = D.qroot (D.V.sectFin v) := rfl

/-- **The sign `s_v / q_v^ℓ`** comparing WP-B2c's `s_v` (a chosen square root of the Tate
parameter of `X̲_v`, `sv hv`) with `q_v^ℓ` (`q_v = D.qroot`). A definition. -/
def svSign : (Kv D v)ˣ := sv hv * (qrootUnit ^ D.ℓ)⁻¹

/-- `s_v = svSign · q_v^ℓ` (by definition of `svSign`). -/
lemma sv_eq_svSign_mul : sv hv = svSign hv * qrootUnit ^ D.ℓ := by
  rw [svSign, inv_mul_cancel_right]

/-- **`svSign² = 1`, i.e. `s_v = ±q_v^ℓ`** (proved): `s_v² = q_v^{Tate} = D.qroot^{2ℓ}`
(`sv_sq`, `qv_eq_qroot_pow`). -/
theorem svSign_sq : svSign hv ^ 2 = 1 := by
  have h1 : (sv hv) ^ 2 = (qrootUnit ^ D.ℓ) ^ 2 := by
    rw [sv_sq]
    exact Units.ext (by rw [qv_eq_qroot_pow]; simp [← pow_mul, mul_comm])
  rw [svSign, mul_pow, h1, inv_pow, mul_inv_cancel]

/-- **`s_v = ±q_v^ℓ`** (proved; `svSign_sq`). Which sign occurs is not determined. -/
theorem svSign_eq_one_or_neg_one : svSign hv = 1 ∨ svSign hv = -1 := by
  have h := congrArg Units.val (svSign_sq hv)
  rw [Units.val_pow_eq_pow_val, Units.val_one, sq, mul_self_eq_one_iff] at h
  rcases h with h | h
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext (by rw [h, Units.val_neg, Units.val_one]))

/-- `gaussUnit v j = q_v^{(j+1)²}` (by definition). -/
lemma gaussUnit_eq (j : Fin (Iut.Wall.nC D)) : gaussUnit v j = qrootUnit ^ ((j.1 + 1) ^ 2) :=
  Units.ext (by simp [gaussUnit, ThetaLink.gaussGen, EtaleTheta.lgpValue])

lemma svSign_pow_sq (j : ℕ) : svSign hv ^ ((j + 1) ^ 2) = svSign hv ^ (j + 1) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self (j + 1)
  have : (j + 1) ^ 2 = (j + 1) + (j + 1) * (j + 1 - 1) := by
    rw [Nat.add_sub_cancel, sq]; ring
  rw [this, pow_add, hk, ← two_mul, pow_mul, svSign_sq, one_pow, mul_one]

/-- **The evaluated Gaussian factor at the label `j + 1`** (proved):
`s_v^{(j+1)²} = svSign^{j+1} · (q_v^{(j+1)²})^ℓ` in `K_v^×`. -/
theorem sv_pow_sq (j : Fin (Iut.Wall.nC D)) :
    sv hv ^ ((j.1 + 1) ^ 2) = svSign hv ^ (j.1 + 1) * gaussUnit v j ^ D.ℓ := by
  rw [sv_eq_svSign_mul, mul_pow, svSign_pow_sq, gaussUnit_eq, ← pow_mul, ← pow_mul,
    Nat.mul_comm D.ℓ]

/-- **The Gaussian factor `s_v^{−(j+1)²}` of the evaluated theta class** (proved):
`s_v^{−(j+1)²} = (svSign^{j+1} · (q_v^{(j+1)²})^ℓ)^{−1}`. -/
theorem sv_zpow_neg_sq (j : Fin (Iut.Wall.nC D)) :
    sv hv ^ (-(((j.1 + 1 : ℕ) : ℤ) ^ 2)) = (svSign hv ^ (j.1 + 1) * gaussUnit v j ^ D.ℓ)⁻¹ := by
  rw [zpow_neg, ← Nat.cast_pow, zpow_natCast, sv_pow_sq]

/-- **`κ(svSign)` is `2`-torsion** (proved; `svSign_sq`). -/
theorem kum_svSign_sq : kum v (svSign hv) ^ 2 = 1 := by
  rw [← map_pow, svSign_sq, map_one]

/-- **The Gaussian factor of the evaluated theta class, as a Kummer class** (proved):
`κ(s_v^{−(j+1)²}) = (κ(svSign)^{j+1} · gaussEt_j^ℓ)^{−1}` in `H¹(G_v, Ẑ(1))`. -/
theorem kum_sv_zpow_neg_sq (j : Fin (Iut.Wall.nC D)) :
    kum v (sv hv ^ (-(((j.1 + 1 : ℕ) : ℤ) ^ 2))) =
      (kum v (svSign hv) ^ (j.1 + 1) * gaussEt v j ^ D.ℓ)⁻¹ := by
  rw [sv_zpow_neg_sq, map_inv, map_mul, map_pow, map_pow]
  rfl

/-! ### Pulling Kummer classes back along an embedding of algebraic closures (generic) -/

section Pullback

variable {K Q Ω : Type*} [Field K] [Field Q] [Field Ω] [Algebra K Q] [Algebra K Ω] [Normal K Q]

/-- **Restriction `Gal(Ω/K) → Gal(Q/K)` along a `K`-embedding `ψ : Q → Ω`** of a normal extension
`Q/K` (`AlgEquiv.restrictNormalHom`, with `Q → Ω` given by `ψ`). A construction. -/
def resOf (ψ : Q →ₐ[K] Ω) : (Ω ≃ₐ[K] Ω) →* (Q ≃ₐ[K] Q) :=
  letI := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower K Q Ω := .of_algebraMap_eq fun x => (ψ.commutes x).symm
  AlgEquiv.restrictNormalHom Q

/-- `ψ ∘ resOf ψ τ = τ ∘ ψ`. -/
theorem resOf_apply (ψ : Q →ₐ[K] Ω) (τ : Ω ≃ₐ[K] Ω) (x : Q) : ψ (resOf ψ τ x) = τ (ψ x) :=
  letI := ψ.toRingHom.toAlgebra
  haveI : IsScalarTower K Q Ω := .of_algebraMap_eq fun x => (ψ.commutes x).symm
  AlgEquiv.restrictNormal_commutes τ Q x

variable [Algebra.IsIntegral K Q] {n : ℕ} [HasKummerRoots n K Q]

/-- **A representative of the mod-`n` Kummer class of `a`, pulled back along `resOf ψ`, is the
Kummer cocycle of any `n`-th root `β ∈ Ω` of `a`, up to a coboundary** (proved): for every
cocycle `d` of `κ_n(a) ∈ H¹(Gal(Q/K), μ_n(Q))` there is `z ∈ Ω^×` with
`ψ(d(τ|_Q)) = τβ/β · τz/z` for all `τ ∈ Gal(Ω/K)`. -/
theorem exists_kummer_pullback (ψ : Q →ₐ[K] Ω) (a : Kˣ)
    (d : ContH1.cocycles (Q ≃ₐ[K] Q) (Mu n Q)) (hd : ContH1.mk d = kummer n K Q a)
    {β : Ω} (hβ : β ^ n = algebraMap K Ω a) (hβ0 : β ≠ 0) :
    ∃ z : Ω, z ≠ 0 ∧ ∀ τ : Ω ≃ₐ[K] Ω,
      ψ ((Mu.val (d (resOf ψ τ)) : Qˣ) : Q) = τ β / β * (τ z / z) := by
  set α := kummerRoot n K Q a
  have hα := kummerRoot_pow n K Q a
  rw [kummer_eq a α hα, ContH1.mk_eq_mk_iff] at hd
  obtain ⟨m, hm⟩ := hd
  have hα0 : ψ (α : Q) ≠ 0 := (map_ne_zero_iff _ ψ.toRingHom.injective).2 α.ne_zero
  have hm0 : ψ ((Mu.val m : Qˣ) : Q) ≠ 0 :=
    (map_ne_zero_iff _ ψ.toRingHom.injective).2 (Units.ne_zero _)
  -- `β = r · ψ(α)` with `r` an `n`-th root of unity of `Ω`
  obtain ⟨r, rfl⟩ : ∃ r : Ω, β = r * ψ (α : Q) := ⟨β / ψ (α : Q), by rw [div_mul_cancel₀ _ hα0]⟩
  have hr0 : r ≠ 0 := left_ne_zero_of_mul hβ0
  refine ⟨ψ ((Mu.val m : Qˣ) : Q) / r, div_ne_zero hm0 hr0, fun τ => ?_⟩
  have hdm := congrArg (fun x : Mu n Q => ψ ((Mu.val x : Qˣ) : Q)) (hm (resOf ψ τ))
  simp only [Mu.val_smul_coe, map_div, kummerCocycle_apply, val_kummerFun, Units.val_div_eq_div_val,
    map_div₀, resOf_apply] at hdm
  have h1 : ψ (((resOf ψ τ) • α : Qˣ) : Q) = τ (ψ (α : Q)) := resOf_apply ψ τ _
  rw [h1] at hdm
  have hτα : τ (ψ (α : Q)) ≠ 0 := (map_ne_zero_iff _ τ.injective).2 hα0
  have hτr : τ r ≠ 0 := (map_ne_zero_iff _ τ.injective).2 hr0
  have hτm : τ (ψ ((Mu.val m : Qˣ) : Q)) ≠ 0 := (map_ne_zero_iff _ τ.injective).2 hm0
  rw [eq_div_iff (div_ne_zero hτα hα0)] at hdm
  rw [← hdm, map_mul, map_div₀]
  field_simp

end Pullback

end Iut.Multiradial.PsiLGPTheta
