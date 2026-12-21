/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.LocalCoreExtend
import Iut.Anabelian.Genuine.Homs
import EllipticCurves.Torsion.TorsionCountCharFree
import EllipticCurves.Torsion.XSupport

/-!
# `[π₁(E ∖ {O}) : π₁(X)]` is odd for a cover of type `(1, ℓ-tors)`

Let `X = (E, ℓ, M, false)` be a model orbicurve over a field `k` of characteristic `0`, `ℓ` an
odd prime, `M ⊆ E(k)[ℓ]`, and suppose that `E(k)[ℓ]` has (at least) `ℓ²` elements (for `X̲_K`
this is part of `IsTypeOneEllTors`). Then the index of `π₁(X)` in `π₁(E ∖ {O})` (the image of
`piToOnce X`) is odd (`odd_index_piToOnce`).

Proof, in the Galois model `π₁ = Hgp ⧸ ⟨⟨inertia⟩⟩` of `Iut.Anabelian.Genuine`:

* every `ℓ`-torsion point of `E(Ω)` is `k`-rational (`exists_base_of_nsmul_eq_zero`: `E(k)[ℓ]`
  injects into `E(Ω)[ℓ]`, which has at most `ℓ²` elements, elliptic-curves'
  `card_torsion_le_sq'`), so it is fixed by `Gal E` (`act_base`);
* hence `σ ↦ σ(Q_ℓ) − Q_ℓ mod M̄` (`Q_ℓ` the division point with `ℓ Q_ℓ = G`, the generic point)
  is a homomorphism from `Hgp E 1 ⊥ false = Aut(Ω / k(E))` to the `ℓ`-torsion group
  `E(Ω)[ℓ] / M̄` (`divHom`), whose kernel is `Hgp E ℓ M false` (`ker_divHom`); its image is a
  finite group of exponent `ℓ`, so `[Hgp E 1 ⊥ false : Hgp E ℓ M false]` is a power of `ℓ`
  (`odd_relIndex_Hgp`);
* the index of the image of `π₁(X)` in the quotient `π₁(E ∖ {O})` divides it.

**At `v`** (`pivIndexOdd`): `PivIndexOdd D v` holds (`ℓ ≥ 5` is prime, and `E_K(K)[ℓ]` has `ℓ²`
elements by `XKu_type`, which inject into `E_v(K_v)[ℓ]`). Hence `pivAutExtends_of_selfComm`:
`PivAutExtends D v` follows from `PivCoreSelfComm D v`, which is itself proved from `hDGCp` and
`j(E_F) ∉ excJ` (`LocalCoreSelfComm.lean`, `pivCoreSelfComm_of_hDGCp`, `pivAutExtends_of_hDGCp`).
-/

open Iut.Anabelian Iut.Anabelian.Genuine WeierstrassCurve

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

attribute [local instance low] Classical.propDecidable

/-! ### The `ℓ`-torsion of `E(Ω)` is `k`-rational -/

section Torsion

variable {k : Type} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]

/-- `E(F)[n]` is finite for `n > 0` in characteristic `0` (elliptic-curves'
`finite_torsion_of_intCast_ne_zero`). -/
lemma finite_torsionBy {F : Type*} [Field F] [CharZero F] (W : WeierstrassCurve F) {n : ℕ}
    (hn : 0 < n) : Finite (AddSubgroup.torsionBy W.toAffine.Point n) :=
  Affine.finite_torsion_of_intCast_ne_zero (W := W.toAffine) two_ne_zero
    (Nat.cast_ne_zero.2 hn.ne')

omit [E.IsElliptic] in
/-- **The `n`-torsion of `E(Ω)` is `k`-rational** if `E(k)[n]` has at least `n²` elements:
`E(k)[n]` injects into `E(Ω)[n]`, which has at most `n²` elements. -/
theorem exists_base_of_nsmul_eq_zero {n : ℕ} (hn : 0 < n)
    (hcard : n ^ 2 ≤ Nat.card (AddSubgroup.torsionBy E.toAffine.Point n)) {T : Pt E}
    (hT : n • T = 0) : ∃ T₀ : E.toAffine.Point, base E T₀ = T := by
  haveI hfin : Finite (AddSubgroup.torsionBy (E⁄(Ω E)).toAffine.Point n) :=
    finite_torsionBy (E⁄(Ω E)) hn
  have hle : Nat.card (AddSubgroup.torsionBy (E⁄(Ω E)).toAffine.Point n) ≤ n ^ 2 :=
    Affine.card_torsion_le_sq' (W := (E⁄(Ω E)).toAffine) (Nat.cast_ne_zero.2 hn.ne')
  set A : AddSubgroup (Pt E) := (AddSubgroup.torsionBy E.toAffine.Point n).map (base E) with hA
  have hAle : A ≤ AddSubgroup.torsionBy (E⁄(Ω E)).toAffine.Point n := by
    rintro _ ⟨T₀, hT₀, rfl⟩
    have hT₀' : T₀ ∈ AddSubgroup.torsionBy E.toAffine.Point n := hT₀
    rw [AddSubgroup.torsionBy.nsmul_iff] at hT₀' ⊢
    rw [← map_nsmul, hT₀', map_zero]
  have hAcard : Nat.card A = Nat.card (AddSubgroup.torsionBy E.toAffine.Point n) :=
    Nat.card_congr (AddSubgroup.equivMapOfInjective _ (base E)
      (pointMap_injective (E := E) (f := algebraMap k (Ω E)))).toEquiv.symm
  have hAeq : A = AddSubgroup.torsionBy (E⁄(Ω E)).toAffine.Point n :=
    AddSubgroup.eq_of_le_of_card_ge hAle (hle.trans (hcard.trans hAcard.ge))
  have hTm : T ∈ A := by
    rw [hAeq, AddSubgroup.torsionBy.nsmul_iff]
    exact hT
  obtain ⟨T₀, -, hT₀⟩ := hTm
  exact ⟨T₀, hT₀⟩

end Torsion

/-! ### `σ ↦ σ(Q_ℓ) − Q_ℓ` -/

section DivHom

variable {k : Type} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic] {ℓ : ℕ}
  (M : AddSubgroup E.toAffine.Point)

lemma effLevel_of_pos (hℓ : 0 < ℓ) : effLevel ℓ = ℓ := by
  unfold effLevel
  rw [if_neg hℓ.ne']

/-- `σ(Q_ℓ) − Q_ℓ` is `ℓ`-torsion for `σ ∈ Aut(Ω / k(E))`. -/
lemma nsmul_act_sub_Qpt (hℓ : 0 < ℓ) (σ : Hgp E 1 ⊥ false) :
    ℓ • (act E σ (Qpt E ℓ) - Qpt E ℓ) = 0 := by
  have hc := compatible_divSys_of_charZero E
  have hQ := effLevel_smul_Qpt E hc ℓ
  rw [effLevel_of_pos hℓ] at hQ
  rw [nsmul_sub, ← map_nsmul, hQ, act_generic_of_mem_geom E σ.2, sub_self]

/-- `σ(Q_ℓ) − Q_ℓ` is fixed by `Gal E` (it is `k`-rational). -/
lemma act_act_sub_Qpt (hℓ : 0 < ℓ)
    (hcard : ℓ ^ 2 ≤ Nat.card (AddSubgroup.torsionBy E.toAffine.Point ℓ)) (σ : Gal E)
    (τ : Hgp E 1 ⊥ false) :
    act E σ (act E τ (Qpt E ℓ) - Qpt E ℓ) = act E τ (Qpt E ℓ) - Qpt E ℓ := by
  obtain ⟨T₀, hT₀⟩ := exists_base_of_nsmul_eq_zero E hℓ hcard (nsmul_act_sub_Qpt E hℓ τ)
  rw [← hT₀, act_base]

/-- **`σ ↦ σ(Q_ℓ) − Q_ℓ mod M̄`**, a homomorphism `Aut(Ω / k(E)) → E(Ω) / M̄` (written
multiplicatively), when the `ℓ`-torsion of `E(Ω)` is `k`-rational. -/
def divHom (hℓ : 0 < ℓ) (hcard : ℓ ^ 2 ≤ Nat.card (AddSubgroup.torsionBy E.toAffine.Point ℓ)) :
    Hgp E 1 ⊥ false →* Multiplicative (Pt E ⧸ Mbar E ℓ M) where
  toFun σ := Multiplicative.ofAdd (QuotientAddGroup.mk (act E σ (Qpt E ℓ) - Qpt E ℓ))
  map_one' := by
    change Multiplicative.ofAdd (QuotientAddGroup.mk (act E 1 (Qpt E ℓ) - Qpt E ℓ) :
      Pt E ⧸ Mbar E ℓ M) = 1
    rw [act_one, sub_self, QuotientAddGroup.mk_zero, ofAdd_zero]
  map_mul' σ τ := by
    rw [← ofAdd_add, ← QuotientAddGroup.mk_add]
    congr 2
    change act E ((σ : Gal E) * τ) (Qpt E ℓ) - Qpt E ℓ = _
    have h := act_act_sub_Qpt E hℓ hcard σ τ
    rw [map_sub] at h
    rw [act_mul]
    calc act E σ (act E τ (Qpt E ℓ)) - Qpt E ℓ
        = (act E σ (act E τ (Qpt E ℓ)) - act E σ (Qpt E ℓ)) + (act E σ (Qpt E ℓ) - Qpt E ℓ) := by
          abel
      _ = _ := by rw [h]; abel

lemma divHom_apply (hℓ : 0 < ℓ)
    (hcard : ℓ ^ 2 ≤ Nat.card (AddSubgroup.torsionBy E.toAffine.Point ℓ)) (σ : Hgp E 1 ⊥ false) :
    divHom E M hℓ hcard σ =
      Multiplicative.ofAdd (QuotientAddGroup.mk (act E σ (Qpt E ℓ) - Qpt E ℓ)) := rfl

/-- **The kernel of `divHom` is `Aut(Ω / L_X) = Hgp E ℓ M false`.** -/
theorem ker_divHom (hℓ : 0 < ℓ)
    (hcard : ℓ ^ 2 ≤ Nat.card (AddSubgroup.torsionBy E.toAffine.Point ℓ)) :
    (divHom E M hℓ hcard).ker = (Hgp E ℓ M false).subgroupOf (Hgp E 1 ⊥ false) := by
  ext σ
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, mem_Hgp_false, divHom_apply, ofAdd_eq_one,
    QuotientAddGroup.eq_zero_iff]

/-- **`[Aut(Ω / k(E)) : Aut(Ω / L_X)]` is odd** (a power of the odd prime `ℓ`). -/
theorem odd_relIndex_Hgp (hℓ : ℓ.Prime) (hodd : Odd ℓ)
    (hcard : ℓ ^ 2 ≤ Nat.card (AddSubgroup.torsionBy E.toAffine.Point ℓ)) :
    Odd ((Hgp E ℓ M false).subgroupOf (Hgp E 1 ⊥ false)).index := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  set f := divHom E M hℓ.pos hcard with hf
  rw [← ker_divHom E M hℓ.pos hcard, ← hf, Subgroup.index_ker]
  -- the image is finite
  haveI hfin : Finite (AddSubgroup.torsionBy (E⁄(Ω E)).toAffine.Point ℓ) :=
    finite_torsionBy (E⁄(Ω E)) hℓ.pos
  let g : AddSubgroup.torsionBy (E⁄(Ω E)).toAffine.Point ℓ → Multiplicative (Pt E ⧸ Mbar E ℓ M) :=
    fun T => Multiplicative.ofAdd (QuotientAddGroup.mk (T : Pt E))
  have hsub : (f.range : Set (Multiplicative (Pt E ⧸ Mbar E ℓ M))) ⊆ Set.range g := by
    rintro _ ⟨σ, rfl⟩
    refine ⟨⟨act E σ (Qpt E ℓ) - Qpt E ℓ, ?_⟩, rfl⟩
    rw [AddSubgroup.torsionBy.nsmul_iff]
    exact nsmul_act_sub_Qpt E hℓ.pos σ
  haveI : Finite f.range := ((Set.finite_range g).subset hsub).to_subtype
  -- of exponent `ℓ`
  have hp : IsPGroup ℓ f.range := by
    intro y
    refine ⟨1, ?_⟩
    obtain ⟨σ, hσ⟩ := y.2
    apply Subtype.ext
    rw [pow_one, Subgroup.coe_pow, Subgroup.coe_one, ← hσ, hf, divHom_apply, ← ofAdd_nsmul,
      ← QuotientAddGroup.mk_nsmul, nsmul_act_sub_Qpt E hℓ.pos σ, QuotientAddGroup.mk_zero,
      ofAdd_zero]
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hp
  rw [hm]
  exact hodd.pow

end DivHom

/-! ### The index of `π₁(X)` in `π₁(E ∖ {O})` -/

section Index

variable {k : Type} [Field k] [CharZero k] (X : Orbicurve k)

/-- **`[π₁(E ∖ {O}) : π₁(X)]` is odd** for `X = (E, ℓ, M, false)`, `ℓ` an odd prime,
`M ⊆ E(k)[ℓ]` and `#E(k)[ℓ] ≥ ℓ²`. -/
theorem odd_index_piToOnce (hℓ : X.level.Prime) (hodd : Odd X.level) (hM : X.M ≤ X.torsion)
    (hpm : X.pm = false) (hcard : X.level ^ 2 ≤ Nat.card X.torsion) :
    Odd (piToOnce X).range.index := by
  have hc := piToOnce_cond hℓ.pos hM hpm
  let q : Hgp X.E 1 ⊥ false →* (Orbicurve.oncePunctured X.E).genuinePi1 :=
    QuotientGroup.mk' (GaloisPi1.kernel (Hgp X.E 1 ⊥ false) (SgenC X.E 1 ⊥))
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hle : (Hgp X.E X.level X.M false).subgroupOf (Hgp X.E 1 ⊥ false) ≤
      (piToOnce X).range.comap q := by
    intro σ hσ
    rw [Subgroup.mem_subgroupOf] at hσ
    have hσ' : (σ : Gal X.E) ∈ Hgp X.E X.level X.M X.pm := by
      rw [hpm]
      exact hσ
    refine ⟨QuotientGroup.mk ⟨σ, hσ'⟩, ?_⟩
    unfold piToOnce Anabelian.Genuine.pi1MapC
    rw [dif_pos hc]
    rfl
  have hd : (piToOnce X).range.index ∣
      ((Hgp X.E X.level X.M false).subgroupOf (Hgp X.E 1 ⊥ false)).index := by
    rw [← Subgroup.index_comap_of_surjective (f := q) _ hq]
    exact Subgroup.index_dvd_of_le hle
  exact Odd.of_dvd_nat (odd_relIndex_Hgp X.E X.M hℓ hodd hcard) hd

end Index

/-! ### At `v` -/

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **`PivIndexOdd` holds**: `[π₁(X_v) : π₁(X̲_v)]` is odd (`ℓ ≥ 5` is prime; `E_K(K)[ℓ]` has
`ℓ²` elements, `XKu_type`, and injects into `E_v(K_v)[ℓ]`). -/
theorem pivIndexOdd : PivIndexOdd D v := by
  obtain ⟨hℓ, hlev, hpm, hM, -, hcardK⟩ := D.orb.XKu_type
  have h5 : 5 ≤ D.prime.ℓ := D.prime.five_le
  have hlevv : (Xv D v).level = D.prime.ℓ := hlev
  obtain ⟨-, hMv, hpmv⟩ := piToOnce_cond_Xv D v
  have hℓv : (Xv D v).level.Prime := hlevv ▸ hℓ
  have hoddv : Odd (Xv D v).level := hlevv ▸ hℓ.odd_of_ne_two (by omega)
  haveI : Finite (Xv D v).torsion := finite_torsionBy (Xv D v).E hℓv.pos
  have hinj : Function.Injective (fun P : D.orb.XKu.torsion =>
      (⟨pointMap D.orb.XKu.E (algebraMap D.Kt (Kv D v)) P,
        Orbicurve.pointMap_mem_torsion _ D.orb.XKu P.2⟩ : (Xv D v).torsion)) := by
    intro P P' h
    exact Subtype.ext (pointMap_injective (E := D.orb.XKu.E) (f := algebraMap D.Kt (Kv D v))
      (congrArg Subtype.val h))
  have hcardv : (Xv D v).level ^ 2 ≤ Nat.card (Xv D v).torsion := by
    rw [hlevv, ← hcardK]
    exact Nat.card_le_card_of_injective _ hinj
  exact odd_index_piToOnce (Xv D v) hℓv hoddv hMv hpmv hcardv

/-- **`PivAutExtends` from the self-commensuration of `π₁(C_v)`** (`PivIndexOdd` proved):
`PivCoreSelfComm D v` gives `PivAutExtends D v`. -/
theorem pivAutExtends_of_selfComm (hSC : PivCoreSelfComm D v) : PivAutExtends D v :=
  pivAutExtends_of_core D v hSC (pivIndexOdd D v)

end AtV

end PrimeStrip

end Multiradial

end Iut
