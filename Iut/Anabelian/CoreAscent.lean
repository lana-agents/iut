/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import OrbicurveCores.Genuine.Transfer.SpreadDescent

/-!
# Ascent of the hemi-elliptic core along algebraic extensions

[CanLift], Proposition 2.3 (i) (`references/canlift.txt` l.315–320): "`X` is a `k`-core
(respectively, `k`-arithmetic) if and only if `X_{k^sep}` is a `k^sep`-core (respectively,
`k^sep`-arithmetic)". This file proves, for pi1's affine orbicurves (`AffOrbicurve`), the
direction "`k`-core ⇒ `k^sep`-core" **for the once-punctured elliptic curve `E ∖ 0` and the
core `(E ∖ 0)/±1`**, along every algebraic extension (not for an arbitrary `k`-core):

* **`isCoreOf_hemi_baseChange`**: if `(E ∖ 0)/±1` is the `k`-core of `E ∖ 0` (`k` of
  characteristic `0`, in `Type`), then `(E_L ∖ 0)/±1` is the `L`-core of `E_L ∖ 0` for every
  algebraic extension `L/k`.

Proof, in two steps.

1. *Finite extensions* (`hemiRigid_baseChange_of_finite`, `hemiDescends_baseChange_of_finite`).
   An orbicurve over a finite extension `k'/k` is an orbicurve over `k` by restriction of
   scalars (`res`), and finite étale morphisms over `k'` are finite étale over `k` (`resHom`).
   The comparison morphisms `piX : res (E_{k'} ∖ 0) → E ∖ 0` and
   `piH : res ((E_{k'} ∖ 0)/±1) → (E ∖ 0)/±1` have ring maps `a ↦ [1 ⊗ a]` into a component of
   `k' ⊗_k A`, composed with orbicurve-cores' comparison isomorphisms `iotaX`, `iotaH`. They are
   finite étale: they are finite and formally unramified (base change of the separable `k → k'`,
   then a quotient and an isomorphism), so every ramification index is `1` (Mathlib
   `Ideal.ramificationIdx_eq_one`). The multiplicities of `(E ∖ 0)/±1` agree via `iotaH` and
   orbicurve-cores' `compMult`. The uniqueness and existence of morphisms to the `k`-core then
   give orbicurve-cores' rigidity `HemiRigid` and descent `HemiDescends` for `E_{k'}`.
2. *Spreading out* (`hemiRigid_of_spread`, `hemiDescends_of_spread`). Rigidity and descent over
   `L` follow from rigidity and descent over subfields containing a given finite set
   (`SpreadHyp`). This is orbicurve-cores' argument of `hemiRigid_of_complex` /
   `hemiDescends_of_complex`, copied with the subfield supplied by the hypothesis instead of a
   subfield of `ℂ`. For algebraic `L/k` the subfields are the finite extensions `k(S) ⊆ L`
   (`spreadHyp_baseChange`).

The consumer is `Iut.Anabelian.j_notMem_excJNonCM_of_isCoreOf` (`CanLiftArithClosed.lean`).
-/

noncomputable section

open TensorProduct AffOrbicurve Polynomial OrbicurveCores OrbicurveCores.Genuine
  OrbicurveCores.Transfer

namespace Iut.Anabelian.CoreAscent

section Res

variable {k k' : Type} [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']

/-- **Restriction of scalars** of an affine orbicurve along a finite extension `k'/k`: the same
coordinate ring and multiplicities, viewed over `k`. -/
abbrev res (Z : AffOrbicurve k') : AffOrbicurve k :=
  letI : Algebra k Z.A := ((algebraMap k' Z.A).comp (algebraMap k k')).toAlgebra
  haveI : IsScalarTower k k' Z.A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  { A := Z.A
    finiteType := Algebra.FiniteType.trans (S := k') inferInstance inferInstance
    not_isField := Z.not_isField
    mult := Z.mult
    mult_pos := Z.mult_pos
    finite_mult := Z.finite_mult }

/-- A finite étale morphism over `k'` is a finite étale morphism of the restrictions. -/
def resHom {Y C : AffOrbicurve k'} (q : Hom Y C) : Hom (res (k := k) Y) (res C) where
  f := { q.f.toRingHom with commutes' := fun c => q.f.commutes (algebraMap k k' c) }
  injective := q.injective
  isIntegral := q.isIntegral
  etale := q.etale

@[simp] lemma resHom_f_apply {Y C : AffOrbicurve k'} (q : Hom Y C) (a : C.A) :
    (resHom (k := k) q).f a = q.f a := rfl

end Res

/-- A formally unramified map of finite type has ramification index `1` at every prime. -/
lemma ramificationIdx_eq_one_of_formallyUnramified {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (hf : f.FormallyUnramified) (hft : f.FiniteType) (w : Ideal B) [w.IsPrime] :
    (letI := f.toAlgebra; w.ramificationIdx A) = 1 := by
  letI := f.toAlgebra
  haveI : Algebra.FormallyUnramified A B := hf
  haveI : Algebra.FiniteType A B := hft
  exact Ideal.ramificationIdx_eq_one w A

section Compare

variable {k k' : Type} [Field k] [CharZero k] [Field k'] [CharZero k'] [Algebra k k']
  [FiniteDimensional k k']

omit [CharZero k'] in
/-- `a ↦ 1 ⊗ a`, `A → k' ⊗_k A`, is formally unramified and finite (base change of the finite
separable `k → k'`). -/
lemma includeRight_props (A : Type) [CommRing A] [Algebra k A] :
    (Algebra.TensorProduct.includeRight : A →ₐ[k] k' ⊗[k] A).toRingHom.FormallyUnramified ∧
      (Algebra.TensorProduct.includeRight : A →ₐ[k] k' ⊗[k] A).toRingHom.Finite := by
  haveI : Algebra.FormallyUnramified k k' := Algebra.FormallyUnramified.of_isSeparable k k'
  have heq : (Algebra.TensorProduct.includeRight : A →ₐ[k] k' ⊗[k] A).toRingHom =
      (Algebra.TensorProduct.comm k A k').toRingHom.comp (algebraMap A (A ⊗[k] k')) := by
    ext a
    simp
  rw [heq]
  refine ⟨?_, ?_⟩
  · exact (RingHom.formallyUnramified_algebraMap.mpr inferInstance).comp
      (RingHom.FormallyUnramified.of_surjective (Algebra.TensorProduct.comm k A k').surjective)
  · exact (RingHom.Finite.of_surjective _ (Algebra.TensorProduct.comm k A k').surjective).comp
      (RingHom.finite_algebraMap.mpr inferInstance)

variable (k') in
/-- `a ↦ [1 ⊗ a]`, `A_Y → (k' ⊗_k A_Y)/𝔭`, for a minimal prime `𝔭`. -/
def rhoC (Y : AffOrbicurve k) (𝔭 : Ideal (k' ⊗[k] Y.A)) : Y.A →+* (k' ⊗[k] Y.A) ⧸ 𝔭 :=
  (Ideal.Quotient.mk 𝔭).comp
    (Algebra.TensorProduct.includeRight : Y.A →ₐ[k] k' ⊗[k] Y.A).toRingHom

omit [CharZero k] [CharZero k'] [FiniteDimensional k k'] in
lemma rhoC_injective (Y : AffOrbicurve k) {𝔭 : Ideal (k' ⊗[k] Y.A)}
    (h𝔭 : 𝔭 ∈ minimalPrimes (k' ⊗[k] Y.A)) : Function.Injective (rhoC k' Y 𝔭) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra ha0
  have h1 : (1 : k') ⊗ₜ[k] a ∈ 𝔭 := Ideal.Quotient.eq_zero_iff_mem.mp ha
  exact (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes h𝔭).ne_of_mem h1
    (one_tmul_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha0)) rfl

omit [CharZero k'] in
lemma rhoC_props (Y : AffOrbicurve k) (𝔭 : Ideal (k' ⊗[k] Y.A)) :
    (rhoC k' Y 𝔭).FormallyUnramified ∧ (rhoC k' Y 𝔭).Finite := by
  obtain ⟨h1, h2⟩ := includeRight_props (k := k) (k' := k') Y.A
  exact ⟨h1.comp (RingHom.FormallyUnramified.of_surjective Ideal.Quotient.mk_surjective),
    (RingHom.Finite.of_surjective _ Ideal.Quotient.mk_surjective).comp h2⟩

end Compare

/-- `⊥` is the minimal prime of `k' ⊗ k[x]`. -/
lemma hBot {k : Type} [Field k] [CharZero k] (k' : Type) [Field k'] [Algebra k k']
    (E : WeierstrassCurve k) [E.IsElliptic] :
    (⊥ : Ideal (k' ⊗[k] (hemi E).A)) ∈ minimalPrimes (k' ⊗[k] (hemi E).A) :=
  bot_mem_minimalPrimes_hemi (k := k') E

section Compare2

variable {k k' : Type} [Field k] [CharZero k] [Field k'] [CharZero k'] [Algebra k k']
  [FiniteDimensional k k'] (E : WeierstrassCurve k) [E.IsElliptic]

instance isElliptic_baseChange : (E.baseChange k').IsElliptic :=
  inferInstanceAs (E.map (algebraMap k k')).IsElliptic

section X

variable {E} {𝔭 : Ideal (k' ⊗[k] (punctured E).A)}
  (h𝔭 : 𝔭 ∈ minimalPrimes (k' ⊗[k] (punctured E).A))

/-- The comparison isomorphism `k'[E_{k'} ∖ 0] ≅ P` (`iotaX`), as an algebra equivalence. -/
def eX : (punctured (E.baseChange k')).A ≃ₐ[k'] (bcComp k' (punctured E) 𝔭 h𝔭).A :=
  AlgEquiv.ofBijective (iotaX E 𝔭 h𝔭).f (alphaXK_bijective E 𝔭 h𝔭)

/-- The ring map `k[E ∖ 0] → k'[E_{k'} ∖ 0]`, `a ↦ eX⁻¹ [1 ⊗ a]`. -/
def fX : (punctured E).A →+* (punctured (E.baseChange k')).A :=
  (eX h𝔭).symm.toRingHom.comp (rhoC k' (punctured E) 𝔭)

lemma fX_props : (fX h𝔭).FormallyUnramified ∧ (fX h𝔭).Finite := by
  obtain ⟨h1, h2⟩ := rhoC_props (k' := k') (punctured E) 𝔭
  exact ⟨h1.comp (RingHom.FormallyUnramified.of_surjective (eX h𝔭).symm.surjective),
    (RingHom.Finite.of_surjective _ (eX h𝔭).symm.surjective).comp h2⟩

omit [CharZero k] [CharZero k'] [FiniteDimensional k k'] in
lemma rhoC_algebraMap (Y : AffOrbicurve k) (𝔮 : Ideal (k' ⊗[k] Y.A)) (c : k) :
    rhoC k' Y 𝔮 (algebraMap k Y.A c) =
      algebraMap k' ((k' ⊗[k] Y.A) ⧸ 𝔮) (algebraMap k k' c) := by
  change Ideal.Quotient.mk 𝔮 ((1 : k') ⊗ₜ[k] algebraMap k Y.A c) =
    Ideal.Quotient.mk 𝔮 (algebraMap k' (k' ⊗[k] Y.A) (algebraMap k k' c))
  congr 1
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one c, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rfl

/-- `fX` as a `k`-algebra map into the restriction of scalars. -/
def fXAlg : (punctured E).A →ₐ[k] (res (k := k) (punctured (E.baseChange k'))).A :=
  { fX h𝔭 with
    commutes' := fun c => by
      change (eX h𝔭).symm (rhoC k' (punctured E) 𝔭 (algebraMap k _ c)) = _
      rw [rhoC_algebraMap]
      exact (eX h𝔭).symm.commutes (algebraMap k k' c) }

/-- **`res (E_{k'} ∖ 0) → E ∖ 0`**: the base change map, a finite étale morphism over `k`. -/
def piX : Hom (res (k := k) (punctured (E.baseChange k'))) (punctured E) where
  f := fXAlg h𝔭
  injective := (eX h𝔭).symm.injective.comp (rhoC_injective (punctured E) h𝔭)
  isIntegral := (fX_props h𝔭).2.to_isIntegral
  etale w hw := by
    haveI := hw.isPrime
    have h := ramificationIdx_eq_one_of_formallyUnramified (fX h𝔭) (fX_props h𝔭).1
      (fX_props h𝔭).2.finiteType w
    exact (congrArg (· * 1) h).trans rfl

lemma piX_x : (piX h𝔭).f (hemiMap E X) = hemiMap (E.baseChange k') X := by
  change (eX h𝔭).symm (Ideal.Quotient.mk 𝔭 ((1 : k') ⊗ₜ[k] hemiMap E X)) = _
  rw [AlgEquiv.symm_apply_eq]
  exact (iotaX_f_x E 𝔭 h𝔭).symm

end X

section H

omit [CharZero k'] [FiniteDimensional k k'] [E.IsElliptic] in
/-- The multiplicity of a base-change component is `compMult` (by definition). -/
lemma bcComp_mult (Y : AffOrbicurve k) (𝔮 : Ideal (k' ⊗[k] Y.A))
    (h𝔮 : 𝔮 ∈ minimalPrimes (k' ⊗[k] Y.A)) (w : Ideal (bcComp k' Y 𝔮 h𝔮).A) :
    (bcComp k' Y 𝔮 h𝔮).mult w = compMult k' Y 𝔮 w := rfl

variable (k')

/-- The comparison isomorphism `Q ≅ k'[x]` (`iotaH`), as an algebra equivalence. -/
def eH : (bcComp k' (hemi E) ⊥ (hBot k' E)).A ≃ₐ[k'] (hemi (E.baseChange k')).A :=
  (AlgEquiv.ofBijective (iotaH E ⊥ (hBot k' E)).f (alphaH_bijective E ⊥ (hBot k' E))).symm

/-- The ring map `k[x] → k'[x]`, `a ↦ [1 ⊗ a]`. -/
def fH : (hemi E).A →+* (hemi (E.baseChange k')).A :=
  (eH k' E).toRingHom.comp (rhoC k' (hemi E) ⊥)

lemma fH_props : (fH k' E).FormallyUnramified ∧ (fH k' E).Finite := by
  obtain ⟨h1, h2⟩ := rhoC_props (k' := k') (hemi E) ⊥
  exact ⟨h1.comp (RingHom.FormallyUnramified.of_surjective (eH k' E).surjective),
    (RingHom.Finite.of_surjective _ (eH k' E).surjective).comp h2⟩

/-- `fH` as a `k`-algebra map into the restriction of scalars. -/
def fHAlg : (hemi E).A →ₐ[k] (res (k := k) (hemi (E.baseChange k'))).A :=
  { fH k' E with
    commutes' := fun c => by
      change (eH k' E) (rhoC k' (hemi E) ⊥ (algebraMap k _ c)) = _
      rw [rhoC_algebraMap]
      exact (eH k' E).commutes (algebraMap k k' c) }

/-- **`res ((E_{k'} ∖ 0)/±1) → (E ∖ 0)/±1`**: the base change map, finite étale over `k`. -/
def piH : Hom (res (k := k) (hemi (E.baseChange k'))) (hemi E) where
  f := fHAlg k' E
  injective := (eH k' E).injective.comp (rhoC_injective (hemi E) (hBot k' E))
  isIntegral := (fH_props k' E).2.to_isIntegral
  etale w hw := by
    haveI := hw.isPrime
    have h := ramificationIdx_eq_one_of_formallyUnramified (fH k' E) (fH_props k' E).1
      (fH_props k' E).2.finiteType w
    refine (congrArg (· * (hemi (E.baseChange k')).mult w) h).trans ?_
    rw [one_mul]
    -- the étale condition of `iotaH` at `v = eH⁻¹(w)`
    set v : Ideal (bcComp k' (hemi E) ⊥ (hBot k' E)).A := w.comap (eH k' E).toRingHom with hv
    have hvmax : v.IsMaximal := Ideal.comap_isMaximal_of_surjective _ (eH k' E).surjective
    have hiota := (iotaH E ⊥ (hBot k' E)).ramIdx_mul_mult v hvmax
    have he : (iotaH E ⊥ (hBot k' E)).ramIdx v = 1 :=
      ramificationIdx_eq_one_of_bijective (alphaH E ⊥ (hBot k' E)).toRingHom
        (alphaH_bijective E ⊥ (hBot k' E)) v
    have hc : v.comap (iotaH E ⊥ (hBot k' E)).f = w := by
      ext x
      change (eH k' E) ((iotaH E ⊥ (hBot k' E)).f x) ∈ w ↔ x ∈ w
      have : (eH k' E) ((iotaH E ⊥ (hBot k' E)).f x) = x :=
        (AlgEquiv.ofBijective (iotaH E ⊥ (hBot k' E)).f
          (alphaH_bijective E ⊥ (hBot k' E))).symm_apply_apply x
      rw [this]
    rw [hc, he, one_mul] at hiota
    rw [← hiota, bcComp_mult]
    -- the contraction is a maximal ideal of `k[x]`, hence nonzero
    have hmax : (w.comap (fH k' E)).IsMaximal := by
      letI := (fH k' E).toAlgebra
      haveI : Algebra.IsIntegral (hemi E).A (hemi (E.baseChange k')).A :=
        ⟨(fH_props k' E).2.to_isIntegral⟩
      exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal w
    have hne : w.comap (fH k' E) ≠ ⊥ :=
      Ring.ne_bot_of_isMaximal_of_not_isField hmax (hemi E).not_isField
    simp only [compMult]
    split_ifs with h0
    · exact absurd h0 hne
    · rfl

lemma piH_X : (piH k' E).f X = (X : k'[X]) := by
  change (eH k' E) (Ideal.Quotient.mk ⊥ ((1 : k') ⊗ₜ[k] (X : k[X]))) = _
  rw [eH, AlgEquiv.symm_apply_eq]
  exact (iotaH_f_x E ⊥ (hBot k' E)).symm

end H

/-- **Rigidity over a finite extension** from the core property over `k`. -/
theorem hemiRigid_baseChange_of_finite (h : IsCoreOf (punctured E) (hemi E)) :
    HemiRigid (E.baseChange k') := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (k' ⊗[k] (punctured E).A)
  obtain ⟨𝔭, h𝔭, -⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ M)
  intro Z p φ
  let pK : Hom (res (k := k) Z) (punctured E) := (resHom p).comp (piX h𝔭)
  let φK : Hom (res (k := k) Z) (hemi E) := (resHom φ).comp (piH k' E)
  have hZ : LocBar (punctured E) (res (k := k) Z) := ⟨res Z, ⟨pK⟩, ⟨Hom.id _⟩⟩
  haveI := (h.2 _ hZ).2
  have heq : φK = pK.comp (hemiHom E) := Subsingleton.elim _ _
  have h1 := congrArg (fun ψ : Hom (res (k := k) Z) (hemi E) => ψ.f X) heq
  simp only [φK, pK, Hom.comp_f, AlgHom.comp_apply, hemiHom_f] at h1
  rw [piH_X, piX_x] at h1
  exact h1

/-- **Descent over a finite extension** from the core property over `k`. -/
theorem hemiDescends_baseChange_of_finite (h : IsCoreOf (punctured E) (hemi E)) :
    HemiDescends (E.baseChange k') := by
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (k' ⊗[k] (punctured E).A)
  obtain ⟨𝔭, h𝔭, -⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ M)
  intro Z Y p q
  let pK : Hom (res (k := k) Z) (punctured E) := (resHom p).comp (piX h𝔭)
  have hY : LocBar (punctured E) (res (k := k) Y) := ⟨res Z, ⟨pK⟩, ⟨resHom q⟩⟩
  obtain ⟨⟨ψ⟩, -⟩ := h.2 _ hY
  have hZ : LocBar (punctured E) (res (k := k) Z) := ⟨res Z, ⟨pK⟩, ⟨Hom.id _⟩⟩
  haveI := (h.2 _ hZ).2
  have heq : (resHom q).comp ψ = pK.comp (hemiHom E) := Subsingleton.elim _ _
  refine ⟨ψ.f X, ?_⟩
  have h1 := congrArg (fun χ : Hom (res (k := k) Z) (hemi E) => χ.f X) heq
  simp only [pK, Hom.comp_f, AlgHom.comp_apply, hemiHom_f] at h1
  rw [piX_x] at h1
  exact h1

end Compare2

section Spread

/-- **Spreading-out hypothesis** for an elliptic curve `E` over `L`: every finite subset of `L`
lies in (the image of) a subfield `k₀ → L` over which every model `E₀` of `E` satisfies rigidity
and descent. -/
def SpreadHyp {L : Type} [Field L] (E : WeierstrassCurve L) : Prop :=
  ∀ S : Set L, S.Finite → ∃ (k₀ : Type) (_ : Field k₀) (_ : CharZero k₀) (ι : k₀ →+* L),
    S ⊆ Set.range ι ∧ ∀ (E₀ : WeierstrassCurve k₀) [E₀.IsElliptic],
      (letI := ι.toAlgebra; E₀.baseChange L = E) → HemiRigid E₀ ∧ HemiDescends E₀

variable {L : Type} [Field L] [CharZero L] (E : WeierstrassCurve L) [E.IsElliptic]

/-- **Rigidity from spreading out** (the argument of orbicurve-cores' `hemiRigid_of_complex`,
with the subfield supplied by `SpreadHyp`). -/
theorem hemiRigid_of_spread (h : SpreadHyp E) : HemiRigid E := by
  intro Z p φ
  let s : Fin 3 → Z.A := ![p.f (hemiMap E X), p.f (yA E), φ.f X]
  obtain ⟨m, r, P, hP⟩ := exists_presentation (k := L) s
  let S : Set L := P.coeffs ∪ {E.a₁, E.a₂, E.a₃, E.a₄, E.a₆}
  have hS : S.Finite := P.finite_coeffs.union (by simp)
  obtain ⟨k₀, _, _, ι, hι, hspread⟩ := h S hS
  letI : Algebra k₀ L := ι.toAlgebra
  obtain ⟨E₀, hE₀⟩ := exists_weierstrass_model (k₀ := k₀) E
    (fun x hx ↦ hι (Set.mem_union_right _ hx))
  haveI : E₀.IsElliptic := isElliptic_of_baseChange (k := L) E₀ (hE₀ ▸ inferInstance)
  obtain ⟨hR, -⟩ := hspread E₀ hE₀
  subst hE₀
  obtain ⟨A₀, _, _, _, e, hgen, -⟩ :=
    exists_model.{0, 0} (k₀ := k₀) P fun x hx ↦ hι (Set.mem_union_left _ hx)
  obtain ⟨x₀, hx₀⟩ := hgen (Fin.castAdd m 0)
  obtain ⟨y₀, hy₀⟩ := hgen (Fin.castAdd m 1)
  obtain ⟨f₀, hf₀⟩ := hgen (Fin.castAdd m 2)
  rw [hP] at hx₀ hy₀ hf₀
  have hZ : MultDefinedOver Z e :=
    multDefinedOver_of_forall.{0, 0} e (Genuine.mult_eq_one_of_hom _ p)
  have h₀ := hR _ (modelPunctured (k := L) E₀ e hZ p x₀ y₀ hx₀ hy₀)
    (modelHemi (k := L) E₀ e hZ φ f₀ hf₀)
  have h₁ := congrArg (rhoM Z e) h₀
  rw [rhoM_modelHemi_X, rhoM_modelPunctured_x] at h₁
  exact h₁

/-- **Descent from spreading out** (the argument of orbicurve-cores' `hemiDescends_of_complex`,
with the subfield supplied by `SpreadHyp`). -/
theorem hemiDescends_of_spread (h : SpreadHyp E) : HemiDescends E := by
  classical
  intro Z Y p q
  have hgens : ∀ w : Ideal Y.A, ∃ F : Finset Y.A, w = Ideal.span F := fun w ↦
    let ⟨F, hF⟩ := (IsNoetherian.noetherian w : w.FG)
    ⟨F, hF.symm⟩
  choose F hF using hgens
  let T := {w : Ideal Y.A | w.IsMaximal ∧ Y.mult w ≠ 1}
  let G : Set Y.A := ⋃ w ∈ T, (F w : Set Y.A)
  have hG : G.Finite := Y.finite_mult.biUnion fun w _ ↦ (F w).finite_toSet
  let tY : Fin hG.toFinset.card → Y.A := fun i ↦ (hG.toFinset.equivFin.symm i : Y.A)
  obtain ⟨mY, rY, PY, hPY⟩ := exists_presentation (k := L) tY
  let s : Fin (2 + (hG.toFinset.card + mY)) → Z.A :=
    Fin.append ![p.f (hemiMap E X), p.f (yA E)] fun i ↦ q.f (PY.val i)
  obtain ⟨mZ, rZ, PZ, hPZ⟩ := exists_presentation (k := L) s
  let S : Set L := PZ.coeffs ∪ PY.coeffs ∪ {E.a₁, E.a₂, E.a₃, E.a₄, E.a₆}
  have hS : S.Finite := (PZ.finite_coeffs.union PY.finite_coeffs).union (by simp)
  obtain ⟨k₀, _, _, ι, hι, hspread⟩ := h S hS
  letI : Algebra k₀ L := ι.toAlgebra
  obtain ⟨E₀, hE₀⟩ := exists_weierstrass_model (k₀ := k₀) E
    (fun x hx ↦ hι (Set.mem_union_right _ hx))
  haveI : E₀.IsElliptic := isElliptic_of_baseChange (k := L) E₀ (hE₀ ▸ inferInstance)
  obtain ⟨-, hD⟩ := hspread E₀ hE₀
  subst hE₀
  obtain ⟨A₀, _, _, _, eZ, hgenZ, -⟩ := exists_model.{0, 0} (k₀ := k₀) PZ
    fun x hx ↦ hι (Set.mem_union_left _ (Set.mem_union_left _ hx))
  obtain ⟨B₀, _, _, _, eY, hgenY, hpolyY⟩ := exists_model.{0, 0} (k₀ := k₀) PY
    fun x hx ↦ hι (Set.mem_union_left _ (Set.mem_union_right _ hx))
  obtain ⟨x₀, hx₀⟩ := hgenZ (Fin.castAdd mZ (Fin.castAdd _ 0))
  obtain ⟨y₀, hy₀⟩ := hgenZ (Fin.castAdd mZ (Fin.castAdd _ 1))
  rw [hPZ] at hx₀ hy₀
  simp only [s, Fin.append_left] at hx₀ hy₀
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] at hx₀ hy₀
  have hZ : MultDefinedOver Z eZ :=
    multDefinedOver_of_forall.{0, 0} eZ (Genuine.mult_eq_one_of_hom _ p)
  have hY : MultDefinedOver Y eY := multDefinedOver_of_gens.{0, 0} eY fun w hw hm ↦
    ⟨F w, hF w, fun x hx ↦ by
      have hxG : x ∈ hG.toFinset := hG.mem_toFinset.mpr (Set.mem_biUnion ⟨hw, hm⟩ hx)
      obtain ⟨b, hb⟩ := hgenY (Fin.castAdd mY (hG.toFinset.equivFin ⟨x, hxG⟩))
      refine ⟨b, hb.trans ?_⟩
      rw [hPY]
      simp [tY]⟩
  have hq : ∀ b, ∃ a, rhoM Z eZ a = q.f (rhoM Y eY b) := by
    intro b
    obtain ⟨f, hf⟩ := hpolyY b
    rw [rhoM_apply, hf]
    have h1 : q.f (MvPolynomial.eval₂ ((algebraMap L Y.A).comp (algebraMap k₀ L)) PY.val f) =
        MvPolynomial.eval₂ ((algebraMap L Z.A).comp (algebraMap k₀ L)) (fun i ↦ q.f (PY.val i))
          f := by
      refine (MvPolynomial.hom_eval₂ f _ q.f.toRingHom PY.val).trans ?_
      congr 1
      exact RingHom.ext fun c ↦ q.f.commutes _
    rw [h1]
    refine eval₂_mem_range.{0, 0} eZ _ (fun i ↦ ?_) f
    obtain ⟨a, ha⟩ := hgenZ (Fin.castAdd mZ (Fin.natAdd 2 i))
    rw [hPZ] at ha
    simp only [s, Fin.append_right] at ha
    exact ⟨a, ha⟩
  obtain ⟨f₀, hf₀⟩ := hD _ _ (modelPunctured (k := L) E₀ eZ hZ p x₀ y₀ hx₀ hy₀)
    (modelHom eZ eY q hq hZ hY)
  refine ⟨rhoM Y eY f₀, ?_⟩
  rw [← rhoM_modelHom eZ eY q hq hZ hY, hf₀, rhoM_modelPunctured_x]

end Spread

section Ascent

variable {k L : Type} [Field k] [CharZero k] [Field L] [CharZero L] [Algebra k L]
  [Algebra.IsAlgebraic k L]
  (E : WeierstrassCurve k) [E.IsElliptic]

omit [CharZero L] in
/-- Over an algebraic extension, `SpreadHyp` holds for `E_L` if `(E ∖ 0)/±1` is the `k`-core of
`E ∖ 0`: the subfields are the finite subextensions `k(S) ⊆ L`. -/
theorem spreadHyp_baseChange (h : IsCoreOf (punctured E) (hemi E)) :
    SpreadHyp (E.baseChange L) := by
  intro S hS
  let k₀ := IntermediateField.adjoin k S
  haveI : Finite S := hS.to_subtype
  haveI : FiniteDimensional k k₀ := IntermediateField.finiteDimensional_adjoin
    fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  refine ⟨k₀, inferInstance, inferInstance, (IntermediateField.val k₀).toRingHom,
    fun x hx => ⟨⟨x, IntermediateField.subset_adjoin k S hx⟩, rfl⟩, fun E₀ _ hE₀ => ?_⟩
  have key : ∀ (a : k₀) (b : k), (a : L) = algebraMap k L b → a = algebraMap k k₀ b :=
    fun a b hab => Subtype.ext hab
  have hE : E₀ = E.baseChange k₀ := by
    refine WeierstrassCurve.ext ?_ ?_ ?_ ?_ ?_
    · exact key _ _ (congrArg WeierstrassCurve.a₁ hE₀)
    · exact key _ _ (congrArg WeierstrassCurve.a₂ hE₀)
    · exact key _ _ (congrArg WeierstrassCurve.a₃ hE₀)
    · exact key _ _ (congrArg WeierstrassCurve.a₄ hE₀)
    · exact key _ _ (congrArg WeierstrassCurve.a₆ hE₀)
  subst hE
  exact ⟨hemiRigid_baseChange_of_finite E h, hemiDescends_baseChange_of_finite E h⟩

/-- **Ascent of the hemi-elliptic core along algebraic extensions** ([CanLift] Prop. 2.3 (i),
the direction "`k`-core ⇒ `k^sep`-core", for `E ∖ 0` and its core `(E ∖ 0)/±1`): if
`(E ∖ 0)/±1` is the `k`-core of `E ∖ 0`, then `(E_L ∖ 0)/±1` is the `L`-core of `E_L ∖ 0` for
every algebraic extension `L/k`. -/
theorem isCoreOf_hemi_baseChange (h : IsCoreOf (punctured E) (hemi E)) :
    IsCoreOf (punctured (E.baseChange L)) (hemi (E.baseChange L)) := by
  haveI : (E.baseChange L).IsElliptic := inferInstanceAs (E.map (algebraMap k L)).IsElliptic
  exact isCoreOf_hemi_of _ (hemiDescends_of_spread _ (spreadHyp_baseChange E h))
    (hemiRigid_of_spread _ (spreadHyp_baseChange E h))

end Ascent

end Iut.Anabelian.CoreAscent
