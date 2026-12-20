/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Reconstruction.Thm19.ArithBridgeGk
import Iut.Reconstruction.Thm19.EllipticNF
import Iut.Reconstruction.Cusp.HemiGenuine
import Iut.Multiradial.PrimeStrip.FieldLiftNF

/-!
# The field statement at `v`, step (a): the genuine `π₁(E ∖ {O})` as the arithmetic `Π_U`

Step (a) of the MR9 "Wave 3" plan (`Plans/MR9Plan.md`) for the field statement at `v` (the open
input of MR21's reduction of the `p`-fixing lifts, without continuity): the bridge between iut's
genuine fundamental group `Orbicurve.genuinePi1` (with `piConstX : π₁(X) → Gal(k̄ / k)`,
`piToGX`) and curves-jacobian's étale `arithmeticExt Ω C hc` (`Π_U ↠ G_K`, on which the Belyi
cuspidalisation and the decomposition groups of [AbsTopIII] Thm 1.9 (a) are stated,
`Thm19/DecompIsoPadic.lean`), over any field `K` of characteristic `0` with slim `G_K` (in
particular a finite extension of `ℚ_p`, `isSlimGk_padic`), not only over number fields.

* `Thm19/ArithBridge.lean`, `ArithBridgeDecomp.lean`, `ArithBridgeGk.lean` are generalised from
  `[NumberField K]` to `[CharZero K] [IsSlimGk K Ω]` (their proofs never used `NumberField`):
  `piBridge`, `gkBridge`, `gkBridge_piToGk`, `projGk_piBridge_eq_one_iff`,
  `map_decompH_piBridge`, `mem_cusps_iff_piBridge` hold over `K_v`.
* `kbarHemi`: `k̄ ⊆ k(E)^alg` (iut) `≃ₐ[K] k̄ ⊆ K(Ē)^alg` (curves-jacobian), and
  **`kbarHemi_piConstX`**: under it and `genuinePi1HemiXEquiv`, iut's `piConstX` is
  curves-jacobian's `piToGk` (restriction to the constants); `piConstX_eq_one_iff`.
* **`piXArith`**: `π₁(E ∖ {O}) ≃ₜ* Π_U` of `arithmeticExt Ω (hypCurveE E)`, with
  **`pr_piXArith`** (`pr ∘ piXArith = gkBridge ∘ piToGk ∘ genuinePi1HemiXEquiv`) and
  **`pr_piXArith_eq_one_iff`** (it matches the geometric subgroups `Δ = ker piConstX` and
  `ker pr`): an isomorphism of the extensions `1 → Δ → Π → G_K → 1`.
* **Transfer to `\bar{ℚ}`**: `ConjConst X` (every automorphism of `π₁(X)` acts on `Gal(k̄ / k)`
  through `piConstX` as conjugation by a field automorphism of `k̄`; a definition, not assumed
  anywhere) and **`fieldLiftAlgOf_piToGX_of_conj`**: `ConjConst X → FieldLiftAlgOf (piToGX X p)`
  for any model orbicurve `X` over `k` algebraic over `ℚ_p` (transport the automorphism of `k̄`
  to `\bar{ℚ}_p` along `kbarEquiv` and restrict it to `\bar{ℚ}`, `qbarRestrict`).
  **`conjConst_oncePunctured_of_conj`**: for `X = E ∖ {O}`, `ConjConst X` follows from the same
  property of curves-jacobian's Galois model `Pi (curveGaloisData K (transcendental_xN E))`, which
  is the form of the conclusion of [AbsTopIII] Thm 1.9 in `Thm19/AutConj.lean`
  (`exists_conj_of_aut`, over number fields). At `v`: `fieldLiftEtAlg_of_conjConst`
  (`ConjConst (Xv D v)` gives the field statement at `v`).
* **The `\bar{ℚ}`-form** (the shape of the local Thm 1.9, whose NF-portion is `\bar{ℚ}(X)`, so that
  its `σ` lives on `\bar{ℚ}`, not on `k̄ = \bar{K_v}`): `NFConj E αX` (definition) and
  **`fieldLiftAlgOf_oncePunctured_of_nfConj`**: if the automorphisms of `π₁(E ∖ {O})` preserve
  `Δ` and every `Δ`-preserving automorphism of the Galois model of `E ∖ {O}` has a compatible
  field automorphism of `\bar{ℚ} ⊆ k̄`, then `FieldLiftAlgOf` for `piToGX` of `E ∖ {O}`
  (`kbarHemiEquiv`, `piToGX_kbarHemiEquiv`).

This file proves no case of the field statement at `v`; it supplies the bridge on which the local
[AbsTopIII] Thm 1.9 (steps (b), (c)) is to be stated. **What remains** (TODO(MR9)/(MR21)):
(b) NF-points go to NF-points under `Aut(Π_{X_v})`; (c) the local `RecTripleIso` on NF-stages over
`K_v` (`NFConj` for every automorphism of `Pi (curveGaloisData K_v _)` preserving `Δ`, the
local form of `exists_conj_of_aut`, with `σ` on `\bar{ℚ}`); that automorphisms of `Π_v` preserve
`Δ_v` ([AbsAnab] Lemma 1.3.8, a debt of MR13/MR2); and the passage from `π₁(X_v)`,
`X_v = E_v ∖ {O}`, to the open subgroup `Π_v = π₁(X̲_v)` (`X̲_v` of type `(1, ℓ-tors)`,
`Xv D v`): either a local self-commensuration of `π₁(C_v)` (`HodgeTheater/ExtendAut.lean`,
`exists_extend`, as `piCmod_selfComm` over number fields) or a Galois model of `X̲_v` itself.
-/

open CategoryTheory AlgebraicGeometry CurvesJacobian CurvesJacobian.Cusp Belyi Belyi.Anabelian
  Pi1.Orbifold AffOrbicurve Topology KummerTheory KummerTheory.Curve Iut.Anabelian
  Iut.Reconstruction Iut.Reconstruction.Thm19 Iut.Reconstruction.HemiGenuine

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

/-! ### The constants -/

section Kbar

variable {K : Type} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]

/-- **`k̄` in iut's `k(E)^alg` and in curves-jacobian's `K(Ē)^alg`**: the restriction of
`hemiOmegaAlgEquiv` to the algebraic closures of `K`. -/
def kbarHemi :
    algebraicClosure K (Genuine.Ω E) ≃ₐ[K] algebraicClosure K (FFClosure (curveE E)) :=
  (hemiOmegaAlgEquiv E).algebraicClosure

lemma coe_kbarHemi (z : algebraicClosure K (Genuine.Ω E)) :
    (kbarHemi E z : FFClosure (curveE E)) = hemiOmegaEquiv E (z : Genuine.Ω E) := rfl

/-- **`piConstX` is curves-jacobian's `piToGk`** (restriction to the constants) under
`genuinePi1HemiXEquiv` and `kbarHemi`, for `X = E ∖ {O}`. -/
theorem kbarHemi_piConstX (x : (Orbicurve.oncePunctured E).genuinePi1)
    (z : algebraicClosure K (Genuine.Ω E)) :
    kbarHemi E (piConstX (Orbicurve.oncePunctured E) x z) =
      piToGk (curveGaloisData K (transcendental_xN E)) (genuinePi1HemiXEquiv E x)
        (kbarHemi E z) := by
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective x
  apply Subtype.ext
  rw [coe_kbarHemi]
  -- `piConstX` on `h` is `galResConst ∘ galEquiv`; `galEquiv` is irreducible (`galEquivOfEq`)
  change hemiOmegaEquiv E
      ((CurvesJacobian.Cusp.galResConst (Genuine.xG E) (Genuine.galEquiv E h.1) z :
      algebraicClosure K (Genuine.Ω E)) : Genuine.Ω E) = _
  rw [CurvesJacobian.Cusp.galResConst_apply, Genuine.galEquiv_apply]
  change hemiOmegaEquiv E (h.1 (z : Genuine.Ω E)) =
    algebraMap (algebraicClosure K (FFClosure (curveE E))) (FFClosure (curveE E))
      (hToGk (curveGaloisData K (transcendental_xN E))
        (restrictH (hemiGalEquiv E) (mem_Hgp_false_iff E) h) (kbarHemi E z))
  rw [algebraMap_hToGk_apply]
  exact (hemiGalEquiv_apply' E h.1 z).symm

/-- The geometric subgroups correspond: `piConstX x = 1` iff `piToGk` of its image is `1`. -/
theorem piConstX_eq_one_iff (x : (Orbicurve.oncePunctured E).genuinePi1) :
    piConstX (Orbicurve.oncePunctured E) x = 1 ↔
      piToGk (curveGaloisData K (transcendental_xN E)) (genuinePi1HemiXEquiv E x) = 1 := by
  constructor
  · intro h
    refine AlgEquiv.ext fun w => ?_
    obtain ⟨z, rfl⟩ := (kbarHemi E).surjective w
    rw [← kbarHemi_piConstX, h]
    rfl
  · intro h
    refine AlgEquiv.ext fun z => (kbarHemi E).injective ?_
    rw [kbarHemi_piConstX, h]
    rfl

end Kbar

/-! ### `π₁(E ∖ {O}) ≃ₜ* Π_U` of `arithmeticExt` -/

section Arith

variable {K : Type} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]
  (Ω : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] [CharZero Ω]
  [IsSlimGk K Ω]

instance fact_compl_hypCurveE :
    Fact ((hypCurveE E).U : Set (hypCurveE E).Xbar)ᶜ.Nonempty :=
  ⟨compl_XE_nonempty E⟩

/-- **The genuine `π₁(E ∖ {O})` is the arithmetic `Π_U` of `arithmeticExt`** over any `K` of
characteristic `0` with slim `G_K` (`genuinePi1HemiXEquiv`, then `piBridge`). -/
def piXArith : (Orbicurve.oncePunctured E).genuinePi1 ≃ₜ*
    (arithmeticExt Ω (hypCurveE E) (compl_XE_nonempty E)).Pi :=
  (genuinePi1HemiXEquiv E).trans
    (piBridge (Ω := Ω) (C := hypCurveE E) (transcendental_xN E) (XE_eq_chartOne E))

lemma piXArith_apply (x : (Orbicurve.oncePunctured E).genuinePi1) :
    piXArith E Ω x =
      piBridge (Ω := Ω) (C := hypCurveE E) (transcendental_xN E) (XE_eq_chartOne E)
        (genuinePi1HemiXEquiv E x) := by
  rw [piXArith, ContinuousMulEquiv.trans_apply]
  rfl

/-- **`piXArith` lies over `G_K`**: `pr ∘ piXArith = gkBridge ∘ piToGk ∘ genuinePi1HemiXEquiv`. -/
theorem pr_piXArith (x : (Orbicurve.oncePunctured E).genuinePi1) :
    (arithmeticExt Ω (hypCurveE E) (compl_XE_nonempty E)).pr (piXArith E Ω x) =
      gkBridge (Ω := Ω) (C := hypCurveE E) (transcendental_xN E) (XE_eq_chartOne E)
        (piToGk (curveGaloisData K (transcendental_xN E)) (genuinePi1HemiXEquiv E x)) := by
  rw [piXArith_apply]
  exact (gkBridge_piToGk (Ω := Ω) (C := hypCurveE E) (transcendental_xN E) (XE_eq_chartOne E)
    _).symm

/-- **`piXArith` matches the geometric subgroups**: `Δ = ker piConstX` goes onto `ker pr`. -/
theorem pr_piXArith_eq_one_iff (x : (Orbicurve.oncePunctured E).genuinePi1) :
    (arithmeticExt Ω (hypCurveE E) (compl_XE_nonempty E)).pr (piXArith E Ω x) = 1 ↔
      piConstX (Orbicurve.oncePunctured E) x = 1 := by
  rw [piXArith_apply, piConstX_eq_one_iff]
  exact projGk_piBridge_eq_one_iff (Ω := Ω) (C := hypCurveE E) (transcendental_xN E)
    (XE_eq_chartOne E) _

end Arith

/-! ### Transfer to `\bar{ℚ} ⊆ \bar{ℚ}_p` -/

section Transfer

variable {k : Type} [Field k] [CharZero k] (X : Orbicurve k)

/-- **The conjugation property of `π₁(X)`**: every automorphism `α` of `π₁(X)` acts on
`Gal(k̄ / k)` (through `piConstX`) as conjugation by a field automorphism of `k̄`. -/
def ConjConst : Prop :=
  ∀ α : X.genuinePi1 ≃ₜ* X.genuinePi1, ∃ σ : kbar X ≃+* kbar X,
    ∀ (g : X.genuinePi1) (z : kbar X), piConstX X (α g) z = σ (piConstX X g (σ.symm z))

variable (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [Algebra.IsAlgebraic ℚ_[p] k]

lemma piToGX_apply (g : X.genuinePi1) (y : PadicAlgCl p) :
    piToGX X p g y = kbarEquiv X p (piConstX X g ((kbarEquiv X p).symm y)) := rfl

/-- **Transfer to `\bar{ℚ}`**: the conjugation property of `π₁(X)` gives `FieldLiftAlgOf` for
`piToGX X p` (transport the automorphism of `k̄` to `\bar{ℚ}_p` along `kbarEquiv` and restrict it
to `\bar{ℚ}`). -/
theorem fieldLiftAlgOf_piToGX_of_conj (h : ConjConst X) : FieldLiftAlgOf (piToGX X p) := by
  intro α
  obtain ⟨σ, hσ⟩ := h α
  let τ : PadicAlgCl p ≃+* PadicAlgCl p :=
    ((kbarEquiv X p).symm.trans σ).trans (kbarEquiv X p)
  refine ⟨qbarRestrict τ, fun g x y hy => ?_⟩
  change τ (y : PadicAlgCl p) = piToGX X p (α g) (τ (x : PadicAlgCl p))
  rw [hy, piToGX_apply, piToGX_apply, hσ]
  simp only [τ, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]

/-- **For `X = E ∖ {O}`, the conjugation property is that of curves-jacobian's Galois model**
`Pi (curveGaloisData K (transcendental_xN E))` (the form of the conclusion of [AbsTopIII]
Thm 1.9 in `Thm19/AutConj.lean`, `exists_conj_of_aut`), transported along
`genuinePi1HemiXEquiv` and `kbarHemi`. -/
theorem conjConst_oncePunctured_of_conj {K : Type} [Field K] [CharZero K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (h : ∀ αX : Pi (curveGaloisData K (transcendental_xN E)) ≃ₜ*
        Pi (curveGaloisData K (transcendental_xN E)),
      ∃ σ : algebraicClosure K (FFClosure (curveE E)) ≃+*
          algebraicClosure K (FFClosure (curveE E)),
        ∀ (q : Pi (curveGaloisData K (transcendental_xN E)))
          (w : algebraicClosure K (FFClosure (curveE E))),
          piToGk (curveGaloisData K (transcendental_xN E)) (αX q) w =
            σ (piToGk (curveGaloisData K (transcendental_xN E)) q (σ.symm w))) :
    ConjConst (Orbicurve.oncePunctured E) := by
  intro α
  let e := genuinePi1HemiXEquiv E
  let αX : Pi (curveGaloisData K (transcendental_xN E)) ≃ₜ*
      Pi (curveGaloisData K (transcendental_xN E)) := (e.symm.trans α).trans e
  have he : ∀ g, αX (e g) = e (α g) := fun g => by
    change e (α (e.symm (e g))) = e (α g)
    rw [ContinuousMulEquiv.symm_apply_apply]
  obtain ⟨σ, hσ⟩ := h αX
  let κ := (kbarHemi E).toRingEquiv
  have hκ : ∀ y, κ y = kbarHemi E y := fun _ => rfl
  refine ⟨(κ.trans σ).trans κ.symm, fun g z => κ.injective ?_⟩
  have h1 := hσ (e g) (κ z)
  rw [he] at h1
  change κ (piConstX _ (α g) z) = κ (κ.symm (σ (κ (piConstX _ g (κ.symm (σ.symm (κ z)))))))
  rw [RingEquiv.apply_symm_apply]
  rw [hκ, kbarHemi_piConstX, ← hκ, h1, hκ (piConstX _ g _), kbarHemi_piConstX, ← hκ,
    RingEquiv.apply_symm_apply]

end Transfer

/-! ### The `\bar{ℚ}`-form (the shape of the local [AbsTopIII] Thm 1.9) -/

section NF

variable {k : Type} [Field k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic]

/-- **The conjugation property on the algebraic numbers** for an automorphism `αX` of the Galois
model `Pi (curveGaloisData k (transcendental_xN E))`: some field automorphism `σ` of
`\bar{ℚ} ⊆ k̄` is compatible with `αX` (if `y = g · x` then `σ y = αX(g) · σ x`). Over a finite
extension of `ℚ_p` this (not the conjugation of all of `k̄ = \bar{k}`) is what the local
[AbsTopIII] Thm 1.9 reconstructs: the NF-portion is `\bar{ℚ}(X)`. A definition, not assumed
anywhere. -/
def NFConj (αX : Pi (curveGaloisData k (transcendental_xN E)) ≃ₜ*
    Pi (curveGaloisData k (transcendental_xN E))) : Prop :=
  ∃ σ : algebraicClosure ℚ (algebraicClosure k (FFClosure (curveE E))) ≃+*
      algebraicClosure ℚ (algebraicClosure k (FFClosure (curveE E))),
    ∀ (q : Pi (curveGaloisData k (transcendental_xN E)))
      (x y : algebraicClosure ℚ (algebraicClosure k (FFClosure (curveE E)))),
      (y : algebraicClosure k (FFClosure (curveE E))) =
          piToGk (curveGaloisData k (transcendental_xN E)) q x →
        (σ y : algebraicClosure k (FFClosure (curveE E))) =
          piToGk (curveGaloisData k (transcendental_xN E)) (αX q) (σ x)

variable (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] k] [Algebra.IsAlgebraic ℚ_[p] k]

/-- `k̄` of curves-jacobian's Galois model `≃ \bar{ℚ}_p` (through iut's `k̄`, `kbarEquiv`). -/
def kbarHemiEquiv : algebraicClosure k (FFClosure (curveE E)) ≃+* PadicAlgCl p :=
  (kbarHemi E).toRingEquiv.symm.trans (kbarEquiv (Orbicurve.oncePunctured E) p)

/-- `piToGX` of `E ∖ {O}` is `piToGk` of the Galois model, transported along `kbarHemiEquiv`. -/
theorem piToGX_kbarHemiEquiv (g : (Orbicurve.oncePunctured E).genuinePi1)
    (u : algebraicClosure k (FFClosure (curveE E))) :
    piToGX (Orbicurve.oncePunctured E) p g (kbarHemiEquiv E p u) =
      kbarHemiEquiv E p
        (piToGk (curveGaloisData k (transcendental_xN E)) (genuinePi1HemiXEquiv E g) u) := by
  have h1 : piConstX (Orbicurve.oncePunctured E) g ((kbarHemi E).symm u) =
      (kbarHemi E).symm
        (piToGk (curveGaloisData k (transcendental_xN E)) (genuinePi1HemiXEquiv E g) u) := by
    apply (kbarHemi E).injective
    rw [kbarHemi_piConstX, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  rw [piToGX_apply]
  change kbarEquiv (Orbicurve.oncePunctured E) p (piConstX (Orbicurve.oncePunctured E) g
      ((kbarEquiv (Orbicurve.oncePunctured E) p).symm
        (kbarEquiv (Orbicurve.oncePunctured E) p ((kbarHemi E).symm u)))) =
    kbarEquiv (Orbicurve.oncePunctured E) p ((kbarHemi E).symm
      (piToGk (curveGaloisData k (transcendental_xN E)) (genuinePi1HemiXEquiv E g) u))
  rw [RingEquiv.symm_apply_apply]
  exact congrArg (kbarEquiv (Orbicurve.oncePunctured E) p) h1

/-- `kbarHemiEquiv` as a `ℚ`-algebra isomorphism. -/
def kbarHemiRat : algebraicClosure k (FFClosure (curveE E)) ≃ₐ[ℚ] PadicAlgCl p :=
  AlgEquiv.ofRingEquiv (f := kbarHemiEquiv E p) fun q => by
    rw [eq_ratCast (algebraMap ℚ _) q, eq_ratCast (algebraMap ℚ _) q, map_ratCast]

/-- **The `\bar{ℚ}`-form of the transfer, for one automorphism**: if the automorphism `α` of
`π₁(E ∖ {O})` preserves `Δ = ker piConstX` (`hα`) and its transport `αX` to the Galois model has the
conjugation property on the algebraic numbers (`NFConj`, for every `Δ`-preserving `αX`: `h`), then
`α` is compatible with a field automorphism of `\bar{ℚ} ⊆ \bar{ℚ}_p` through `piToGX` (transport
`σ` along `kbarHemiEquiv : \bar{ℚ} ⊆ k̄ ≃ \bar{ℚ} ⊆ \bar{ℚ}_p`). -/
theorem exists_qbar_compat_of_nfConj
    (α : (Orbicurve.oncePunctured E).genuinePi1 ≃ₜ* (Orbicurve.oncePunctured E).genuinePi1)
    (hα : ∀ g : (Orbicurve.oncePunctured E).genuinePi1,
      piConstX (Orbicurve.oncePunctured E) (α g) = 1 ↔ piConstX (Orbicurve.oncePunctured E) g = 1)
    (h : ∀ αX : Pi (curveGaloisData k (transcendental_xN E)) ≃ₜ*
        Pi (curveGaloisData k (transcendental_xN E)),
      (∀ q, piToGk (curveGaloisData k (transcendental_xN E)) (αX q) = 1 ↔
        piToGk (curveGaloisData k (transcendental_xN E)) q = 1) → NFConj E αX) :
    ∃ τ₀ : qbar p ≃+* qbar p, ∀ (g : (Orbicurve.oncePunctured E).genuinePi1) (x y : qbar p),
      (y : PadicAlgCl p) = piToGX (Orbicurve.oncePunctured E) p g (x : PadicAlgCl p) →
        (τ₀ y : PadicAlgCl p) =
          piToGX (Orbicurve.oncePunctured E) p (α g) (τ₀ x : PadicAlgCl p) := by
  let e := genuinePi1HemiXEquiv E
  let αX : Pi (curveGaloisData k (transcendental_xN E)) ≃ₜ*
      Pi (curveGaloisData k (transcendental_xN E)) := (e.symm.trans α).trans e
  have he : ∀ g, αX (e g) = e (α g) := fun g => by
    change e (α (e.symm (e g))) = e (α g)
    rw [ContinuousMulEquiv.symm_apply_apply]
  obtain ⟨σ, hσ⟩ := h αX fun q => by
    obtain ⟨g, rfl⟩ := e.surjective q
    rw [he, ← piConstX_eq_one_iff, ← piConstX_eq_one_iff]
    exact hα g
  let Ψ := (kbarHemiRat E p).algebraicClosure
  refine ⟨((Ψ.toRingEquiv.symm.trans σ).trans Ψ.toRingEquiv), fun g x y hy => ?_⟩
  have hΨ : ∀ z, ((Ψ z : qbar p) : PadicAlgCl p) =
      kbarHemiEquiv E p (z : algebraicClosure k (FFClosure (curveE E))) := fun _ => rfl
  have hΨs : ∀ w : qbar p, kbarHemiEquiv E p
      ((Ψ.symm w : algebraicClosure ℚ (algebraicClosure k (FFClosure (curveE E)))) :
        algebraicClosure k (FFClosure (curveE E))) = (w : PadicAlgCl p) := fun w => by
    rw [← hΨ, AlgEquiv.apply_symm_apply]
  have hy' : ((Ψ.symm y : algebraicClosure ℚ (algebraicClosure k (FFClosure (curveE E)))) :
      algebraicClosure k (FFClosure (curveE E))) =
      piToGk (curveGaloisData k (transcendental_xN E)) (e g) (Ψ.symm x) := by
    apply (kbarHemiEquiv E p).injective
    rw [hΨs, ← piToGX_kbarHemiEquiv, hΨs]
    exact hy
  have h2 := hσ (e g) _ _ hy'
  rw [he] at h2
  change ((Ψ (σ (Ψ.symm y)) : qbar p) : PadicAlgCl p) =
    piToGX (Orbicurve.oncePunctured E) p (α g) ((Ψ (σ (Ψ.symm x)) : qbar p) : PadicAlgCl p)
  rw [hΨ, hΨ, h2, piToGX_kbarHemiEquiv]

/-- **The `\bar{ℚ}`-form of the transfer**: if the automorphisms of `π₁(E ∖ {O})` preserve
`Δ = ker piConstX` (`hΔ`) and every `Δ`-preserving automorphism of the Galois model of
`E ∖ {O}` has the conjugation property on the algebraic numbers (`NFConj`), then
`FieldLiftAlgOf` holds for `piToGX` of `E ∖ {O}` (`exists_qbar_compat_of_nfConj`). For the
level-`ℓ` cover `X̲_v` see `fieldLiftEtAlg_of_localNFConj` (`LocalOpenBridge.lean`), where `hΔ`
is the named debt `DeltaCharacteristicEt`. -/
theorem fieldLiftAlgOf_oncePunctured_of_nfConj
    (hΔ : ∀ (α : (Orbicurve.oncePunctured E).genuinePi1 ≃ₜ*
        (Orbicurve.oncePunctured E).genuinePi1) (g : (Orbicurve.oncePunctured E).genuinePi1),
      piConstX (Orbicurve.oncePunctured E) (α g) = 1 ↔ piConstX (Orbicurve.oncePunctured E) g = 1)
    (h : ∀ αX : Pi (curveGaloisData k (transcendental_xN E)) ≃ₜ*
        Pi (curveGaloisData k (transcendental_xN E)),
      (∀ q, piToGk (curveGaloisData k (transcendental_xN E)) (αX q) = 1 ↔
        piToGk (curveGaloisData k (transcendental_xN E)) q = 1) → NFConj E αX) :
    FieldLiftAlgOf (piToGX (Orbicurve.oncePunctured E) p) := fun α =>
  exists_qbar_compat_of_nfConj E p α (hΔ α) h

end NF

/-! ### At `v` -/

section AtV

variable (D : InitialThetaData.{0}) (v : NumberField.FinitePlace ↥(fieldOfModuli D.F D.E))

/-- **The field statement at `v` from the conjugation property of `π₁(X̲_v)`**
(`fieldLiftAlgOf_piToGX_of_conj` at `X = X̲_v`). -/
theorem fieldLiftEtAlg_of_conjConst (h : ConjConst (Xv D v)) : FieldLiftEtAlg D v := by
  letI := padicAlg D v
  haveI := isAlgebraic_padicAlg D v
  exact fieldLiftAlgOf_piToGX_of_conj (Xv D v) (pv D v) h

end AtV

end PrimeStrip

end Multiradial

end Iut
