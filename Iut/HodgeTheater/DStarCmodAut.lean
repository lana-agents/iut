/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.HodgeTheater.DStarElastic

/-!
# Automorphisms of `π₁(C_{F_mod})` are inner (from a named absolute anabelian input)

`π₁(C_{F_mod}) = piCmod D` is iut's genuine étale fundamental group of the model `C_{F_mod}` of
the `F`-core `C_F` (IUT I, Remark 3.1.7 (i)). This file shows that every continuous automorphism
of `π₁(C_{F_mod})` is inner (`piCmod_aut_inner`). It uses:

* **`cmodStrictSemiAbs`** (proved from `hEl`): every continuous automorphism of `π₁(C_{F_mod})`
  maps `Δ_{C_{F_mod}} = ker(π₁(C_{F_mod}) ↠ Gal(F̄/F_mod))` into itself. This is the same argument
  as `ckStrictSemiAbs` ([AbsTopI] Cor. 2.8 (ii) via Prop. 2.5 (ii)), applied to the identity
  embedding: `Δ` is topologically finitely generated (`isTopFG_ker_piCmodPr`) and
  `Gal(F̄/F_mod)` is very elastic (`hEl`, [AbsTopI] Thm. 1.7 (iii)).
* **`CmodSemiAbsConj`** (a **named classical input**, `scripts/debts.txt`): a continuous
  automorphism of `π₁(C_{F_mod})` preserving `Δ` acts on `Gal(F̄/F_mod)` by conjugation by an
  element of `Gal(F̄/F_mod)`. See its docstring for the source and for why the repository's proof
  of the analogous statement for `C_K` (`ckSemiAbsConj`) does not apply over `F_mod`.
* **`piCmod_selfComm`** (`DStarCore.lean`, from `RelIsomDGC.Exists` and `hj`), applied to the
  identity and to `α`.

The conclusion is the input `hinn` of `fStarFrob_autLift_of_inner`
(`Multiradial/Theater/NFBridge.lean`), i.e. it gives the `F^⊛`-lifting half of IUT I,
Corollary 5.3 (i), for the model `F^⊛`.
-/

noncomputable section

namespace Iut

namespace HodgeTheater

open CategoryTheory NumberField CurvesJacobian Topology Elastic Iut.Frobenioid Belyi.Anabelian

variable (D : InitialThetaData.{0})

/-- **Strict semi-absoluteness for `π₁(C_{F_mod})`** (proved from `hEl`; [AbsTopI] Cor. 2.8 (ii),
`references/abstop1.txt`, via Prop. 2.5 (ii)): every continuous automorphism of `π₁(C_{F_mod})`
maps `Δ_{C_{F_mod}}` into itself. Same proof as `ckStrictSemiAbs`, with the identity embedding. -/
theorem cmodStrictSemiAbs (hEl : IsVeryElastic (GalG (Fmod D) D.Fbar))
    (α : piCmod D ≃ₜ* piCmod D) (x : piCmod D) (hx : piCmodPr D x = 1) :
    piCmodPr D (α x) = 1 :=
  map_eq_one_of_isVeryElastic (MonoidHom.id (piCmod D)) IsOpenEmbedding.id (piCmodPr D)
    (continuous_piCmodPr D) (piCmodPr_surjective D) (isTopFG_ker_piCmodPr D) hEl
    (α : piCmod D →* piCmod D) α.continuous α.surjective x hx

/-- **Named classical input (absolute anabelian geometry for `C_{F_mod}`)**: every continuous
automorphism `α` of `π₁(C_{F_mod})` that maps `Δ_{C_{F_mod}}` onto itself acts on
`Gal(F̄/F_mod)` by conjugation by an element of `Gal(F̄/F_mod)`.

*Source.* [AbsTopIII] (Mochizuki, Topics in absolute anabelian geometry III, J. Math. Sci. Univ.
Tokyo 22 (2015)), §5, `references/abstop3.txt` l.6320–6326: "by the functoriality of the
algorithms of Theorem 1.9, it follows that there is a natural isomorphism `Aut(X) ≅ Out(Π_X)`
that is compatible with the natural morphisms `Aut(X) ↠ Gal(F/F_mod) → Aut(F) ≅ Out(G_F)` [cf.,
e.g., [Mzk15], Theorem 3.1], `Out(Π_X) → Out(G_F)`" (there for an elliptically admissible `X`
over a totally imaginary `F`; the isomorphism `Aut(X) ≅ Out(Π_X)` itself is the profinite
absolute Grothendieck conjecture over number fields for curves of strictly Belyi type,
[AbsTopIII] Thm. 1.9 with Rem. 1.9.5 (i), l.2101–2104, and [Mzk15] = Mochizuki, Global
solvably closed anabelian geometry, Math. J. Okayama Univ. 48 (2006), Thm. 3.4). Applied to
`X = C_{F_mod}` over `F = F_mod`: the image of `Out(π₁(C_{F_mod})) → Out(G_{F_mod})` is the
image of `Aut(C_{F_mod}) → Aut(F_mod)`, which is trivial because the field of moduli of
`C_F` is `F_mod = ℚ(j)` (IUT I, Remark 3.1.7 (i), `references/iut1.txt` l.3946–3949: `C_F`
has a unique model over `F_mod`). **This last step is not stated verbatim in the papers**:
an automorphism of `C_{F_mod}` over `τ ∈ Aut(F_mod)` gives `C_F ≅ C_F^τ`, and `C_F` determines
`j(E_F)` (the coarse space is the affine line, the three strictly critical points and the cusp
have cross-ratio determined by `j`), so `τ(j) = j`. So this debt is a consequence of the cited
theorems together with this elementary argument, not a verbatim published statement.

*Why it is not proved here.* The repository proves the analogous statement for `C_K`
(`ckSemiAbsConj`, `DStarConj.lean`) from the functoriality of [AbsTopIII] Thm. 1.9 for
`X_K = E_K ∖ {O}` (`Thm19/AutConj.lean`). That proof needs `α(Π_{X_K}) = Π_{X_K}`, which uses
that `E_K[ℓ]` is `K`-rational (`HemiPiXChar.lean`). Over `F_mod` this fails: `α` maps
`Π_{X_{F_mod}}` to the subgroup of a quadratic twist of `X_{F_mod} → C_{F_mod}`, so one would
need the functoriality of Thm. 1.9 for isomorphisms between `Π` of a curve and of its twist
(the generic `gkIso_eq_conj` is stated for two curves, but `σ(j) = j` is formalised only for
automorphisms, `nfConstEquiv_fix_j`), and the identification of the twisted subgroup with the
`π₁` of the twisted curve. -/
def CmodSemiAbsConj : Prop :=
  ∀ α : piCmod D ≃ₜ* piCmod D, (∀ x, piCmodPr D (α x) = 1 ↔ piCmodPr D x = 1) →
    ∃ g : GalG (Fmod D) D.Fbar, ∀ x, piCmodPr D (α x) = g * piCmodPr D x * g⁻¹

/-- **Every continuous automorphism of `π₁(C_{F_mod})` is inner** (proved from the named inputs
`hEl` ([AbsTopI] Thm. 1.7 (iii)), `CmodSemiAbsConj` (see there), `RelIsomDGC.Exists` (MR7) and
the `j`-condition `hj`): `α` preserves `Δ` (`cmodStrictSemiAbs` for `α`, `α⁻¹`), so it acts on
`Gal(F̄/F_mod)` by conjugation by some `g` (`CmodSemiAbsConj`), and the self-commensuration
`piCmod_selfComm` applied to `id` and `α` gives `γ` with `α = γ (−) γ⁻¹`. -/
theorem piCmod_aut_inner (hEl : IsVeryElastic (GalG (Fmod D) D.Fbar))
    (hC : CmodSemiAbsConj D)
    (hDGC : ∀ (k : Type) [Field k] [NumberField k], RelIsomDGC.Exists k)
    (hj : ∀ c ∈ AffOrbicurve.excJ, D.E.j ≠ (c : D.F)) (α : piCmod D ≃ₜ* piCmod D) :
    ∃ γ : piCmod D, ∀ x, α x = γ * x * γ⁻¹ := by
  obtain ⟨g, hg⟩ := hC α fun x => ⟨fun hx => by
    have h := cmodStrictSemiAbs D hEl α.symm (α x) hx
    rwa [ContinuousMulEquiv.symm_apply_apply] at h, cmodStrictSemiAbs D hEl α x⟩
  let f₂ : piCmod D →ₜ* piCmod D := ContinuousMonoidHom.toContinuousMonoidHom α
  have hf₂ : ∀ x, f₂ x = α x := fun _ => rfl
  have ho₂ : IsOpen (Set.range f₂) := by
    have e : Set.range f₂ = Set.univ := Set.eq_univ_of_forall fun y => ⟨α.symm y, by
      rw [hf₂, ContinuousMulEquiv.apply_symm_apply]⟩
    rw [e]
    exact isOpen_univ
  obtain ⟨γ, hγ⟩ := piCmod_selfComm D hDGC hj (piCmod D) (ContinuousMonoidHom.id _) f₂
    Function.injective_id (by rw [ContinuousMonoidHom.coe_id, Set.range_id]; exact isOpen_univ)
    α.injective ho₂ g (fun x => by rw [hf₂]; exact hg x)
  exact ⟨γ, fun x => (hf₂ x).symm.trans (hγ x)⟩

end HodgeTheater

end Iut
