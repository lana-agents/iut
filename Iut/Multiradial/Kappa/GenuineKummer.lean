/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kappa.Genuine
import Iut.Multiradial.Kappa.Kummer

/-!
# Cyclotomic rigidity for the κ-coric functions of the genuine Θ-data (WP-KAPPA)

The generic results of `Kappa/Kummer.lean` (IUT I, Ex. 5.1 (v); IUT III, Rem. 2.3.3) at
`K = F̄(x) = \bar{L} · L_C` of the genuine initial Θ-data `D` (`L = F_mod`, `Kappa/Genuine.lean`).

* `exists_nonconstant_MKappa`: `M^κ` contains a nonconstant element (`f_sol`, IUT I, Rem. 3.1.7
  (ii)). **Proved.** This is the hypothesis `hex` of `rigidIso_unique_kappa`.
* `eq_of_map_kummerQ_MKappa`, `rigidIso_unique_MKappa` (**proved**, no named hypothesis): for
  every topological group `Q` acting on `Ω` over `F̄(x)` through `pr` with open image (e.g. `Q` the
  absolute Galois group of `F̄(x)` and `pr = id`), the Kummer classes of `M^κ` rigidify `χ`, and for
  every cyclotome `Λ` and every subset `S ⊆ H¹(Q, Λ)` there is at most one isomorphism
  `Λ ≅ Ẑ(1)` carrying `S` onto `κ(M^κ)`.

**Inputs.** These depend on `D` only through `j(E_F)` and `F̄`, via `gMod D`. `Q`, `pr`, `Ω`,
`Λ`, `S` are arbitrary. The group-theoretic `μ^Θ_Ẑ(π₁(†D^⊚))` and the reconstructed Kummer classes
`M^⊛_{∞κ}(†D^⊚)` are **not** constructed (see `Kappa/Kummer.lean`, "Deviations").
-/

noncomputable section

open KummerTheory Polynomial

set_option linter.unusedSectionVars false

namespace Iut.Multiradial.Kappa.Genuine

open Global Global.CycloRigid

variable (D : InitialThetaData.{0})

/-- **`M^κ` contains a nonconstant element**: `f_sol` (IUT I, Rem. 3.1.7 (ii)). Proved. -/
theorem exists_nonconstant_MKappa :
    ∃ f : (RatFunc D.Fbar)ˣ, IsKappaCoric (gMod D) (f : RatFunc D.Fbar) ∧
      (f : RatFunc D.Fbar) ∉ Set.range RatFunc.C := by
  obtain ⟨n, -, α, -, hf, hpole, -⟩ := exists_fsol D
  refine ⟨Units.mk0 _ hf.ne_zero, hf, fun hc => ?_⟩
  have := IsKappaCoric.ord_eq_zero_of_mem_range hf.ne_zero hc (some (n : D.Fbar))
  simp only [ord_some] at this
  omega

variable {Ω : Type} [Field Ω] [Algebra (RatFunc D.Fbar) Ω]
  {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  {pr : Q →* (Ω ≃ₐ[RatFunc D.Fbar] Ω)} [IsGalois (RatFunc D.Fbar) Ω] [IsAlgClosed Ω]

/-- **Cyclotomic rigidity for `M^κ` at `D`** (IUT I, Ex. 5.1 (v)): `χ_*κ(f) = κ(g)` with `f ∈ M^κ`
nonconstant and `g ∈ M^κ` forces `χ = id`. Proved (instantiation of
`eq_of_map_kummerQ_kappa`). -/
theorem eq_of_map_kummerQ_MKappa (hpr : Continuous pr)
    (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[RatFunc D.Fbar] Ω))) {f g : (RatFunc D.Fbar)ˣ}
    (hf : (f : RatFunc D.Fbar) ∈ MKappa D) (hfc : (f : RatFunc D.Fbar) ∉ Set.range RatFunc.C)
    (hg : (g : RatFunc D.Fbar) ∈ MKappa D)
    (χ : ZHatOne (RatFunc D.Fbar) Ω ≃* ZHatOne (RatFunc D.Fbar) Ω) (hχc : Continuous χ)
    (hχ : ∀ q z, χ (pr q • z) = pr q • χ z)
    (h : coefMap pr χ.toMonoidHom hχc hχ (kummerQ hpr f) = kummerQ hpr g) : ∀ z, χ z = z :=
  eq_of_map_kummerQ_kappa hpr hopen hf hfc hg χ hχc hχ h

/-- **Uniqueness of the isomorphism of cyclotomes for `M^κ` at `D`** (IUT I, Ex. 5.1 (v)).
Proved (instantiation of `rigidIso_unique_kappa` with `exists_nonconstant_MKappa`). -/
theorem rigidIso_unique_MKappa (hpr : Continuous pr)
    (hopen : IsOpen (pr.range : Set (Ω ≃ₐ[RatFunc D.Fbar] Ω)))
    {Λ : Type} [CommGroup Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ]
    [MulDistribMulAction Q Λ] (ψ₁ ψ₂ : Λ ≃ₜ* ZHatOne (RatFunc D.Fbar) Ω)
    (h₁ : ∀ q x, ψ₁ (q • x) = pr q • ψ₁ x) (h₂ : ∀ q x, ψ₂ (q • x) = pr q • ψ₂ x)
    (S : Set (ContH1 Q Λ))
    (hS₁ : kummerQ hpr '' {f | (f : RatFunc D.Fbar) ∈ MKappa D} ⊆
      cycloMap (pr := pr) ψ₁.toMulEquiv.toMonoidHom ψ₁.continuous h₁ '' S)
    (hS₂ : cycloMap (pr := pr) ψ₂.toMulEquiv.toMonoidHom ψ₂.continuous h₂ '' S ⊆
      kummerQ hpr '' {f | (f : RatFunc D.Fbar) ∈ MKappa D}) :
    ψ₁ = ψ₂ :=
  rigidIso_unique_kappa hpr hopen (exists_nonconstant_MKappa D) ψ₁ ψ₂ h₁ h₂ S hS₁ hS₂

omit [Algebra (RatFunc D.Fbar) Ω] [IsGalois (RatFunc D.Fbar) Ω] [IsAlgClosed Ω] in
/-- **The hypotheses are satisfiable**: `Q = Gal(\bar{L}_C / F̄(x))`, `pr = id`,
`Ω = \bar{L}_C` (`LbarC D`). Proved. -/
theorem eq_of_map_kummerQ_MKappa_gal {f g : (RatFunc D.Fbar)ˣ}
    (hf : (f : RatFunc D.Fbar) ∈ MKappa D) (hfc : (f : RatFunc D.Fbar) ∉ Set.range RatFunc.C)
    (hg : (g : RatFunc D.Fbar) ∈ MKappa D)
    (χ : ZHatOne (RatFunc D.Fbar) (LbarC D) ≃* ZHatOne (RatFunc D.Fbar) (LbarC D))
    (hχc : Continuous χ)
    (hχ : ∀ q z, χ (MonoidHom.id (LbarC D ≃ₐ[RatFunc D.Fbar] LbarC D) q • z) =
      MonoidHom.id (LbarC D ≃ₐ[RatFunc D.Fbar] LbarC D) q • χ z)
    (h : coefMap (MonoidHom.id _) χ.toMonoidHom hχc hχ (kummerQ continuous_id f) =
      kummerQ continuous_id g) : ∀ z, χ z = z :=
  eq_of_map_kummerQ_MKappa D continuous_id (by simp [MonoidHom.range_eq_top.2
    (fun x => ⟨x, rfl⟩ : Function.Surjective (MonoidHom.id (LbarC D ≃ₐ[RatFunc D.Fbar] LbarC D)))])
    hf hfc hg χ hχc hχ h

end Iut.Multiradial.Kappa.Genuine
