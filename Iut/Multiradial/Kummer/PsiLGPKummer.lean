/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Kummer.Thm311ii
import Iut.Multiradial.PsiLGP

/-!
# IUT III, Theorem 3.11 (ii)(b): Kummer isomorphisms of the splitting monoids (MR30 WP-PSI)

IUT III, Theorem 3.11 (ii) (`references/iut3.txt` l.9040–9161): the Kummer isomorphisms "induce
isomorphisms between the vertically coric data (a), (b), (c) of (i) […] and the corresponding
data arising from each `Θ±ellNF`-Hodge theater `n,mHT^{Θ±ellNF}`, i.e.: […] (b) for `V^bad ∋ v`,
isomorphisms of splitting monoids `Ψ⊥_FLGP(n,mHT^{Θ±ellNF})_v ⥲ Ψ⊥_LGP(n,◦HT^{D-Θ±ellNF})_v`
[cf. Proposition 3.5, (i); Proposition 3.5, (ii), (c)]; […] Moreover, as one varies `m ∈ ℤ`, the
various isomorphisms of (b) […] are mutually compatible with one another, relative to the
log-links of the `n`-th column […], in the sense that the only portions of the domains of these
isomorphisms that are possibly related to one another via the log-links consist of roots of
unity in the domains of the log-links [multiplication by which corresponds, via the log-link, to
an 'addition by zero' indeterminacy, i.e., to no indeterminacy!] — cf. Proposition 3.5, (ii),
(c)".

## Results

* **`thm311_ii_b_psiLGP`** (proved): for every `v ∈ V^non`, the Kummer map (in every component
  `j ∈ F*_l`) is a bijection from the field-side `Ψ⊥_FLGP = PsiLGP.perpUnits v` onto the
  étale-like `Ψ⊥_LGP = PsiLGP.psiLGP v`. Surjectivity holds **by construction** (`psiLGP` is the
  Kummer image); injectivity is the content (`PsiLGP.kum_injective`: `K_v` is Kummer-faithful).
* **`thm311_ii_b_psiLGP_units`** (proved, `v ∈ V^bad`): the units of `Ψ⊥_LGP` are the diagonal
  Kummer classes of `μ_{2l}(K_v)` (Prop. 3.5 (ii)(c), bracket; `PsiLGP.isUnit_psiLGP_iff`).
* **`thm311_ii_b_psiLGP_log`** (proved, `v ∈ V^bad`): the roots-of-unity clause. If a component
  `x_j` of an element `x` of `Ψ⊥_FLGP` lies in the domain `O^×_{K_v}` of the log-link, then `x` is
  the diagonal of a `2l`-th root of unity, and the log-link of the strip with label `t` of every
  vertex `ht D a` sends `x_j` to `0` ("addition by zero"). From `PsiLGP.perpUnits_norm_eq_one`
  (`‖q_v‖ < 1`) and WP-ii's `thm311_ii_b_log`.

## What does not distinguish the vertices (honest scope)

* The Frobenius-like monoid `Ψ⊥_FLGP(n,mHT^{Θ±ellNF})_v` is the model's `perpUnits v` at **every**
  vertex `(n, m)` (the Hodge theaters of WP-Λ's lattice carry no Gaussian monoids, as for
  `kumSplit`, `Kummer/Split.lean`), and the Kummer map is the Kummer map of `K_v`; so the
  isomorphisms of (b) are the same for every `m`, **by construction**, and their mutual
  compatibility "as `m` varies" has no content beyond `thm311_ii_b_psiLGP_log` (which holds for
  every strip alike). `thm311_ii_b_psiLGP` does not mention `m` for this reason.
* `Ψ⊥_LGP` is the Kummer image of `Ψ⊥_FLGP`; its Gaussian element is not computed from the theta
  class of `Π_v` (gaps listed in `Multiradial/PsiLGP.lean`). So `thm311_ii_b_psiLGP` compares a
  monoid with its own Kummer image: the paper's statement compares two independent
  constructions, and that comparison (IUT II, Cor. 3.5, Prop. 4.1, via the Gaussian values of
  the theta class) is **not** proved here.
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.Multiradial.LogShell Iut.LocalConstruct Iut.HodgeTheater
  PadicLogVolume PadicField
open scoped TensorProduct Valued

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv

variable {D : InitialThetaData.{0}}

/-- **IUT III, Theorem 3.11 (ii)(b), the Kummer isomorphism of splitting monoids**
`Ψ⊥_FLGP ⥲ Ψ⊥_LGP` at `v` (proved): the Kummer map (in every component) is a bijection from
`PsiLGP.perpUnits v` onto `PsiLGP.psiLGP v`. Onto **by construction** (`psiLGP` is the Kummer
image); injective by `PsiLGP.kum_injective`. The same at every vertex (module docstring). -/
theorem thm311_ii_b_psiLGP (v : Vnon D) :
    Set.BijOn (PsiLGP.kumVec v) (PsiLGP.perpUnits v : Set (Fin (Iut.Wall.nC D) → (Kv D v)ˣ))
      (PsiLGP.psiLGP v : Set (Fin (Iut.Wall.nC D) → PsiLGP.HG v)) :=
  ⟨fun _ hx => ⟨_, hx, rfl⟩, (PsiLGP.kumVec_injective v).injOn,
    fun _ ⟨x, hx, hxy⟩ => ⟨x, hx, hxy⟩⟩

/-- **The units of `Ψ⊥_LGP` are the diagonal Kummer classes of `μ_{2l}(K_v)`** at `v ∈ V^bad`
(IUT III, Prop. 3.5 (ii)(c); `PsiLGP.isUnit_psiLGP_iff`, proved). -/
theorem thm311_ii_b_psiLGP_units {v : Vnon D} (hv : IsBadK D (D.V.sectFin v))
    (y : PsiLGP.psiLGP v) :
    IsUnit y ↔ ∃ ζ : (Kv D v)ˣ, ζ ^ (2 * D.ℓ) = 1 ∧
      (y : Fin (Iut.Wall.nC D) → PsiLGP.HG v) = fun _ => PsiLGP.kum v ζ :=
  PsiLGP.isUnit_psiLGP_iff hv y

/-- **IUT III, Theorem 3.11 (ii)(b), the roots-of-unity clause** at the vertex `a`, label `t`,
`v ∈ V^bad` (proved): if a component `x_j` of an element `x ∈ Ψ⊥_FLGP` is a unit `u` of
`O_{K_v}` (i.e. lies in the domain of the log-link), then `x` is the diagonal of a `2l`-th root of
unity, and the log-link of the strip with label `t` of `ht D a` sends `u` to `0`. Holds for every
strip alike (module docstring). -/
theorem thm311_ii_b_psiLGP_log (a : ℤ × ℤ) (t : ZMod D.ℓ) {v : Vnon D}
    (hv : IsBadK D (D.V.sectFin v)) {x : Fin (Iut.Wall.nC D) → (Kv D v)ˣ}
    (hx : x ∈ PsiLGP.perpUnits v) (j : Fin (Iut.Wall.nC D)) (u : unitGroup (pv D v) (Kv D v))
    (hu : (u : (Kv D v)ˣ) = x j) :
    (∃ ζ : (Kv D v)ˣ, ζ ^ (2 * D.ℓ) = 1 ∧ x = fun _ => ζ) ∧
      LogLink.logRingEquiv (pv D v)
          (LogLink.logLinkUnits ((ht D a).FT (Kummer.labelAt (ht D a) t)) v
            (LogLink.unitOfKv v u)) = 0 := by
  have hn : ‖((x j : (Kv D v)ˣ) : Kv D v)‖ = 1 := by
    rw [← hu]
    exact (norm_eq_one_iff_nrm hball_auto _).2 u.2
  obtain ⟨ζ, hζ, rfl⟩ := PsiLGP.perpUnits_norm_eq_one hv hx j hn
  refine ⟨⟨ζ, hζ, rfl⟩, (thm311_ii_b_log D a t v u).2 ⟨2 * D.ℓ, PsiLGP.two_mul_ell_ne_zero, ?_⟩⟩
  apply Subtype.ext
  rw [SubgroupClass.coe_pow, hu, hζ]
  rfl

end Iut.Multiradial

end
