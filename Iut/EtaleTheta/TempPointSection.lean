/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.Tempered.GaloisQuotient
import Iut.EtaleTheta.Env.ThetaSystem
import Iut.EtaleTheta.GaloisDataTransport

/-!
# The section `G_k → Π^tp` of a rational point (MR30 Phase I, WP-B2c)

IUT I, Example 4.4 (i) and IUT II, Corollary 2.4 (ii) (c) use the **evaluation sections** of
`Π_v ↠ G_v`: the decomposition groups of `K_v`-rational points (the `μ_-`-translates of the cusps),
which are images of sections `G_v → Π_v`, well defined up to conjugacy. For the profinite group
this is continuous-kummer-theory's `Curve.sectionMap` (`[AbsTopIII]` Prop. 1.6 (ii)). This file
builds the **tempered** section, in the Galois model of tfg.

Setting (that of tfg's `Tempered/GaloisQuotient.lean`): Galois data `D` of an affine curve
`U = Spec R` over `k` (char. `0`, `H_L = H`), a place `A ⊇ k` of `Ω` centred on `U` (`t ∈ A`)
over a `k`-rational point (`hrat`), a base point `V ≤ A` over a complete discrete valuation ring
`O ⊆ k`.

* `galoisToTempered_eq_one_of_etale` (generic, trivial `A`): a Galois element acting trivially on
  the geometric fibres of all finite étale covers is trivial in `Π^tp` (the tempered fibres are
  pairs `(t, p)` with `t` a geometric point of a finite étale cover, on which `σ` acts by
  `t ↦ σ ∘ t`);
* **`galA_eq_one_of_inertia`**: the inertia `ker(D_A → Gal(κ(A)/k))` dies in `Π^tp` (it dies in
  `Π_U`, continuous-kummer-theory `ker_decompositionMap_le_ker_decompToPi`, and the Galois action on
  étale fibres is read off in `Π_U`);
* `decompToGk = augT ∘ galA : D_A → G_k`, continuous and surjective (tfg
  `piToGk_galA_surjective`), with kernel the inertia (`ker_decompToGk_le`);
* **`tempPointSection : G_k →* Π^tp`**, the descent of `galA` along `decompToGk`:
  `augT_tempPointSection` (a section of `augT : Π^tp → G_k`), `continuous_tempPointSection`,
  `tempPointSection_decompToGk` (its values are the Galois elements `galA σ`, `σ ∈ D_A`, so its
  image is the image of `D_A` in `Π^tp`, the decomposition group of the point; independent of the
  lift `σ`).

Everything is generic and proved; no hypothesis is added. The section depends on the place `A`
(the point and a place of `Ω` above it) and on the base point `V`; for a fixed base point that
does not lie under `A` one needs a change of base point (`PrimeStrip/BasePoint.lean`), which is
not done here.
-/

universe u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold IsLocalRing KummerTheory KummerTheory.Curve
  AffOrbicurve

noncomputable section

namespace TemperedFundamentalGroups

/-! ### Galois elements acting trivially on étale fibres -/

section Etale

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  {V : ValuationSubring Ω} (hV : V.comap (algebraMap K Ω) = O)

/-- The finite étale cover of a level, with the trivial action of a trivial group `A`. -/
def levelEquivEtale [Subsingleton A] (L : FiniteLevel R A) : EquivEtale R A where
  toEtaleCode := L.toEtaleCode
  act := 1
  act_a _ := Subsingleton.elim _ _

variable (O R A) in
/-- **A Galois element acting trivially on the geometric fibres of all finite étale covers is
trivial in `Π^tp`** (for a trivial group `A`): on a tempered fibre it acts by
`[(t, p)] ↦ [(σ ∘ t, p)]`, `t` a geometric point of the finite étale cover of the level. -/
theorem galoisToTempered_eq_one_of_etale [Subsingleton A] (σ : decompositionGroup R V)
    (h : galoisToEtale R A Ω σ = 1) : galoisToTempered O R A hV σ = 1 := by
  apply Pi1.Orbifold.FibreAut.ext
  intro X x
  induction x using Quotient.inductionOn with
  | h q =>
    rw [galoisToTempered_app_mk, Pi1.Orbifold.FibreAut.one_app]
    have h1 := congrArg (fun τ : etalePi1 R A Ω => τ.app (levelEquivEtale X.Lv.L) q.1.1) h
    exact congrArg Quotient.mk'' (Subtype.ext (Prod.ext h1 rfl))

end Etale

namespace Kummer

/-! ### Inertia dies in `Π^tp` -/

section Section

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {t : Ω}
  (D : Pi1.Orbifold.GaloisData k t) [CharZero k] [IsGalois (K₀ k t) Ω] [IsAlgClosed Ω]
  (O : ValuationSubring k) (V : ValuationSubring Ω) (hV : V.comap (algebraMap k Ω) = O)
  (A : ValuationSubring Ω) (hk : ∀ c : k, algebraMap k Ω c ∈ A) [Algebra k (ResidueField A)]
  (hkres : ∀ c : k, residue A ⟨algebraMap k Ω c, hk c⟩ = algebraMap k (ResidueField A) c)
  [Algebra.IsIntegral k (ResidueField A)]
  (hrat : ∀ (a : F D) (ha : (a : Ω) ∈ A),
    ∃ c : k, residue A ⟨_, ha⟩ = algebraMap k (ResidueField A) c)
  (hHL : D.HL = D.H) (hVA : V ≤ A) (ht : t ∈ A)
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]

omit [IsAlgClosed Ω] in
include ht in
/-- **The inertia of `A` dies in `Π^tp`**: `σ ∈ D_A` acting trivially on `κ(A)` has trivial image
`galA σ` (it is trivial in `Π_U`, continuous-kummer-theory
`ker_decompositionMap_le_ker_decompToPi`, hence acts trivially on all étale fibres). -/
theorem galA_eq_one_of_inertia (σ : A.decompositionSubgroup (F D))
    (hσ : Decomposition.decompositionMap (F D) A hk hkres σ = 1) :
    galA D O V hV A hk hkres hHL hVA σ = 1 := by
  haveI : Subsingleton D.A := Iut.EtaleTheta.subsingleton_A_of_le D hHL.ge
  have h1 := ker_decompositionMap_le_ker_decompToPi D A hk hkres hHL ht hσ
  rw [MonoidHom.mem_ker] at h1
  have hmem := toRAut_mem_decompositionGroup D O V hV A hk hkres hHL hVA σ
  have key : etaleToPi D (galoisToEtale D.R D.A Ω (toRAut D hHL σ.1)) = decompToPi D A σ := by
    have h2 := tempToPi_galoisToTempered D O V hV ⟨toRAut D hHL σ.1, hmem⟩
    rw [tempToPi, MonoidHom.comp_apply, temperedToEtale_galoisToTempered] at h2
    rw [h2]
    change _ = ((ofGalF D σ.1 : D.H) : Pi D)
    congr 1
    exact Subtype.ext (AlgEquiv.ext fun x => by rw [galoisToH_apply, ofGalF_apply]; rfl)
  exact galoisToTempered_eq_one_of_etale O D.R D.A hV _
    ((etaleToPi_bijective D).1 ((key.trans h1).trans (etaleToPi D).map_one.symm))

/-- **`D_A → G_k`**: `augT ∘ galA` (the action of `D_A` on the constants `k̄ ⊆ Ω`). -/
def decompToGk : A.decompositionSubgroup (F D) →* Gk k Ω :=
  (Iut.EtaleTheta.Env.augT D O V hV).comp (galA D O V hV A hk hkres hHL hVA)

theorem continuous_decompToGk : Continuous (decompToGk D O V hV A hk hkres hHL hVA) :=
  ((continuous_piToGk D).comp (continuous_tempToPi D O V hV)).comp
    (continuous_galA D O V hV A hk hkres hHL hVA)

include hrat in
theorem decompToGk_surjective : Function.Surjective (decompToGk D O V hV A hk hkres hHL hVA) :=
  piToGk_galA_surjective D O V hV A hk hkres hrat hHL hVA

include ht hkres in
/-- **The kernel of `D_A → G_k` dies in `Π^tp`**: it is the inertia (an element acting trivially
on `k̄` acts trivially on `κ(A) = k̄`, `kbarResidue` being onto), and `galA_eq_one_of_inertia`. -/
theorem ker_decompToGk_le :
    (decompToGk D O V hV A hk hkres hHL hVA).ker ≤ (galA D O V hV A hk hkres hHL hVA).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  refine galA_eq_one_of_inertia D O V hV A hk hkres hHL hVA ht σ (AlgEquiv.ext fun y => ?_)
  obtain ⟨z, rfl⟩ := kbarResidue_surjective A hk hkres y
  have hmem := toRAut_mem_decompositionGroup D O V hV A hk hkres hHL hVA σ
  rw [AlgEquiv.one_apply, ← kbarResidue_piToGk_tempToPi D O V hV A hk hkres hHL σ hmem]
  have h2 : piToGk D (tempToPi D O V hV (galoisToTempered O D.R D.A hV ⟨toRAut D hHL σ.1, hmem⟩))
      = 1 := hσ
  rw [h2, AlgEquiv.one_apply]

/-- **The section `s_x : G_k → Π^tp` of the rational point** (the descent of `galA` along
`D_A ↠ G_k`, whose kernel dies in `Π^tp`, `ker_decompToGk_le`). -/
def tempPointSection : Gk k Ω →* TempPi D O V hV :=
  (decompToGk D O V hV A hk hkres hHL hVA).liftOfSurjective
    (decompToGk_surjective D O V hV A hk hkres hrat hHL hVA)
    ⟨galA D O V hV A hk hkres hHL hVA, ker_decompToGk_le D O V hV A hk hkres hHL hVA ht⟩

/-- **The values of the section are the Galois elements of `D_A`**: `s_x(σ|_{k̄}) = galA σ` for
every `σ ∈ D_A` (independently of the lift). -/
theorem tempPointSection_decompToGk (σ : A.decompositionSubgroup (F D)) :
    tempPointSection D O V hV A hk hkres hrat hHL hVA ht
        (decompToGk D O V hV A hk hkres hHL hVA σ) =
      galA D O V hV A hk hkres hHL hVA σ :=
  MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ σ

/-- Every value of the section is `galA σ` for some `σ ∈ D_A` over the given element of `G_k`. -/
theorem exists_tempPointSection_eq (g : Gk k Ω) :
    ∃ σ : A.decompositionSubgroup (F D), decompToGk D O V hV A hk hkres hHL hVA σ = g ∧
      tempPointSection D O V hV A hk hkres hrat hHL hVA ht g =
        galA D O V hV A hk hkres hHL hVA σ := by
  obtain ⟨σ, rfl⟩ := decompToGk_surjective D O V hV A hk hkres hrat hHL hVA g
  exact ⟨σ, rfl, tempPointSection_decompToGk D O V hV A hk hkres hrat hHL hVA ht σ⟩

/-- **`s_x` is a section of `augT : Π^tp → G_k`.** -/
theorem augT_tempPointSection (g : Gk k Ω) :
    Iut.EtaleTheta.Env.augT D O V hV
      (tempPointSection D O V hV A hk hkres hrat hHL hVA ht g) = g := by
  obtain ⟨σ, rfl, h⟩ := exists_tempPointSection_eq D O V hV A hk hkres hrat hHL hVA ht g
  rw [h]
  rfl

/-- **`s_x` is continuous** (`D_A` is compact, so `D_A ↠ G_k` is a quotient map, and
`s_x ∘ (D_A → G_k) = galA` is continuous). -/
theorem continuous_tempPointSection :
    Continuous (tempPointSection D O V hV A hk hkres hrat hHL hVA ht) := by
  have hc := continuous_decompToGk D O V hV A hk hkres hHL hVA
  have hq := IsClosedMap.isQuotientMap hc.isClosedMap hc
    (decompToGk_surjective D O V hV A hk hkres hrat hHL hVA)
  rw [hq.continuous_iff]
  have : (⇑(tempPointSection D O V hV A hk hkres hrat hHL hVA ht) ∘
      ⇑(decompToGk D O V hV A hk hkres hHL hVA)) = ⇑(galA D O V hV A hk hkres hHL hVA) :=
    funext (tempPointSection_decompToGk D O V hV A hk hkres hrat hHL hVA ht)
  rw [this]
  exact continuous_galA D O V hV A hk hkres hHL hVA

/-- `s_x` as a continuous homomorphism. -/
def tempPointSectionC : Gk k Ω →ₜ* TempPi D O V hV :=
  ⟨tempPointSection D O V hV A hk hkres hrat hHL hVA ht,
    continuous_tempPointSection D O V hV A hk hkres hrat hHL hVA ht⟩

end Section

end Kummer

end TemperedFundamentalGroups
