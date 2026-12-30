/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.GalFibreOI
import TemperedFundamentalGroups.Andre.PointLift
import TemperedFundamentalGroups.SemistableReduction.P1ThreeCuspCyclic
import TemperedFundamentalGroups.Setup.SmoothNormal

/-!
# Copies of induced levels and the lifting condition for `galOI` (WP-GFSOI)

Objects of tfg's class `galOI` are isomorphic to `OrbGal.obj D hX …`: the Galois object over the
induced level `(Π_{x : S} B'^{(α x)}, S)` with model `∐_{x : S} 𝒯'` of a scheme level `B'`. This
file proves the inputs of `surjective_fibreMap_of_trans` (`PrimeStrip/GalFibreOI.lean`) other than
`ModelFibreTrans` for morphisms between such objects; everything here is **proved**.

* `cmap`, `φcopy` (generic `IndData`): a morphism `φ` of induced levels with `B'_G` connected sends
  the copy `s` of `G` to a unique copy `cmap s` of `H`, and `ev_s ∘ φ` factors through the copy
  `cmap s` (`φcopy_ev`); `exists_lift_of_copy`: geometric points of `B_H` lying on `cmap s` lift
  along `φ` (tfg's `exists_comp_eq_of_etale`; `B'_H` a domain).
* `copy_ψ_inc`: a model map over `φ` sends the copy `s` into the copy `cmap s` (`j_G` dominant);
  `inc_mem_range_ψ`: it hits the whole copy `cmap s` (`ψ` closed, `j_H` dominant, `φcopy`
  injective since `B'_G` is flat over the domain `B'_H`).
* `copy_sp`, `copy_ρ_inc`, `copy_Θ`: copies of specializations and of points of the covering space.
* **`fibreLiftCond_orbGal`**: every morphism of `OrbGal` objects satisfies `FibreLiftCond`.
* **`surjective_fibreMap_galOI`**, **`galFibreSurjOI_of_modelFibreTransOI`**: `GalFibreSurjOI` from
  `ModelFibreTransOI` (transport along the isomorphisms to the `OrbGal` normal forms; `B'_H` is a
  domain by tfg's `isDomain_of_connected`, `R` being integrally closed, tfg's
  `isIntegrallyClosed_of_smooth`).

**Uses** (for `galFibreSurjOI_of_modelFibreTransOI`): of the `galOI` conditions only dominance
of `j`, connectedness and nontriviality of `B'`, the universal coverings of the special fibres and
the isomorphism to the normal form; `O` a discrete valuation ring, `R` smooth over `K` and a domain,
`Ω` algebraically closed; and the hypothesis `ModelFibreTransOI`.
-/

universe u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TemperedFundamentalGroups Topology Set

set_option linter.unusedSectionVars false

namespace Iut

namespace Multiradial

namespace PrimeStrip

namespace GalFibreInd

noncomputable section

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  [SMulCommClass A K R]
  {A' : Type u} [Group A'] [MulSemiringAction A' R] {μ : OrbMap R A R A'}

section Copy

variable {X' : TempObj O R A'} (D : IndData μ X')

lemma ev_algebraMap (x : D.S) (r : R) :
    D.ev x (algebraMap R D.level.B r) = algebraMap R X'.Lv.L.B ((D.α x)⁻¹ • r) := by
  change ((D.E (algebraMap R D.level.B r) : D.Alg) x : X'.Lv.L.B) = _
  rw [AlgEquiv.commutes, indAlg_algebraMap_apply]

lemma ev_idem (x y : D.S) : D.ev y (D.idem x) = if y = x then 1 else 0 := by
  rw [IndData.idem_eq, IndData.ev_single]

lemma single_zero (x : D.S) : D.single x 0 = 0 :=
  D.ext_ev fun z => by rw [IndData.ev_single, map_zero]; simp

lemma idem_mul_idem_of_ne {x y : D.S} (h : x ≠ y) : D.idem x * D.idem y = 0 := by
  rw [IndData.idem_mul, ev_idem, if_neg h, single_zero]

lemma isIdempotentElem_idem (x : D.S) : IsIdempotentElem (D.idem x) := by
  change D.idem x * D.idem x = D.idem x
  rw [IndData.idem_mul, ev_idem, if_pos rfl]
  rfl

lemma single_algebraMap (x : D.S) (r : R) :
    D.single x (algebraMap R X'.Lv.L.B ((D.α x)⁻¹ • r)) = D.idem x * algebraMap R D.level.B r := by
  rw [IndData.idem_mul, ev_algebraMap]

/-- The evaluation at the copy `x` as an `R`-algebra map to the twisted algebra. -/
def evAlg (x : D.S) : D.level.B →ₐ[R] TwAlg X'.Lv.L.B (D.α x) :=
  { D.ev x with commutes' := fun r => ev_algebraMap D x r }

lemma evAlg_apply (x : D.S) (y : D.level.B) : evAlg D x y = D.ev x y := rfl

variable {Ω : Type u} [Field Ω] [Algebra R Ω]

/-- The restriction of a geometric point lying on the copy `x` to that copy, as an `R`-algebra
map out of the twisted algebra. -/
def onCopyAlg (t : D.level.B →ₐ[R] Ω) (x : D.S) (hx : t (D.idem x) = 1) :
    TwAlg X'.Lv.L.B (D.α x) →ₐ[R] Ω :=
  { D.onCopy (t : D.level.B →+* Ω) x hx with
    commutes' := fun r => by
      change t (D.single x (algebraMap R X'.Lv.L.B ((D.α x)⁻¹ • r))) = algebraMap R Ω r
      rw [single_algebraMap, map_mul, hx, one_mul, AlgHom.commutes] }

lemma onCopyAlg_ev (t : D.level.B →ₐ[R] Ω) (x : D.S) (hx : t (D.idem x) = 1)
    (y : D.level.B) : onCopyAlg D t x hx (D.ev x y) = t y :=
  D.onCopy_ev (t : D.level.B →+* Ω) x hx y

end Copy

section CopyMap

variable {X₁ X₂ : TempObj O R A'} {D₁ : IndData μ X₁} {D₂ : IndData μ X₂}
  (hconn : ∀ e : X₁.Lv.L.B, IsIdempotentElem e → e = 0 ∨ e = 1) [Nontrivial X₁.Lv.L.B]
  (φ : D₁.level ⟶ D₂.level)

/-- The ring map `B_H → B'_G` of the copy `s` of `G`. -/
abbrev evφ (s : D₁.S) : D₂.level.B →+* X₁.Lv.L.B := (D₁.ev s).comp (φ.f : D₂.level.B →+* D₁.level.B)

include hconn in
lemma exists_cmap (s : D₁.S) : ∃ x, evφ φ s (D₂.idem x) = 1 := by
  have hid : ∀ x, evφ φ s (D₂.idem x) = 0 ∨ evφ φ s (D₂.idem x) = 1 := fun x =>
    hconn _ ((isIdempotentElem_idem D₂ x).map (evφ φ s))
  by_contra hne
  push Not at hne
  have hsum := congrArg (evφ φ s) D₂.sum_idem
  rw [map_sum, map_one, Finset.sum_eq_zero fun x _ => (hid x).resolve_right (hne x)] at hsum
  exact zero_ne_one hsum

/-- **The copy map** of a morphism of induced levels: the copy `s` of `G` maps into the copy
`cmap s` of `H` (the unique `x` with `ev_s (φ (idem x)) = 1`; `B'_G` is connected). -/
def cmap (s : D₁.S) : D₂.S := (exists_cmap hconn φ s).choose

lemma evφ_idem_cmap (s : D₁.S) : evφ φ s (D₂.idem (cmap hconn φ s)) = 1 :=
  (exists_cmap hconn φ s).choose_spec

lemma evφ_idem_of_ne (s : D₁.S) {x : D₂.S} (hx : x ≠ cmap hconn φ s) :
    evφ φ s (D₂.idem x) = 0 := by
  have h := congrArg (evφ φ s) (idem_mul_idem_of_ne D₂ hx)
  rw [map_mul, map_zero, evφ_idem_cmap, mul_one] at h
  exact h

lemma cmap_eq_of (s : D₁.S) {x : D₂.S} (hx : evφ φ s (D₂.idem x) = 1) : x = cmap hconn φ s := by
  by_contra hne
  rw [evφ_idem_of_ne hconn φ s hne] at hx
  exact zero_ne_one hx

/-- **Factorization through the copy**: `ev_s ∘ φ` only depends on the copy `cmap s` of `B_H`. -/
lemma evφ_eq (s : D₁.S) (y : D₂.level.B) :
    evφ φ s y = evφ φ s (D₂.single (cmap hconn φ s) (D₂.ev (cmap hconn φ s) y)) := by
  rw [← IndData.idem_mul, map_mul, evφ_idem_cmap, one_mul]

/-- The map of copies `B'_H^{(α (cmap s))} → B'_G^{(α s)}` induced by `φ`. -/
def φcopy (s : D₁.S) :
    TwAlg X₂.Lv.L.B (D₂.α (cmap hconn φ s)) →ₐ[R] TwAlg X₁.Lv.L.B (D₁.α s) where
  toFun b := evφ φ s (D₂.single (cmap hconn φ s) b)
  map_one' := by
    change evφ φ s (D₂.single (cmap hconn φ s) 1) = 1
    rw [← IndData.idem_eq, evφ_idem_cmap]
  map_mul' a b :=
    (congrArg (evφ φ s) (D₂.single_mul (cmap hconn φ s) a b)).trans (map_mul _ _ _)
  map_zero' := by
    change evφ φ s (D₂.single _ 0) = 0
    rw [single_zero, map_zero]
  map_add' a b :=
    (congrArg (evφ φ s) (D₂.single_add (cmap hconn φ s) a b)).trans (map_add _ _ _)
  commutes' r := by
    change evφ φ s (D₂.single _ (algebraMap R X₂.Lv.L.B ((D₂.α (cmap hconn φ s))⁻¹ • r))) =
      algebraMap R X₁.Lv.L.B ((D₁.α s)⁻¹ • r)
    rw [single_algebraMap, map_mul, evφ_idem_cmap, one_mul]
    change D₁.ev s (φ.f (algebraMap R D₂.level.B r)) = _
    rw [AlgHom.commutes, ev_algebraMap]

lemma φcopy_ev (s : D₁.S) (y : D₂.level.B) :
    φcopy hconn φ s (D₂.ev (cmap hconn φ s) y) = D₁.ev s (φ.f y) :=
  (evφ_eq hconn φ s y).symm

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra R Ω]

/-- **Lifting geometric points on a copy in the image**: a geometric point of `B_H` lying on the
copy `cmap s` lifts along `φ` (tfg's `exists_comp_eq_of_etale` on the copies; `B'_H` a domain). -/
theorem exists_lift_of_copy [IsDomain X₂.Lv.L.B] (s : D₁.S) (t : D₂.level.B →ₐ[R] Ω)
    (ht : t (D₂.idem (cmap hconn φ s)) = 1) : ∃ t₀ : D₁.level.B →ₐ[R] Ω, t₀.comp φ.f = t := by
  haveI := X₁.Lv.L.etale
  haveI := X₁.Lv.L.finite
  haveI := X₂.Lv.L.etale
  haveI := X₂.Lv.L.finite
  haveI : IsDomain (TwAlg X₂.Lv.L.B (D₂.α (cmap hconn φ s))) :=
    inferInstanceAs (IsDomain X₂.Lv.L.B)
  haveI : Nontrivial (TwAlg X₁.Lv.L.B (D₁.α s)) := inferInstanceAs (Nontrivial X₁.Lv.L.B)
  obtain ⟨v, hv⟩ := exists_comp_eq_of_etale (φcopy hconn φ s) (onCopyAlg D₂ t _ ht)
  refine ⟨v.comp (evAlg D₁ s), AlgHom.ext fun y => ?_⟩
  change v (D₁.ev s (φ.f y)) = t y
  rw [← φcopy_ev hconn φ s y]
  have := congrArg (fun w => w (D₂.ev (cmap hconn φ s) y)) hv
  simp only [AlgHom.comp_apply] at this
  rw [this, onCopyAlg_ev]

end CopyMap

section Geom

variable {X₁ X₂ : TempObj O R A'} {D₁ : IndData μ X₁} {D₂ : IndData μ X₂}
  (hconn : ∀ e : X₁.Lv.L.B, IsIdempotentElem e → e = 0 ∨ e = 1) [Nontrivial X₁.Lv.L.B]
  (φ : D₁.level ⟶ D₂.level)

/-- The map of copies as a ring map `B'_H → B'_G`. -/
def φring (s : D₁.S) : X₂.Lv.L.B →+* X₁.Lv.L.B :=
  ((φcopy hconn φ s : TwAlg X₂.Lv.L.B (D₂.α (cmap hconn φ s)) →ₐ[R] TwAlg X₁.Lv.L.B (D₁.α s)) :
    TwAlg X₂.Lv.L.B (D₂.α (cmap hconn φ s)) →+* TwAlg X₁.Lv.L.B (D₁.α s))

lemma φring_comp (s : D₁.S) :
    (φring hconn φ s).comp (D₂.ev (cmap hconn φ s)) =
      (D₁.ev s).comp (φ.f : D₂.level.B →+* D₁.level.B) :=
  RingHom.ext fun y => φcopy_ev hconn φ s y

lemma φring_injective [IsDomain X₂.Lv.L.B] (s : D₁.S) : Function.Injective (φring hconn φ s) := by
  haveI := X₁.Lv.L.etale
  haveI := X₂.Lv.L.etale
  set a := D₂.α (cmap hconn φ s)
  set b := D₁.α s
  haveI : IsDomain (TwAlg X₂.Lv.L.B a) := inferInstanceAs (IsDomain X₂.Lv.L.B)
  haveI : Nontrivial (TwAlg X₁.Lv.L.B b) := inferInstanceAs (Nontrivial X₁.Lv.L.B)
  letI : Algebra (TwAlg X₂.Lv.L.B a) (TwAlg X₁.Lv.L.B b) := (φcopy hconn φ s).toRingHom.toAlgebra
  haveI : IsScalarTower R (TwAlg X₂.Lv.L.B a) (TwAlg X₁.Lv.L.B b) :=
    IsScalarTower.of_algebraMap_eq fun r => ((φcopy hconn φ s).commutes r).symm
  haveI : Algebra.Etale (TwAlg X₂.Lv.L.B a) (TwAlg X₁.Lv.L.B b) :=
    Algebra.Etale.of_restrictScalars R _ _
  have hinj : Function.Injective (φcopy hconn φ s) := by
    rw [injective_iff_map_eq_zero]
    intro r hr
    by_contra h0
    have hreg := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := TwAlg X₁.Lv.L.B b)
      (mem_nonZeroDivisors_of_ne_zero (M₀ := TwAlg X₂.Lv.L.B a) h0)
    have h1 : (1 : TwAlg X₁.Lv.L.B b) = 0 := hreg (show r • (1 : TwAlg X₁.Lv.L.B b) =
        r • (0 : TwAlg X₁.Lv.L.B b) by
      rw [smul_zero, Algebra.smul_def, mul_one]
      exact hr)
    exact one_ne_zero h1
  exact hinj

variable (ψ : D₁.c.scheme ⟶ D₂.c.scheme)
  (hjψ : D₁.j ≫ ψ = Spec.map (CommRingCat.ofHom (φ.f : D₂.level.B →+* D₁.level.B)) ≫ D₂.j)

include hjψ in
lemma inc_j_ψ (s : D₁.S) :
    X₁.Lv.j ≫ D₁.inc s ≫ ψ =
      Spec.map (CommRingCat.ofHom (φring hconn φ s)) ≫ X₂.Lv.j ≫ D₂.inc (cmap hconn φ s) := by
  rw [← Category.assoc, ← D₁.specMap_ev_j s, Category.assoc, hjψ, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← φring_comp hconn φ s, CommRingCat.ofHom_comp,
    Spec.map_comp, Category.assoc, D₂.specMap_ev_j]

include hjψ in
/-- **The model map sends the copy `s` into the copy `cmap s`** (`j_G` dominant on the copies). -/
lemma copy_ψ_inc [IsDominant X₁.Lv.j] (s : D₁.S) (w : X₁.Lv.c.scheme) :
    D₂.copy (ψ (D₁.inc s w)) = cmap hconn φ s := by
  set c := cmap hconn φ s
  have hC : IsClosed (range (D₂.inc c)) := by
    have : (range (D₂.inc c))ᶜ = ⋃ x ∈ ({c}ᶜ : Set D₂.S), {z | D₂.copy z = x} := by
      ext z
      simp only [mem_compl_iff, mem_iUnion, mem_setOf_eq, mem_singleton_iff, exists_prop,
        ← D₂.copy_eq_iff]
      exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨x, hx, hz⟩ => hz ▸ hx⟩
    rw [← isOpen_compl_iff, this]
    exact isOpen_biUnion fun x _ => D₂.isOpen_copy x
  have hF : IsClosed ((fun w => ψ (D₁.inc s w)) ⁻¹' range (D₂.inc c)) :=
    hC.preimage (ψ.continuous.comp (D₁.inc s).continuous)
  have hsub : range X₁.Lv.j ⊆ (fun w => ψ (D₁.inc s w)) ⁻¹' range (D₂.inc c) := by
    rintro _ ⟨u, rfl⟩
    have h2 := congrArg (fun m : Spec (CommRingCat.of X₁.Lv.L.B) ⟶ D₂.c.scheme => m u)
      (inc_j_ψ hconn φ ψ hjψ s)
    simp only [Scheme.Hom.comp_apply] at h2
    change ψ (D₁.inc s (X₁.Lv.j u)) ∈ range (D₂.inc c)
    rw [h2]
    exact ⟨_, rfl⟩
  have hw : w ∈ (fun w => ψ (D₁.inc s w)) ⁻¹' range (D₂.inc c) :=
    hF.closure_subset_iff.2 hsub (X₁.Lv.j.denseRange.closure_eq ▸ mem_univ w)
  exact (D₂.copy_eq_iff _ c).2 hw

include hjψ in
/-- **The model map hits the whole copy `cmap s`** (`ψ` closed, `j_H` dominant, `φ` injective on
the copies, so the image of `j_H ∘ Spec φ_s` is dense in the copy). -/
lemma inc_mem_range_ψ [IsDominant X₂.Lv.j] [IsDomain X₂.Lv.L.B] (hψc : IsClosedMap ψ)
    (s : D₁.S) (w : X₂.Lv.c.scheme) : D₂.inc (cmap hconn φ s) w ∈ range ψ := by
  set c := cmap hconn φ s
  have hd : DenseRange (Spec.map (CommRingCat.ofHom (φring hconn φ s))) := by
    have h := (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical (f := φring hconn φ s)).2
      (by
        rw [(RingHom.injective_iff_ker_eq_bot _).1 (φring_injective hconn φ s)]
        exact bot_le)
    exact h
  have hd' : DenseRange (X₂.Lv.j ∘ Spec.map (CommRingCat.ofHom (φring hconn φ s))) :=
    X₂.Lv.j.denseRange.comp hd X₂.Lv.j.continuous
  have hsub : range (D₂.inc c ∘ X₂.Lv.j ∘ Spec.map (CommRingCat.ofHom (φring hconn φ s))) ⊆
      range ψ := by
    rintro _ ⟨u, rfl⟩
    have h2 := congrArg (fun m : Spec (CommRingCat.of X₁.Lv.L.B) ⟶ D₂.c.scheme => m u)
      (inc_j_ψ hconn φ ψ hjψ s)
    simp only [Scheme.Hom.comp_apply] at h2
    exact ⟨_, h2⟩
  have hcl : D₂.inc c w ∈ closure (range (D₂.inc c ∘ X₂.Lv.j ∘
      Spec.map (CommRingCat.ofHom (φring hconn φ s)))) := by
    rw [range_comp]
    refine image_closure_subset_closure_image (D₂.inc c).continuous ⟨w, ?_, rfl⟩
    rw [hd'.closure_eq]
    exact mem_univ w
  exact (hψc.isClosed_range.closure_subset_iff.2 hsub) hcl

end Geom

section Sp

variable {X' : TempObj O R A'} (D : IndData μ X') (hX : IndFaithful X')
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

/-- **The specialization of a geometric point on the copy `x` lies in the copy `x`.** -/
lemma copy_sp (t : D.level.B →ₐ[R] Ω) (x : D.S) (hx : t (D.idem x) = 1) :
    D.copy ((D.lv hX).sp V hV t).1 = x := by
  set r := D.onCopy (t : D.level.B →+* Ω) x hx
  have ht : (t : D.level.B →+* Ω) = r.comp (D.ev x) :=
    RingHom.ext fun y => (D.onCopy_ev _ x hx y).symm
  set y := Spec.map (CommRingCat.ofHom r) ≫ X'.Lv.j
  have hpt : (D.lv hX).point t = y ≫ D.inc x := by
    change Spec.map (CommRingCat.ofHom (t : D.level.B →+* Ω)) ≫ D.j = _
    rw [ht, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, D.specMap_ev_j,
      Category.assoc]
  have hy : y ≫ X'.Lv.c.toSpec = Spec.map (CommRingCat.ofHom (valToField O)) := by
    rw [← D.inc_toSpec x, ← Category.assoc, ← hpt]
    exact (D.lv hX).point_toSpec t
  have key : ∀ (z₁ z₂ : Spec (CommRingCat.of Ω) ⟶ D.c.scheme) (h : z₁ = z₂) h₁ h₂,
      TemperedFundamentalGroups.sp D.c.toSpec V hV z₁ h₁ =
        TemperedFundamentalGroups.sp D.c.toSpec V hV z₂ h₂ := by
    rintro _ _ rfl _ _
    rfl
  have h1 : ((D.lv hX).sp V hV t).1 = D.inc x (TemperedFundamentalGroups.sp
      X'.Lv.c.toSpec V hV y hy : X'.Lv.c.scheme) := by
    have e1 := key ((D.lv hX).point t) (y ≫ D.inc x) hpt ((D.lv hX).point_toSpec t)
      (by rw [Category.assoc, D.inc_toSpec x, hy])
    exact (congrArg Subtype.val e1).trans (coe_sp_comp (D.inc x) (D.inc_toSpec x) y hy)
  rw [h1, D.copy_inc]

/-- **The level group moves the copies**: `g` maps the copy `x` to the copy `s * x * (β k)⁻¹`,
`(s, k) = equivT⁻¹ g`. -/
lemma copy_ρ_inc (g : (D.lv hX).L.H) (x : D.S) (w : X'.Lv.c.scheme) :
    D.copy (((D.lv hX).ρ g).hom (D.inc x w)) =
      ((D.equivT hX).symm g).1 * x * (D.β ((D.equivT hX).symm g).2)⁻¹ := by
  change D.copy (D.actHom ((D.equivT hX).symm g) (D.inc x w)) = _
  rw [← Scheme.Hom.comp_apply, D.inc_actHom, Scheme.Hom.comp_apply, D.copy_inc]

end Sp

section OrbGal

variable {A₁ : Type u} [Group A₁] [Subsingleton A₁] [MulSemiringAction A₁ R]

section Theta

variable {X' : TempObj O R A₁} [Subsingleton X'.Lv.L.H] [Finite X'.Lv.L.H]
  (D : IndData (OrbGal.μ₁ A A₁) X') (hX : IndFaithful X') {E : Type u} [TopologicalSpace E]
  {p : E → X'.Lv.Z} (hp : IsUniversalCovering.{u, u, u, u} p) (hc : ∀ z, (p ⁻¹' {z}).Countable)

/-- The points of the covering space of `OrbGal.obj` over the model. -/
lemma coe_Θ_fst (k : (D.lv hX).L.H) (e : E) :
    ((GaloisObject.Θ (D.lv hX) (OrbGal.isUniversalCovering_proj D hX hp)
        (OrbGal.countable_proj D hX hc) ⟨k, e⟩).1.1.1 : D.c.scheme) =
      ((D.lv hX).ρ k).hom (D.inc 1 (p e).1) := by
  rw [GaloisObject.Θ_fst]
  change ((D.lv hX).ρs k (D.inc₁S hX (p e))).1 = _
  rw [Level.ρs_apply, IndData.inc₁S_coe]

/-- The copy of a point `(k, e)` of the covering space of `OrbGal.obj` is the `S`-part of `k`. -/
lemma copy_Θ (k : (D.lv hX).L.H) (e : E) :
    D.copy ((GaloisObject.Θ (D.lv hX) (OrbGal.isUniversalCovering_proj D hX hp)
        (OrbGal.countable_proj D hX hc) ⟨k, e⟩).1.1.1 : D.c.scheme) =
      ((D.equivT hX).symm k).1 := by
  rw [coe_Θ_fst D hX hp hc, copy_ρ_inc, OrbGal.β_eq_one, inv_one, mul_one, mul_one]

end Theta

variable {X₁ X₂ : TempObj O R A₁} [Subsingleton X₁.Lv.L.H] [Finite X₁.Lv.L.H]
  [Subsingleton X₂.Lv.L.H] [Finite X₂.Lv.L.H]
  {D₁ : IndData (OrbGal.μ₁ A A₁) X₁} {D₂ : IndData (OrbGal.μ₁ A A₁) X₂}
  {hX₁ : IndFaithful X₁} {hX₂ : IndFaithful X₂} {E₁ E₂ : Type u} [TopologicalSpace E₁]
  [TopologicalSpace E₂] {p₁ : E₁ → X₁.Lv.Z} {p₂ : E₂ → X₂.Lv.Z}
  {hp₁ : IsUniversalCovering.{u, u, u, u} p₁} {hp₂ : IsUniversalCovering.{u, u, u, u} p₂}
  {hc₁ : ∀ z, (p₁ ⁻¹' {z}).Countable} {hc₂ : ∀ z, (p₂ ⁻¹' {z}).Countable}
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

set_option maxHeartbeats 800000 in
-- the proof unfolds the induced levels of both `OrbGal` objects (about 16 s locally)
/-- **The lifting condition for morphisms of `OrbGal` objects** (proved). For orbifold Galois
objects `OrbGal.obj D₁ …`, `OrbGal.obj D₂ …` (induced from scheme levels with trivial `H`, `B'_G`
connected, `B'_H` a domain, dominant model maps `j`), every morphism satisfies
`FibreLiftCond`. -/
theorem fibreLiftCond_orbGal
    (hconn : ∀ e : X₁.Lv.L.B, IsIdempotentElem e → e = 0 ∨ e = 1) [IsDomain X₂.Lv.L.B]
    [IsDominant X₁.Lv.j] [IsDominant X₂.Lv.j]
    (f : OrbGal.obj D₁ hX₁ hp₁ hc₁ ⟶ OrbGal.obj D₂ hX₂ hp₂ hc₂) : FibreLiftCond V hV f := by
  haveI : Nontrivial X₁.Lv.L.B := hX₁.nontrivial
  haveI := hp₁.connectedSpace
  haveI := hp₂.connectedSpace
  set Θ₁ := GaloisObject.Θ (D₁.lv hX₁) (OrbGal.isUniversalCovering_proj D₁ hX₁ hp₁)
    (OrbGal.countable_proj D₁ hX₁ hc₁)
  set Θ₂ := GaloisObject.Θ (D₂.lv hX₂) (OrbGal.isUniversalCovering_proj D₂ hX₂ hp₂)
    (OrbGal.countable_proj D₂ hX₂ hc₂)
  rintro ⟨⟨t', p'⟩, hq'⟩
  set k' := (Θ₂.symm p').1
  set e' := (Θ₂.symm p').2
  have hp' : p' = Θ₂ ⟨k', e'⟩ := (Θ₂.apply_symm_apply p').symm
  obtain ⟨e₁⟩ := (inferInstance : Nonempty E₁)
  set P₁ := Θ₁ ⟨1, e₁⟩
  set k₁ := (Θ₂.symm (f.h P₁)).1
  set e₁' := (Θ₂.symm (f.h P₁)).2
  have hP₁ : f.h P₁ = Θ₂ ⟨k₁, e₁'⟩ := (Θ₂.apply_symm_apply _).symm
  obtain ⟨g, hgH, hga⟩ := (D₁.lv hX₁).L.surjective
    (k'.1.a * k₁.1.a⁻¹)
  set gH : (D₁.lv hX₁).L.H := ⟨g, hgH⟩
  let r : (D₁.lv hX₁).L.H →* (D₂.lv hX₂).L.H := f.φ.r
  have hra : ∀ g, (r g).1.a = g.1.a := f.φ.r_a
  set c : (D₂.lv hX₂).L.H := r gH * k₁
  set k : (D₂.lv hX₂).L.H := c * k'⁻¹
  have hk : k ∈ (D₂.lv hX₂).L.H0 := by
    rw [FiniteLevel.mem_H0]
    change ((r gH).1 * k₁.1 * k'.1⁻¹).a = 1
    rw [SemilinearAut.mul_a, SemilinearAut.mul_a, SemilinearAut.inv_a, hra]
    change g.a * _ * _ = 1
    rw [hga]
    group
  -- the points `p₀ = g • P₁` and `k • p'` and their images
  set p₀ := (OrbGal.obj D₁ hX₁ hp₁ hc₁).P.act gH P₁
  have hp₀ : f.h p₀ = Θ₂ ⟨c, e₁'⟩ := by
    rw [f.h_act, hP₁]
    exact (GaloisObject.act_Θ (r gH) ⟨k₁, e₁'⟩).trans rfl
  have hkp' : (OrbGal.obj D₂ hX₂ hp₂ hc₂).P.act k p' = Θ₂ ⟨c, e'⟩ := by
    rw [hp']
    refine (GaloisObject.act_Θ k ⟨k', e'⟩).trans ?_
    exact congrArg Θ₂ (Sigma.ext (inv_mul_cancel_right c k') HEq.rfl)
  -- copies
  set sG := ((D₁.equivT hX₁).symm gH).1
  have hcopy : ((D₂.equivT hX₂).symm c).1 = cmap hconn f.φ sG := by
    have h1 := copy_Θ D₂ hX₂ hp₂ hc₂ c e₁'
    rw [← hp₀] at h1
    have h2 : ((f.h p₀).1.1.1 : D₂.c.scheme) = f.ψ (p₀.1.1.1 : D₁.c.scheme) := f.fst_h p₀
    have h3 : p₀ = Θ₁ ⟨gH * 1, e₁⟩ := GaloisObject.act_Θ _ _
    have h4 : D₁.copy (p₀.1.1.1 : D₁.c.scheme) = sG := by
      rw [h3, copy_Θ D₁ hX₁ hp₁ hc₁, mul_one]
    obtain ⟨w, hw⟩ := (D₁.copy_eq_iff _ sG).1 h4
    rw [← h1, h2, ← hw]
    exact copy_ψ_inc hconn f.φ f.ψ f.j_ψ sG w
  -- the lift of `k • t'`
  set t'' := FiniteLevel.fibreAct Ω (D₂.lv hX₂).L ⟨k, hk⟩ t'
  have hsp : ((D₂.lv hX₂).sp V hV t'').1 = ((Θ₂ ⟨c, e'⟩).1.1.1 : D₂.c.scheme) := by
    rw [← hkp', (OrbGal.obj D₂ hX₂ hp₂ hc₂).P.act_fst, Level.ρs_apply]
    exact (Level.sp_fibreAct V hV (D₂.lv hX₂) ⟨k, hk⟩ t').trans (congrArg _ hq'.symm)
  obtain ⟨x, hx⟩ := D₂.exists_idem (show D₂.level.B →+* Ω from t''.toRingHom)
  have hxc : x = cmap hconn f.φ sG := by
    rw [← hcopy, ← copy_Θ D₂ hX₂ hp₂ hc₂ c e', ← hsp]
    exact (copy_sp D₂ hX₂ V hV t'' x hx).symm
  subst hxc
  obtain ⟨t₀, ht₀⟩ := exists_lift_of_copy hconn f.φ sG t'' hx
  refine ⟨⟨k, hk⟩, t₀, ht₀, range fun e => Θ₂ ⟨c, e⟩, p₀, ?_, ⟨e₁', hp₀.symm⟩,
    ⟨e', hkp'.symm⟩, ?_⟩
  · exact isPreconnected_range (Θ₂.continuous.comp continuous_sigmaMk)
  · rintro _ ⟨e₂, rfl⟩
    have hz : D₂.copy ((Θ₂ ⟨c, e₂⟩).1.1.1 : D₂.c.scheme) = cmap hconn f.φ sG := by
      rw [copy_Θ D₂ hX₂ hp₂ hc₂, hcopy]
    obtain ⟨w, hw⟩ := (D₂.copy_eq_iff _ _).1 hz
    obtain ⟨v, hv⟩ := inc_mem_range_ψ hconn f.φ f.ψ f.j_ψ
      (SemistableReduction.ModelCode.isClosedMap_of_comp_eq f.ψ f.ψ_toSpec) sG w
    have hvZ : v ∈ specialFibre (D₁.lv hX₁).c.toSpec := by
      have hmem := ((Θ₂ ⟨c, e₂⟩).1.1).2
      rw [← hw, ← hv] at hmem
      have h := Scheme.Hom.comp_apply f.ψ (OrbGal.obj D₂ hX₂ hp₂ hc₂).Lv.c.toSpec v
      rw [f.ψ_toSpec] at h
      exact h.trans hmem
    exact ⟨⟨v, hvZ⟩, Subtype.ext ((coe_specialFibreMap _ _ _).trans (hv.trans hw))⟩

end OrbGal

section GalOI

variable [IsDiscreteValuationRing O] [Algebra.Smooth K R] [IsDomain R]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower K R Ω]

/-- **Surjectivity on fibres for `galOI` from `ModelFibreTrans`** (proved): a morphism `f : G ⟶ H`
of objects of `galOI` is surjective on `tempFibre`-fibres at `V` as soon as `ModelFibreTrans`
holds for the morphism `e_G⁻¹ ≫ f ≫ e_H` between the `OrbGal` normal forms of `G` and `H`
(here obtained from `ModelFibreTransOI`). Proof: `surjective_fibreMap_of_trans` with
`fibreLiftCond_orbGal` (`B'_H` is a domain by tfg's `isDomain_of_connected`, `R` being
integrally closed by `isIntegrallyClosed_of_smooth`) and `locallyConnectedSpace_Z`, transported
along the isomorphisms `e_G`, `e_H`. -/
theorem surjective_fibreMap_galOI (htr : ModelFibreTransOI O R A Ω)
    (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O) {G H : TempObj O R A}
    (hG : galOI O R A Ω G) (hH : galOI O R A Ω H) (f : G ⟶ H) :
    Function.Surjective ((tempFibre O R A V hV).map f) := by
  haveI : IsIntegrallyClosed R := SmoothNormal.isIntegrallyClosed_of_smooth K R
  obtain ⟨Lv₁, i1, i2, i3, i4, i5, hdim₁, z₁, D₁, hX₁, hne₁, hgal₁, hidem₁, hsym₁, hact₁, hss₁,
    hdom₁, hoi₁, ⟨eG⟩⟩ := hG
  obtain ⟨Lv₂, j1, j2, j3, j4, j5, hdim₂, z₂, D₂, hX₂, hne₂, hgal₂, hidem₂, hsym₂, hact₂, hss₂,
    hdom₂, hoi₂, ⟨eH⟩⟩ := hH
  set G₀ := OrbGal.obj D₁ hX₁ (universalCovering.isUniversalCovering.{u, u, u} hdim₁ z₁)
    (universalCovering.isUniversalCovering.{u, u, u} hdim₁ z₁).countable_fibre
  set H₀ := OrbGal.obj D₂ hX₂ (universalCovering.isUniversalCovering.{u, u, u} hdim₂ z₂)
    (universalCovering.isUniversalCovering.{u, u, u} hdim₂ z₂).countable_fibre
  have hG₀ : galOI O R A Ω G₀ := ⟨Lv₁, i1, i2, i3, i4, i5, hdim₁, z₁, D₁, hX₁, hne₁, hgal₁,
    hidem₁, hsym₁, hact₁, hss₁, hdom₁, hoi₁, ⟨Iso.refl _⟩⟩
  have hH₀ : galOI O R A Ω H₀ := ⟨Lv₂, j1, j2, j3, j4, j5, hdim₂, z₂, D₂, hX₂, hne₂, hgal₂,
    hidem₂, hsym₂, hact₂, hss₂, hdom₂, hoi₂, ⟨Iso.refl _⟩⟩
  set f' : G₀ ⟶ H₀ := eG.inv ≫ f ≫ eH.hom
  haveI : Algebra.Etale R Lv₂.L.B := Lv₂.L.etale
  haveI : Nontrivial Lv₂.L.B := hX₂.nontrivial
  haveI : IsDomain Lv₂.L.B :=
    SemistableReduction.EtaleConnectedDomain.isDomain_of_connected (A := R) hidem₂
  haveI : IsSchemeTheoreticallyDominant Lv₁.j := hdom₁
  haveI : IsSchemeTheoreticallyDominant Lv₂.j := hdom₂
  haveI : QuasiCompact (Lv₁.j ≫ Lv₁.c.toSpec) := by rw [Lv₁.j_toSpec]; infer_instance
  haveI : QuasiCompact Lv₁.j := QuasiCompact.of_comp Lv₁.j Lv₁.c.toSpec
  haveI : QuasiCompact (Lv₂.j ≫ Lv₂.c.toSpec) := by rw [Lv₂.j_toSpec]; infer_instance
  haveI : QuasiCompact Lv₂.j := QuasiCompact.of_comp Lv₂.j Lv₂.c.toSpec
  haveI : IsDominant Lv₁.j := inferInstance
  haveI : IsDominant Lv₂.j := inferInstance
  haveI : IsDomain (GaloisObject.universalObj Lv₂ hdim₂ z₂).Lv.L.B :=
    inferInstanceAs (IsDomain Lv₂.L.B)
  haveI : IsDominant (GaloisObject.universalObj Lv₁ hdim₁ z₁).Lv.j :=
    inferInstanceAs (IsDominant Lv₁.j)
  haveI : IsDominant (GaloisObject.universalObj Lv₂ hdim₂ z₂).Lv.j :=
    inferInstanceAs (IsDominant Lv₂.j)
  haveI := locallyConnectedSpace_Z G₀
  have hsurj : Function.Surjective ((tempFibre O R A V hV).map f') :=
    surjective_fibreMap_of_trans V hV f' (htr G₀ H₀ hG₀ hH₀ f')
      (fibreLiftCond_orbGal V hV hidem₁ f')
  intro y
  obtain ⟨x', hx'⟩ := hsurj ((tempFibre O R A V hV).map eH.hom y)
  refine ⟨(tempFibre O R A V hV).map eG.inv x', ?_⟩
  have hcomp : eG.inv ≫ f = f' ≫ eH.inv := by
    simp only [f', Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← Functor.map_comp_apply, hcomp, Functor.map_comp_apply, hx']
  exact Iso.hom_inv_id_apply ((tempFibre O R A V hV).mapIso eH) y

/-- **`GalFibreSurjOI` from `ModelFibreTransOI`** (proved; `surjective_fibreMap_galOI`). This is
the WP-GFSOI reduction: the only remaining input is the geometric statement
`ModelFibreTransOI`. -/
theorem galFibreSurjOI_of_modelFibreTransOI (htr : ModelFibreTransOI O R A Ω) :
    GalFibreSurjOI O R A Ω := fun V hV _ _ hG hH f =>
  surjective_fibreMap_galOI htr V hV hG hH f

end GalOI

end

end GalFibreInd

end PrimeStrip

end Multiradial

end Iut
