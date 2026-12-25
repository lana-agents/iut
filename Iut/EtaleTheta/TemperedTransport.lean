/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.Tempered.BaseChangeComp

/-!
# Transport of the tempered fundamental group along isomorphisms (MR30 Phase I, WP-B0c)

`tempered-fundamental-groups` defines `temperedPi1 O R A V hV` as the automorphism group of the
fibre functor of the tempered category of `[Spec R / A]` at the geometric point `R → Ω`, with a
valuation subring `V ⊆ Ω` over `O`. It has functoriality in `R` (`temperedPi1Map`, for maps of
orbifolds into the *same* `Ω`), but no transport along a change of the geometric point. This file
adds the two generic transports needed to compare tempered groups computed in different
algebraically closed fields (WP-B0c: MR14's Tate curve lives in `FFClosure (curveE E_q)`, the
genuine `Π_v` of the initial Θ-data in `Genuine.Ω E_v`):

* **change of the geometric point** (`temperedPi1PointEquiv`): for an `R`-algebra isomorphism
  `σ : Ω ≃ₐ[R] Ω'` with `σ(V) = V'`, `temperedPi1 O R A V hV ≃ₜ* temperedPi1 O R A V' hV'`. It is
  induced by the natural isomorphism of fibre functors `(t, p) ↦ (σ ∘ t, p)`
  (`pointFibreIso`); the only geometric input is that specialization is invariant under `σ`
  (`sp_fieldHom`, the argument of tfg's `sp_galois` for a field homomorphism `Ω → Ω'`);
* **change of the coordinate ring** (`temperedPi1RingEquiv`): for a `K`-algebra isomorphism
  `e : R ≃ₐ[K] R'`, equivariant along `A ≃* A'` and compatible with the maps to `Ω`,
  `temperedPi1 O R A V hV ≃ₜ* temperedPi1 O R' A' V hV`; the two directions are tfg's
  `temperedPi1Map` of `e` and of `e⁻¹`, inverse to each other by `temperedPi1Map_comp` and
  `temperedPi1Map_id`.

Everything here is generic (any field `K`, valuation subring `O`, orbifold `[Spec R / A]`) and
proved; no hypotheses beyond the stated compatibilities.

`FibreAut.congr`: a natural isomorphism of fibre functors induces a topological isomorphism of
their automorphism groups (`FibreAut.restrict` along the identity functor in both directions).
-/

universe w v u

open CategoryTheory AlgebraicGeometry Pi1.Orbifold TemperedFundamentalGroups

noncomputable section

namespace Pi1.Orbifold.FibreAut

variable {C : Type u} [Category.{v} C] {F F' : C ⥤ Type w}

/-- **A natural isomorphism of fibre functors induces an isomorphism of their automorphism
groups** (restriction along the identity functor in both directions). -/
def congr (e : F ≅ F') : FibreAut F ≃ₜ* FibreAut F' where
  toFun := restrict (𝟭 C) (Functor.leftUnitor F ≪≫ e)
  invFun := restrict (𝟭 C) (Functor.leftUnitor F' ≪≫ e.symm)
  left_inv σ := by
    ext c x
    simp only [restrict_app, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      NatTrans.comp_app, Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app]
    change e.inv.app c (e.hom.app c (σ.app c (e.inv.app c (e.hom.app c x)))) = σ.app c x
    rw [Iso.hom_inv_id_app_apply, Iso.hom_inv_id_app_apply]
  right_inv σ := by
    ext c x
    simp only [restrict_app, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
      NatTrans.comp_app, Functor.leftUnitor_hom_app, Functor.leftUnitor_inv_app]
    change e.hom.app c (e.inv.app c (σ.app c (e.hom.app c (e.inv.app c x)))) = σ.app c x
    rw [Iso.inv_hom_id_app_apply, Iso.inv_hom_id_app_apply]
  map_mul' := map_mul _
  continuous_toFun := continuous_restrict _ _
  continuous_invFun := continuous_restrict _ _

lemma congr_app (e : F ≅ F') (σ : FibreAut F) (c : C) (x : F'.obj c) :
    (congr e σ).app c x = e.hom.app c (σ.app c (e.inv.app c x)) := rfl

lemma congr_symm_app (e : F ≅ F') (σ : FibreAut F') (c : C) (x : F.obj c) :
    ((congr e).symm σ).app c x = e.inv.app c (σ.app c (e.hom.app c x)) := rfl

end Pi1.Orbifold.FibreAut

namespace TemperedFundamentalGroups

/-! ### Specialization along a field homomorphism -/

section Sp

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K Ω']
  {V : ValuationSubring Ω} {V' : ValuationSubring Ω'}

/-- The restriction `V → V'` of a field homomorphism `σ : Ω → Ω'` with `σ⁻¹(V') = V`. -/
def restrictValHom (σ : Ω →+* Ω') (hσ : ∀ x, σ x ∈ V' ↔ x ∈ V) : V →+* V' :=
  (σ.comp V.subtype).codRestrict V'.toSubring fun x ↦ (hσ x).2 x.2

instance (σ : Ω →+* Ω') (hσ : ∀ x, σ x ∈ V' ↔ x ∈ V) : IsLocalHom (restrictValHom σ hσ) := by
  refine ⟨fun a ha ↦ ?_⟩
  obtain ⟨u, hu⟩ := ha.exists_left_inv
  have hu' : (u : Ω') * σ a = 1 := congrArg Subtype.val hu
  have ha0 : (a : Ω) ≠ 0 := by
    rintro h
    simp [h] at hu'
  have hinv : σ ((a : Ω)⁻¹) = u := by
    rw [map_inv₀]
    exact (eq_inv_of_mul_eq_one_left hu').symm
  have hmem : (a : Ω)⁻¹ ∈ V := (hσ _).1 (by rw [hinv]; exact u.2)
  exact isUnit_iff_exists_inv.mpr ⟨⟨_, hmem⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

variable {hV : V.comap (algebraMap K Ω) = O} {X : Scheme.{u}} {f : X ⟶ Spec (CommRingCat.of O)}

lemma comap_eq_of_fieldHom (hV : V.comap (algebraMap K Ω) = O) (σ : Ω →+* Ω')
    (hc : ∀ c : K, σ (algebraMap K Ω c) = algebraMap K Ω' c) (hσ : ∀ x, σ x ∈ V' ↔ x ∈ V) :
    V'.comap (algebraMap K Ω') = O := by
  rw [← hV]
  ext c
  simp only [ValuationSubring.mem_comap]
  rw [← hσ, hc]

/-- **Specialization is invariant under a field homomorphism `σ : Ω → Ω'` over `K` with
`σ⁻¹(V') = V`** (the argument of tfg's `sp_galois`, for two fields). -/
lemma sp_fieldHom [UniversallyClosed f] [IsSeparated f] (σ : Ω →+* Ω')
    (hc : ∀ c : K, σ (algebraMap K Ω c) = algebraMap K Ω' c)
    (hσ : ∀ x, σ x ∈ V' ↔ x ∈ V) (x : Spec (CommRingCat.of Ω) ⟶ X)
    (hx : x ≫ f = Spec.map (CommRingCat.ofHom (valToField O))) :
    sp f V' (comap_eq_of_fieldHom hV σ hc hσ)
      (Spec.map (CommRingCat.ofHom σ) ≫ x) (by
        rw [Category.assoc, hx, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2
        ext a
        simp [valToField, hc]) = sp f V hV x hx := by
  ext
  rw [sp_eq_of_lift _ _ (Spec.map (CommRingCat.ofHom (restrictValHom σ hσ)) ≫
    (spLift (hV := hV) x hx).l)]
  · change (spLift (hV := hV) x hx).l _ = (spLift (hV := hV) x hx).l _
    congr 1
    exact IsLocalRing.comap_closedPoint (restrictValHom σ hσ)
  · have e : (algebraMap V' Ω').comp (restrictValHom σ hσ) = σ.comp (algebraMap V Ω) := by
      ext; rfl
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e,
      CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, spLift_fac_left]
  · have e : (restrictValHom σ hσ).comp (valToVal O V hV) =
        valToVal O V' (comap_eq_of_fieldHom hV σ hc hσ) := by
      ext a
      exact hc _
    have h2 := spLift_fac_right (hV := hV) x hx
    calc Spec.map (CommRingCat.ofHom (restrictValHom σ hσ)) ≫ (spLift (hV := hV) x hx).l ≫ f
        = Spec.map (CommRingCat.ofHom (restrictValHom σ hσ)) ≫
            Spec.map (CommRingCat.ofHom (valToVal O V hV)) := by erw [h2]
      _ = _ := by rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, e]

end Sp

/-! ### Change of the geometric point -/

section Point

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  {Ω Ω' : Type u} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K Ω'] [Algebra R Ω] [Algebra R Ω']
  [IsScalarTower K R Ω] [IsScalarTower K R Ω']
  (σ : Ω ≃ₐ[R] Ω') {V : ValuationSubring Ω} {V' : ValuationSubring Ω'}

omit [IsScalarTower K R Ω] [IsScalarTower K R Ω'] in
lemma commutes_K [IsScalarTower K R Ω] [IsScalarTower K R Ω'] (c : K) :
    (σ : Ω →+* Ω') (algebraMap K Ω c) = algebraMap K Ω' c := by
  rw [IsScalarTower.algebraMap_apply K R Ω, IsScalarTower.algebraMap_apply K R Ω']
  exact σ.commutes _

variable (hσ : ∀ x, σ x ∈ V' ↔ x ∈ V)
include hσ

lemma symm_mem_iff : ∀ x, σ.symm x ∈ V ↔ x ∈ V' := fun x => by
  rw [← hσ, AlgEquiv.apply_symm_apply]

variable (hV : V.comap (algebraMap K Ω) = O)
include hV

/-- The valuation `V'` lies over `O`. -/
lemma comap_eq_point : V'.comap (algebraMap K Ω') = O :=
  comap_eq_of_fieldHom hV (σ : Ω →+* Ω') (commutes_K σ) hσ

namespace Level

/-- **The specialization of a geometric point is invariant under `σ`.** -/
lemma sp_comp_point (Lv : Level O R A) (t : Lv.L.B →ₐ[R] Ω) :
    Lv.sp V' (comap_eq_point σ hσ hV) ((σ : Ω →ₐ[R] Ω').comp t) = Lv.sp V hV t := by
  unfold Level.sp
  rw [← sp_fieldHom (hV := hV) (σ : Ω →+* Ω') (commutes_K σ) hσ (Lv.point t)
    (Level.point_toSpec Lv t)]
  congr 1
  rw [Level.point, Level.point, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

end Level

namespace TempObj

/-- `(t, p) ↦ (σ ∘ t, p)` on the pairs defining the fibre. -/
def prePoint (X : TempObj O R A) (q : PreFibre Ω V hV X) :
    PreFibre Ω' V' (comap_eq_point σ hσ hV) X :=
  ⟨((σ : Ω →ₐ[R] Ω').comp q.1.1, q.1.2), by
    rw [Level.sp_comp_point σ hσ hV]
    exact q.2⟩

lemma prePoint_smul (X : TempObj O R A) (g : X.Lv.L.H0) (q : PreFibre Ω V hV X) :
    prePoint σ hσ hV X (g • q) = g • prePoint σ hσ hV X q :=
  Subtype.ext (Prod.ext (AlgHom.ext fun _ => rfl) rfl)

lemma prePoint_symm (X : TempObj O R A) (q : PreFibre Ω V hV X) :
    prePoint σ.symm (symm_mem_iff σ hσ) (comap_eq_point σ hσ hV) X (prePoint σ hσ hV X q) = q :=
  Subtype.ext (Prod.ext (AlgHom.ext fun _ => σ.symm_apply_apply _) rfl)

lemma prePoint_symm' (X : TempObj O R A) (q : PreFibre Ω' V' (comap_eq_point σ hσ hV) X) :
    prePoint σ hσ hV X (prePoint σ.symm (symm_mem_iff σ hσ) (comap_eq_point σ hσ hV) X q) = q :=
  Subtype.ext (Prod.ext (AlgHom.ext fun _ => σ.apply_symm_apply _) rfl)

/-- **The fibre at the geometric point `σ ∘ (R → Ω)`** is the fibre at `R → Ω`. -/
def pointFibreEquiv (X : TempObj O R A) :
    Fibre Ω V hV X ≃ Fibre Ω' V' (comap_eq_point σ hσ hV) X where
  toFun := Quotient.map (prePoint σ hσ hV X) fun q q' ⟨g, hg⟩ => by
    rw [← hg, prePoint_smul]
    exact ⟨g, rfl⟩
  invFun := Quotient.map (prePoint σ.symm (symm_mem_iff σ hσ) (comap_eq_point σ hσ hV) X)
    fun q q' ⟨g, hg⟩ => by
      rw [← hg, prePoint_smul]
      exact ⟨g, rfl⟩
  left_inv x := by
    induction x using Quotient.inductionOn
    exact congrArg Quotient.mk'' (prePoint_symm σ hσ hV X _)
  right_inv x := by
    induction x using Quotient.inductionOn
    exact congrArg Quotient.mk'' (prePoint_symm' σ hσ hV X _)

lemma pointFibreEquiv_mk (X : TempObj O R A) (q : PreFibre Ω V hV X) :
    pointFibreEquiv σ hσ hV X (Quotient.mk'' q) = Quotient.mk'' (prePoint σ hσ hV X q) := rfl

end TempObj

variable (O R A) in
/-- **Changing the geometric point along `σ` is a natural isomorphism of fibre functors.** -/
def pointFibreIso :
    tempFibre O R A V hV ≅ tempFibre O R A V' (comap_eq_point σ hσ hV) :=
  NatIso.ofComponents (fun X => (TempObj.pointFibreEquiv σ hσ hV X).toIso) fun {X Y} m => by
    ext x
    induction x using Quotient.inductionOn with
    | h q => exact congrArg Quotient.mk'' (Subtype.ext (Prod.ext (AlgHom.ext fun _ => rfl) rfl))

variable (O R A) in
/-- **The tempered fundamental group does not depend on the geometric point up to an
isomorphism of fields**: `σ : Ω ≃ₐ[R] Ω'` with `σ(V) = V'` induces
`temperedPi1 O R A V hV ≃ₜ* temperedPi1 O R A V' hV'`. -/
def temperedPi1PointEquiv :
    temperedPi1 O R A V hV ≃ₜ* temperedPi1 O R A V' (comap_eq_point σ hσ hV) :=
  FibreAut.congr (pointFibreIso O R A σ hσ hV)

lemma temperedPi1PointEquiv_app (γ : temperedPi1 O R A V hV) (X : TempObj O R A)
    (x : TempObj.Fibre Ω' V' (comap_eq_point σ hσ hV) X) :
    (temperedPi1PointEquiv O R A σ hσ hV γ).app X x =
      TempObj.pointFibreEquiv σ hσ hV X (γ.app X ((TempObj.pointFibreEquiv σ hσ hV X).symm x)) :=
  rfl

end Point

/-! ### Change of the coordinate ring -/

section Ring

variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R R' : Type u} [CommRing R] [CommRing R'] [Algebra K R] [Algebra K R']
  {A A' : Type u} [Group A] [Group A'] [MulSemiringAction A R] [MulSemiringAction A' R']
  {Ω : Type u} [Field Ω] [Algebra K Ω] [Algebra R Ω] [Algebra R' Ω]
  [IsScalarTower K R Ω] [IsScalarTower K R' Ω]
  (e : R ≃ₐ[K] R') (α : A ≃* A')
  (V : ValuationSubring Ω) (hV : V.comap (algebraMap K Ω) = O)

/-- `R → R'` along `e`, as an algebra. -/
abbrev algOfEquiv : Algebra R R' := (e : R →+* R').toAlgebra

/-- `R' → R` along `e⁻¹`, as an algebra. -/
abbrev algOfEquivSymm : Algebra R' R := (e.symm : R' →+* R).toAlgebra

lemma symm_smul (he : ∀ (a : A) (r : R), e (a • r) = α a • e r) (a' : A') (r' : R') :
    e.symm (a' • r') = α.symm a' • e.symm r' := by
  apply e.injective
  rw [AlgEquiv.apply_symm_apply, he, MulEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]

/-- The map of orbifolds `[Spec R' / A'] → [Spec R / A]` given by `e`. -/
def orbMapOfEquiv (he : ∀ (a : A) (r : R), e (a • r) = α a • e r) :
    @OrbMap R _ A _ _ R' _ (algOfEquiv e) A' _ _ :=
  letI := algOfEquiv e
  { α := α.symm.toMonoidHom
    map_smul := fun a' r => by
      change e (α.symm a' • r) = a' • e r
      rw [he, MulEquiv.apply_symm_apply]
    injective := e.injective }

/-- The map of orbifolds `[Spec R / A] → [Spec R' / A']` given by `e⁻¹`. -/
def orbMapOfEquivSymm (he : ∀ (a : A) (r : R), e (a • r) = α a • e r) :
    @OrbMap R' _ A' _ _ R _ (algOfEquivSymm e) A _ _ :=
  letI := algOfEquivSymm e
  { α := α.toMonoidHom
    map_smul := fun a r' => by
      change e.symm (α a • r') = a • e.symm r'
      rw [symm_smul e α he, MulEquiv.symm_apply_apply]
    injective := e.symm.injective }

/-- **The tempered fundamental group is invariant under isomorphisms of the coordinate ring**
compatible with the actions and with the geometric point: `temperedPi1Map` of `e` and of `e⁻¹`
are inverse to each other. -/
def temperedPi1RingEquiv (he : ∀ (a : A) (r : R), e (a • r) = α a • e r)
    (hΩ : ∀ r, algebraMap R' Ω (e r) = algebraMap R Ω r) :
    temperedPi1 O R A V hV ≃ₜ* temperedPi1 O R' A' V hV :=
  letI i₁ := algOfEquiv e
  letI i₂ := algOfEquivSymm e
  haveI : IsScalarTower K R R' := IsScalarTower.of_algebraMap_eq fun c => (e.commutes c).symm
  haveI : IsScalarTower K R' R := IsScalarTower.of_algebraMap_eq fun c => (e.symm.commutes c).symm
  haveI : IsScalarTower R R' Ω := IsScalarTower.of_algebraMap_eq fun r => (hΩ r).symm
  haveI : IsScalarTower R' R Ω := IsScalarTower.of_algebraMap_eq fun r' => by
    change algebraMap R' Ω r' = algebraMap R Ω (e.symm r')
    rw [← hΩ, AlgEquiv.apply_symm_apply]
  haveI : IsScalarTower R R' R := IsScalarTower.of_algebraMap_eq fun r =>
    (e.symm_apply_apply r).symm
  haveI : IsScalarTower R' R R' := IsScalarTower.of_algebraMap_eq fun r' =>
    (e.apply_symm_apply r').symm
  have h₁ : (orbMapOfEquiv e α he).comp (orbMapOfEquivSymm e α he) = OrbMap.id R A := by
    unfold OrbMap.comp OrbMap.id
    congr 1
    ext a
    exact α.symm_apply_apply a
  have h₂ : (orbMapOfEquivSymm e α he).comp (orbMapOfEquiv e α he) = OrbMap.id R' A' := by
    unfold OrbMap.comp OrbMap.id
    congr 1
    ext a
    exact α.apply_symm_apply a
  { toFun := temperedPi1Map (orbMapOfEquivSymm e α he) V hV
    invFun := temperedPi1Map (orbMapOfEquiv e α he) V hV
    left_inv := fun γ => by
      rw [← temperedPi1Map_comp, h₁, temperedPi1Map_id]
    right_inv := fun γ => by
      rw [← temperedPi1Map_comp, h₂, temperedPi1Map_id]
    map_mul' := map_mul _
    continuous_toFun := continuous_temperedPi1Map _ _ _
    continuous_invFun := continuous_temperedPi1Map _ _ _ }

end Ring

end TemperedFundamentalGroups
