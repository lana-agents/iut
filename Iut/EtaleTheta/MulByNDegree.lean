/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.EtaleTheta.MulByNTorsion
import Iut.Cor312.ThetaData.TwoTorsion
import Iut.Util.SkipPremiseIndex

/-!
# Degrees of the `[m]`-division fields in `Ω`, and a counting lemma (WP-DLG)

Let `E` be an elliptic curve over a field `K` of characteristic `0`, `Ω = K(Ē)^alg`, and
`L_m = mulByNField E m ⊆ Ω` the image of the source of `[m] : E → E` (MR14,
`EtaleTheta/MulByNGalois.lean`), so `L_1 = L_X = K(E)`. We prove:

* **`relfinrank_mulByNField_le`**: `[L_{rm} : L_m] ≤ r²`. An `L_m`-embedding `e : L_{rm} → Ω`
  sends the generic point `P_{rm}` of the source of `[rm]` to a point `e(P_{rm})` with
  `r • e(P_{rm}) = P_m` (as `mulByNEmb (r m) ∘ [r]^* = mulByNEmb m`), so
  `e ↦ e(P_{rm}) − P_{rm}` is an injective map to `E[r](Ω)` (an embedding of `K(E)` is fixed by
  the images of `x` and `y`), which has `r²` elements (`Iut.card_torsionBy_eq_sq'`); and the
  number of embeddings of a finite separable extension into the algebraically closed `Ω` is its
  degree (Mathlib's `AlgHom.natCard_of_splits`).
* **`relfinrank_hemiL_mulByNField_le`**: `[L_m : L_X] ≤ m²` (the case `L_1 = L_X`).
* **`encard_image_le_relfinrank`** (generic): if every automorphism in a set `S` of
  automorphisms of `Ω` fixes an intermediate field `A ≤ C` pointwise, and `f(σ)` only depends on
  `σ|_C`, then `f(S)` has at most `[C : A]` elements.

Everything here is proved without hypotheses; it is the field-degree input of WP-DLG's bound on
`ρ_N(lineGroupV hv j)` (`EtaleTheta/LevelQNDegree.lean`).
-/

open IntermediateField

noncomputable section

universe u

namespace Iut.EtaleTheta.LineDegree

attribute [local instance low] Classical.propDecidable

/-! ### Counting restrictions -/

section Count

variable {B Ω : Type*} [Field B] [Field Ω] [Algebra B Ω] [IsAlgClosed Ω] [CharZero B]

/-- The restriction to `C ⊇ A` of an automorphism fixing `A`, as an `A`-algebra map. -/
def resA {A C : IntermediateField B Ω} (h : A ≤ C) (σ : Ω ≃ₐ[B] Ω) (hσ : ∀ a ∈ A, σ a = a) :
    extendScalars h →ₐ[A] Ω where
  toRingHom := (σ : Ω →+* Ω).comp (extendScalars h).val.toRingHom
  commutes' a := hσ a.1 a.2

omit [IsAlgClosed Ω] [CharZero B] in
/-- `C / A` is finite when `C / B` is (`A ≤ C`). -/
theorem finiteDimensional_extendScalars {A C : IntermediateField B Ω} (h : A ≤ C)
    [FiniteDimensional B C] : FiniteDimensional A (extendScalars h) := by
  let e : C ≃ₗ[B] extendScalars h :=
    { toFun := fun x => ⟨x.1, x.2⟩
      invFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  haveI : Module.Finite B (extendScalars h) := Module.Finite.equiv e
  exact Module.Finite.of_restrictScalars_finite B A _

omit [IsAlgClosed Ω] [CharZero B] in
lemma resA_apply {A C : IntermediateField B Ω} (h : A ≤ C) (σ : Ω ≃ₐ[B] Ω)
    (hσ : ∀ a ∈ A, σ a = a) (c : extendScalars h) : resA h σ hσ c = σ c := rfl

/-- **Counting restrictions** (proved): if every `σ ∈ S` fixes `A` pointwise and `f(σ)` only
depends on `σ|_C` (`A ≤ C`, `C / A` finite), then `f(S)` has at most `[C : A]` elements. -/
theorem encard_image_le_relfinrank {A C : IntermediateField B Ω} (h : A ≤ C)
    [FiniteDimensional A (extendScalars h)] {α : Type*} (f : (Ω ≃ₐ[B] Ω) → α)
    (S : Set (Ω ≃ₐ[B] Ω)) (hS : ∀ σ ∈ S, ∀ a ∈ A, σ a = a)
    (hf : ∀ σ ∈ S, ∀ σ' ∈ S, (∀ c ∈ C, σ c = σ' c) → f σ = f σ') :
    (f '' S).encard ≤ relfinrank A C := by
  haveI : CharZero A := charZero_of_injective_algebraMap (algebraMap B A).injective
  have hcard : Nat.card (extendScalars h →ₐ[A] Ω) = relfinrank A C := by
    rw [relfinrank_eq_finrank_of_le h]
    exact AlgHom.natCard_of_splits _ _ _ fun _ => IsAlgClosed.splits _
  have hpick : ∀ y : f '' S, ∃ σ : Ω ≃ₐ[B] Ω, σ ∈ S ∧ f σ = y := fun y => y.2
  let g : f '' S → (extendScalars h →ₐ[A] Ω) := fun y =>
    resA h (hpick y).choose fun a ha => hS _ (hpick y).choose_spec.1 a ha
  have hg : Function.Injective g := by
    intro y y' hyy
    have e1 := (hpick y).choose_spec
    have e2 := (hpick y').choose_spec
    refine Subtype.ext ?_
    rw [← e1.2, ← e2.2]
    refine hf _ e1.1 _ e2.1 fun c hc => ?_
    exact DFunLike.congr_fun hyy ⟨c, hc⟩
  haveI : Finite (extendScalars h →ₐ[A] Ω) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard, relfinrank_eq_finrank_of_le h]
    exact Module.finrank_pos.ne'
  calc (f '' S).encard = ENat.card (f '' S) := rfl
    _ ≤ ENat.card (extendScalars h →ₐ[A] Ω) := ENat.card_le_card_of_injective hg
    _ = relfinrank A C := by rw [ENat.card_eq_coe_natCard, hcard]

/-- The embedding `κ x ↦ κ (β x)` of `C = κ(X)` attached to an automorphism `β` of `X` fixing
`κ⁻¹(A)` (`κ` injective, so well defined). -/
def autEmb {K X : Type*} [Field K] [Field X] [Algebra K X] [Algebra K Ω] (κ : X →ₐ[K] Ω)
    {A C : IntermediateField B Ω} (h : A ≤ C) (hC : ∀ c ∈ C, ∃ x, κ x = c)
    (β : X ≃ₐ[K] X) (hfix : ∀ x, κ x ∈ A → κ (β x) = κ x) : extendScalars h →ₐ[A] Ω :=
  let inv : extendScalars h → X := fun c => (hC c.1 c.2).choose
  have hinv : ∀ c : extendScalars h, κ (inv c) = c := fun c => (hC c.1 c.2).choose_spec
  have hu : ∀ (c : extendScalars h) (x : X), κ x = (c : Ω) → inv c = x := fun c x hx =>
    κ.toRingHom.injective ((hinv c).trans hx.symm)
  { toFun := fun c => κ (β (inv c))
    map_one' := by
      rw [hu 1 1 (map_one κ), map_one, map_one]
    map_mul' := fun c d => by
      rw [hu (c * d) (inv c * inv d) (by rw [map_mul, hinv, hinv]; rfl), map_mul, map_mul]
    map_zero' := by
      rw [hu 0 0 (map_zero κ), map_zero, map_zero]
    map_add' := fun c d => by
      rw [hu (c + d) (inv c + inv d) (by rw [map_add, hinv, hinv]; rfl), map_add, map_add]
    commutes' := fun a => by
      have e := hinv (algebraMap A (extendScalars h) a)
      change κ (β (inv _)) = (a : Ω)
      rw [hfix _ (by rw [e]; exact a.2), e]
      rfl }

omit [IsAlgClosed Ω] [CharZero B] in
lemma autEmb_apply {K X : Type*} [Field K] [Field X] [Algebra K X] [Algebra K Ω]
    (κ : X →ₐ[K] Ω) {A C : IntermediateField B Ω} (h : A ≤ C) (hC : ∀ c ∈ C, ∃ x, κ x = c)
    (β : X ≃ₐ[K] X) (hfix : ∀ x, κ x ∈ A → κ (β x) = κ x) (x : X) (hx : κ x ∈ C) :
    autEmb κ h hC β hfix ⟨κ x, hx⟩ = κ (β x) := by
  change κ (β (hC (κ x) hx).choose) = _
  rw [κ.toRingHom.injective (hC (κ x) hx).choose_spec]

/-- **Distinct automorphisms give a lower bound for the degree** (proved): if `C = κ(X)` and
the automorphisms `β_i` of `X` (pairwise distinct) fix `κ⁻¹(A)`, then `[C : A]` is at least
their number. -/
theorem card_le_relfinrank {K X : Type*} [Field K] [Field X] [Algebra K X] [Algebra K Ω]
    (κ : X →ₐ[K] Ω) {A C : IntermediateField B Ω} (h : A ≤ C)
    [FiniteDimensional A (extendScalars h)]
    (hC : ∀ c ∈ C, ∃ x, κ x = c) (hκC : ∀ x, κ x ∈ C) {ι : Type*} [Fintype ι]
    (β : ι → (X ≃ₐ[K] X)) (hβ : Function.Injective β)
    (hfix : ∀ i x, κ x ∈ A → κ (β i x) = κ x) : Fintype.card ι ≤ relfinrank A C := by
  haveI : CharZero A := charZero_of_injective_algebraMap (algebraMap B A).injective
  have hcard : Nat.card (extendScalars h →ₐ[A] Ω) = relfinrank A C := by
    rw [relfinrank_eq_finrank_of_le h]
    exact AlgHom.natCard_of_splits _ _ _ fun _ => IsAlgClosed.splits _
  haveI : Finite (extendScalars h →ₐ[A] Ω) := by
    refine Nat.finite_of_card_ne_zero ?_
    rw [hcard, relfinrank_eq_finrank_of_le h]
    exact Module.finrank_pos.ne'
  rw [← hcard, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun i => autEmb κ h hC (β i) (hfix i)) fun i i' hii => ?_
  refine hβ (AlgEquiv.ext fun x => κ.toRingHom.injective ?_)
  have := DFunLike.congr_fun hii ⟨κ x, hκC x⟩
  rwa [autEmb_apply, autEmb_apply] at this

/-- **A quadratic element bounds the degree by `2`** (proved): if every element of `C` is
`c₀ + c₁ α` with `c_i ∈ A`, `α ∈ C` and `α² ∈ A`, then `[C : A] ≤ 2` (an `A`-embedding sends `α`
to `±α` and is determined by the image of `α`). -/
theorem relfinrank_le_two {A C : IntermediateField B Ω} (h : A ≤ C)
    [FiniteDimensional A (extendScalars h)] {α : Ω} (hα : α ∈ C) (hα2 : α ^ 2 ∈ A)
    (hgen : ∀ c ∈ C, ∃ c₀ ∈ A, ∃ c₁ ∈ A, c = c₀ + c₁ * α) : relfinrank A C ≤ 2 := by
  haveI : CharZero A := charZero_of_injective_algebraMap (algebraMap B A).injective
  have hcard : Nat.card (extendScalars h →ₐ[A] Ω) = relfinrank A C := by
    rw [relfinrank_eq_finrank_of_le h]
    exact AlgHom.natCard_of_splits _ _ _ fun _ => IsAlgClosed.splits _
  have hfixA : ∀ (e : extendScalars h →ₐ[A] Ω) (a : Ω) (ha : a ∈ A), e ⟨a, h ha⟩ = a :=
    fun e a ha => e.commutes ⟨a, ha⟩
  have hpm : ∀ e : extendScalars h →ₐ[A] Ω, e ⟨α, hα⟩ = α ∨ e ⟨α, hα⟩ = -α := fun e => by
    have hsq : e ⟨α, hα⟩ ^ 2 = α ^ 2 := by
      rw [← map_pow]
      exact hfixA e _ hα2
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  let g : (extendScalars h →ₐ[A] Ω) → Fin 2 := fun e => if e ⟨α, hα⟩ = α then 0 else 1
  have hg : Function.Injective g := by
    intro e e' hee
    have hα' : e ⟨α, hα⟩ = e' ⟨α, hα⟩ := by
      rcases hpm e with h1 | h1 <;> rcases hpm e' with h1' | h1'
      · rw [h1, h1']
      · simp only [g, h1, h1', if_true] at hee
        by_cases h0 : -α = α
        · rw [h1, h1', h0]
        · simp only [h0, if_false] at hee
          exact absurd hee (by decide)
      · simp only [g, h1, h1', if_true] at hee
        by_cases h0 : -α = α
        · rw [h1, h1', h0]
        · simp only [h0, if_false] at hee
          exact absurd hee (by decide)
      · rw [h1, h1']
    refine AlgHom.ext fun ⟨c, hc⟩ => ?_
    obtain ⟨c₀, hc₀, c₁, hc₁, rfl⟩ := hgen c hc
    have e1 : (⟨c₀ + c₁ * α, hc⟩ : extendScalars h) =
        ⟨c₀, h hc₀⟩ + ⟨c₁, h hc₁⟩ * ⟨α, hα⟩ := rfl
    rw [e1, map_add, map_add, map_mul, map_mul, hfixA e _ hc₀, hfixA e _ hc₁, hfixA e' _ hc₀,
      hfixA e' _ hc₁, hα']
  rw [← hcard]
  calc Nat.card (extendScalars h →ₐ[A] Ω) ≤ Nat.card (Fin 2) := Nat.card_le_card_of_injective g hg
    _ = 2 := by simp

end Count

/-! ### `[L_{rm} : L_m] ≤ r²` -/

section Degree

open CategoryTheory AlgebraicGeometry Belyi Belyi.P1 Belyi.Anabelian Pi1.Orbifold AffOrbicurve
  CurvesJacobian.Cusp

variable {K : Type u} [Field K] [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]

local notation "FF" => E.toAffine.FunctionField
local notation "Ω" => FFClosure (curveE E)
local notation "τ" => coordT (xN E)
local notation "Pt" => WeierstrassCurve.Affine.Point (E.toAffine.baseChange Ω)

attribute [local instance] decEqΩ

lemma algebraMap_mem_of_K₀ (A : IntermediateField (K₀ K τ) Ω) (c : K) :
    algebraMap K Ω c ∈ A := by
  have h : algebraMap K Ω c ∈ K₀ K τ := (K₀ K τ).algebraMap_mem c
  exact A.algebraMap_mem ⟨_, h⟩

/-- The `K`-embedding `f ↦ e(φ f)` of `K(E)` for an `A`-embedding `e` of `C ⊇ φ(K(E))`. -/
def liftEmb {A C : IntermediateField (K₀ K τ) Ω} (h : A ≤ C) (φ : FF →ₐ[K] Ω)
    (hφ : ∀ f, φ f ∈ C) (e : extendScalars h →ₐ[A] Ω) : FF →ₐ[K] Ω where
  toFun f := e ⟨φ f, hφ f⟩
  map_one' := by
    have : (⟨φ 1, hφ 1⟩ : extendScalars h) = 1 := Subtype.ext (map_one φ)
    rw [this, map_one]
  map_mul' f g := by
    have : (⟨φ (f * g), hφ (f * g)⟩ : extendScalars h) = ⟨φ f, hφ f⟩ * ⟨φ g, hφ g⟩ :=
      Subtype.ext (map_mul φ f g)
    rw [this, map_mul]
  map_zero' := by
    have : (⟨φ 0, hφ 0⟩ : extendScalars h) = 0 := Subtype.ext (map_zero φ)
    rw [this, map_zero]
  map_add' f g := by
    have : (⟨φ (f + g), hφ (f + g)⟩ : extendScalars h) = ⟨φ f, hφ f⟩ + ⟨φ g, hφ g⟩ :=
      Subtype.ext (map_add φ f g)
    rw [this, map_add]
  commutes' c := by
    have hA := algebraMap_mem_of_K₀ E A c
    have : (⟨φ (algebraMap K FF c), hφ _⟩ : extendScalars h) =
        algebraMap A (extendScalars h) ⟨_, hA⟩ := Subtype.ext (φ.commutes c)
    change e _ = _
    rw [this, e.commutes]
    rfl

lemma liftEmb_apply {A C : IntermediateField (K₀ K τ) Ω} (h : A ≤ C) (φ : FF →ₐ[K] Ω)
    (hφ : ∀ f, φ f ∈ C) (e : extendScalars h →ₐ[A] Ω) (f : FF) :
    liftEmb E h φ hφ e f = e ⟨φ f, hφ f⟩ := rfl

/-- `liftEmb e` agrees with `φ` where `φ` lands in `A`. -/
lemma liftEmb_of_mem {A C : IntermediateField (K₀ K τ) Ω} (h : A ≤ C) (φ : FF →ₐ[K] Ω)
    (hφ : ∀ f, φ f ∈ C) (e : extendScalars h →ₐ[A] Ω) {f : FF} (hf : φ f ∈ A) :
    liftEmb E h φ hφ e f = φ f := by
  rw [liftEmb_apply]
  have : (⟨φ f, hφ f⟩ : extendScalars h) = algebraMap A (extendScalars h) ⟨_, hf⟩ := rfl
  rw [this, e.commutes]
  rfl

lemma mulByNField_le_mul (r m : ℕ) [NeZero r] [NeZero m] [NeZero (r * m)] :
    mulByNField E m ≤ mulByNField E (r * m) := by
  rintro _ ⟨f, rfl⟩
  refine ⟨pb E r f, ?_⟩
  change mulByNEmb E (r * m) (pb E r f) = mulByNEmb E m f
  rw [← AlgHom.comp_apply, mulByNEmb_comp_pb_mul]

lemma mem_mulByNField (m : ℕ) [NeZero m] (f : FF) : mulByNEmb E m f ∈ mulByNField E m :=
  ⟨f, rfl⟩

/-- `r • P_{rm} = P_m` for the generic points `P_n = ptM E n` of the sources of `[n]`. -/
lemma nsmul_ptM_mul (r m : ℕ) [NeZero r] [NeZero m] [NeZero (r * m)] :
    r • ptM E (r * m) = ptM E m := by
  rw [ptM, ← map_nsmul, nsmul_genPt, WeierstrassCurve.Affine.Point.map_map,
    mulByNEmb_comp_pb_mul]
  rfl

instance isElliptic_baseChange_Ω : (E.baseChange Ω).IsElliptic := inferInstance

theorem card_torsion_Pt (r : ℕ) (hr : r ≠ 0) :
    Nat.card (AddSubgroup.torsionBy Pt (r : ℤ)) = r ^ 2 := by
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  exact Iut.card_torsionBy_eq_sq' (E.baseChange Ω) r hr

/-- **`[L_{rm} : L_m] ≤ r²`** (proved; see the module docstring). -/
theorem relfinrank_mulByNField_le (r m : ℕ) [NeZero r] [NeZero m] [NeZero (r * m)] :
    relfinrank (mulByNField E m) (mulByNField E (r * m)) ≤ r ^ 2 := by
  set h := mulByNField_le_mul E r m
  have hφ : ∀ f, mulByNEmb E (r * m) f ∈ mulByNField E (r * m) := mem_mulByNField E (r * m)
  haveI : CharZero (mulByNField E m) :=
    charZero_of_injective_algebraMap (algebraMap K (mulByNField E m)).injective
  -- the point attached to an embedding
  let P : (extendScalars h →ₐ[mulByNField E m] Ω) → Pt := fun e =>
    WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (liftEmb E h _ hφ e) (genPt E)
  have hcomp : ∀ e, (liftEmb E h _ hφ e).comp (pb E r) = mulByNEmb E m := fun e => by
    refine AlgHom.ext fun f => ?_
    rw [AlgHom.comp_apply]
    have hm : mulByNEmb E (r * m) (pb E r f) = mulByNEmb E m f := by
      rw [← AlgHom.comp_apply, mulByNEmb_comp_pb_mul]
    rw [liftEmb_of_mem E h _ hφ e (by rw [hm]; exact mem_mulByNField E m f), hm]
  have hP : ∀ e, r • P e = ptM E m := fun e => by
    change r • WeierstrassCurve.Affine.Point.map (W' := E.toAffine) _ _ = _
    rw [← map_nsmul, nsmul_genPt, WeierstrassCurve.Affine.Point.map_map, hcomp]
    rfl
  let g : (extendScalars h →ₐ[mulByNField E m] Ω) → AddSubgroup.torsionBy Pt (r : ℤ) :=
    fun e => ⟨P e - ptM E (r * m), by
      rw [Iut.mem_torsionBy_iff', natCast_zsmul, nsmul_sub, hP, nsmul_ptM_mul, sub_self]⟩
  have hg : Function.Injective g := by
    intro e e' hee
    have hPP : P e = P e' := by
      have := congrArg Subtype.val hee
      simpa [g] using this
    obtain ⟨h1, e1⟩ := map_genPt E (liftEmb E h _ hφ e)
    obtain ⟨h2, e2⟩ := map_genPt E (liftEmb E h _ hφ e')
    change WeierstrassCurve.Affine.Point.map (W' := E.toAffine) _ _ =
      WeierstrassCurve.Affine.Point.map (W' := E.toAffine) _ _ at hPP
    rw [e1, e2, WeierstrassCurve.Affine.Point.some.injEq] at hPP
    have hext := algHom_ext_genXY E hPP.1 hPP.2
    refine AlgHom.ext fun ⟨z, hz⟩ => ?_
    obtain ⟨f, rfl⟩ := hz
    exact DFunLike.congr_fun hext f
  have hfin : Finite (AddSubgroup.torsionBy Pt (r : ℤ)) :=
    Nat.finite_of_card_ne_zero (by
      rw [card_torsion_Pt E r (NeZero.ne r)]; exact pow_ne_zero _ (NeZero.ne r))
  haveI : FiniteDimensional (mulByNField E m) (extendScalars h) :=
    finiteDimensional_extendScalars h
  rw [relfinrank_eq_finrank_of_le h,
    ← AlgHom.natCard_of_splits _ _ Ω fun _ => IsAlgClosed.splits _,
    ← card_torsion_Pt E r (NeZero.ne r)]
  exact Nat.card_le_card_of_injective g hg

lemma mulByNField_congr {a b : ℕ} [NeZero a] [NeZero b] (hab : a = b) :
    mulByNField E a = mulByNField E b := by
  subst hab
  rfl

/-- `L_1 = L_X`. -/
lemma mulByNField_one : mulByNField E 1 = (hemiData E).L := by
  refine le_antisymm ?_ (hemiL_le_mulByNField E 1)
  rintro _ ⟨f, rfl⟩
  have h : mulByNEmb E 1 = embE E := by
    rw [← mulByNEmb_comp_pb E 1, pb_one, AlgHom.comp_id]
  change mulByNEmb E 1 f ∈ _
  rw [h]
  exact (mem_hemiL_iff E _).mpr ⟨f, rfl⟩

/-- **`[L_m : L_X] ≤ m²`** (proved; `relfinrank_mulByNField_le` with `L_1 = L_X`). -/
theorem relfinrank_hemiL_mulByNField_le (m : ℕ) [NeZero m] :
    relfinrank (hemiData E).L (mulByNField E m) ≤ m ^ 2 := by
  have h := relfinrank_mulByNField_le E m 1
  rwa [mulByNField_one, mulByNField_congr E (mul_one m)] at h

end Degree

end Iut.EtaleTheta.LineDegree

-- the statements above are slow for Lean's premise-selection indexes; see
-- `Iut/Util/SkipPremiseIndex.lean`
skip_premise_index
