/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import TemperedFundamentalGroups.FibreFunctor.GaloisLimit

/-!
# Isomorphisms between two fibre functors from a countable chain (change of base point)

Let `Φ, Φ' : C ⥤ Type w` be two functors with the same class `𝒢` of Galois objects (in tfg's
tempered category: the tempered fibre functors at two base points `V`, `V'`). This file builds a
natural isomorphism `Φ ≅ Φ'`, and hence `FibreAut Φ ≃ₜ* FibreAut Φ'`, from formal inputs:

* **cross-rigidity** `IsRigidTo Φ Φ' 𝒢`: two morphisms out of an object of `𝒢` which agree at one
  element of the `Φ`-fibre induce the same map of `Φ'`-fibres (for `Φ' = Φ` this is (rig));
* a compatible family `γ_{(G, g)} ∈ Φ' G` over the pointed Galois objects of `Φ`
  (`IsCompatibleTo`) defines `extendTo γ : Φ ⟶ Φ'`, natural (`extendTo_naturality`) and
  bijective when `Φ'` has (gal) and (dom), cross-rigidity holds in both directions and the
  `Φ`-fibres of objects of `𝒢` are nonempty (`extendTo_bijective`): **`natIsoOfCompatible`**;
* **`exists_compatibleTo`**: such a family exists if some sequence of pointed Galois objects of
  `Φ` dominates all of them (the countability hypothesis `hctbl` of tfg's
  `temperedPi1_hasONSChainO`), morphisms between objects of `𝒢` are surjective on `Φ'`-fibres,
  and the `Φ'`-fibres of objects of `𝒢` are nonempty. The family is built along a chain
  `t₀ ⟵ t₁ ⟵ ⋯` of pointed Galois objects dominating the sequence, lifting a point of
  `Φ' t₀` step by step;
* **`exists_natIso`**, and `FibreIso.conjEquiv η : FibreAut Φ ≃ₜ* FibreAut Φ'`
  (conjugation by `η`, `FibreAut.restrict` along the identity functor);
* `FibreIso.restrict_conjEquiv`: for a functor `G : C' ⥤ C` with `G ⋙ Φ ≅ F` and `G ⋙ Φ' ≅ F`,
  the two restrictions differ by an inner automorphism of `FibreAut F` (the comparison of the
  tempered with the étale fundamental group at the two base points).

The construction uses countability in an essential way: a compatible family is an element of an
inverse limit of (infinite) sets, and is produced here along a sequence.
-/

universe u v w u' v'

open CategoryTheory Pi1.Orbifold TemperedFundamentalGroups.GaloisLimit

namespace Iut

namespace Multiradial

namespace PrimeStrip

namespace GaloisLimit

variable {C : Type u} [Category.{v} C] {Φ Φ' : C ⥤ Type w} {𝒢 : ObjectProperty C}

variable (Φ Φ' 𝒢) in
/-- **Cross-rigidity**: morphisms out of an object of `𝒢` agreeing at one element of the
`Φ`-fibre induce the same map of `Φ'`-fibres. -/
def IsRigidTo : Prop :=
  ∀ G, 𝒢 G → ∀ {X : C} (f f' : G ⟶ X) (g : Φ.obj G), Φ.map f g = Φ.map f' g →
    Φ'.map f = Φ'.map f'

/-- A family `γ_{(G,g)} ∈ Φ' G` over the pointed Galois objects of `Φ`, compatible with the
morphisms of `C` which are pointed for `Φ`. -/
def IsCompatibleTo (γ : ∀ p : PtGal Φ 𝒢, Φ'.obj p.G) : Prop :=
  ∀ (p q : PtGal Φ 𝒢) (f : p.G ⟶ q.G), Φ.map f p.g = q.g → Φ'.map f (γ p) = γ q

section Extend

variable (hdom : IsDominating Φ 𝒢)

/-- The extension of a family over pointed Galois objects of `Φ` to a map `Φ X → Φ' X`. -/
noncomputable def extendTo (γ : ∀ p : PtGal Φ 𝒢, Φ'.obj p.G) (X : C) (x : Φ.obj X) :
    Φ'.obj X :=
  Φ'.map (chooseHom hdom X x) (γ (choosePt hdom X x))

variable (hrig : IsRigidTo Φ Φ' 𝒢) {γ : ∀ p : PtGal Φ 𝒢, Φ'.obj p.G}
  (hγ : IsCompatibleTo γ)
include hdom hrig hγ

lemma mapTo_eq_map {X : C} {p q : PtGal Φ 𝒢} (f : p.G ⟶ X) (f' : q.G ⟶ X)
    (h : Φ.map f p.g = Φ.map f' q.g) : Φ'.map f (γ p) = Φ'.map f' (γ q) := by
  obtain ⟨r, a, a', ha, ha'⟩ := dom₂ hdom p.G p.g q.G q.g
  have he : Φ'.map (a ≫ f) = Φ'.map (a' ≫ f') := hrig _ r.mem _ _ r.g (by
    rw [Functor.map_comp_apply, Functor.map_comp_apply, ha, ha', h])
  rw [← hγ r p a ha, ← hγ r q a' ha', ← Functor.map_comp_apply, ← Functor.map_comp_apply, he]

lemma extendTo_eq {X : C} {x : Φ.obj X} (p : PtGal Φ 𝒢) (f : p.G ⟶ X)
    (hf : Φ.map f p.g = x) : extendTo hdom γ X x = Φ'.map f (γ p) :=
  mapTo_eq_map hdom hrig hγ _ _ ((map_chooseHom hdom X x).trans hf.symm)

lemma extendTo_naturality {X Y : C} (u : X ⟶ Y) (x : Φ.obj X) :
    extendTo hdom γ Y (Φ.map u x) = Φ'.map u (extendTo hdom γ X x) := by
  rw [extendTo_eq hdom hrig hγ (choosePt hdom X x) (chooseHom hdom X x ≫ u)
    (by rw [Functor.map_comp_apply, map_chooseHom]), Functor.map_comp_apply]
  rfl

lemma extendTo_bijective (hgal' : IsGaloisClass Φ' 𝒢) (hdom' : IsDominating Φ' 𝒢)
    (hrig' : IsRigidTo Φ' Φ 𝒢) (hne : ∀ G, 𝒢 G → Nonempty (Φ.obj G)) (X : C) :
    Function.Bijective (extendTo hdom γ X) := by
  refine ⟨fun x x' hx => ?_, fun y => ?_⟩
  · obtain ⟨r, f, f', hf, hf'⟩ := dom₂ hdom X x X x'
    rw [extendTo_eq hdom hrig hγ r f hf, extendTo_eq hdom hrig hγ r f' hf'] at hx
    rw [← hf, ← hf', hrig' _ r.mem f f' _ hx]
  · obtain ⟨p', f, hf⟩ := dom₁ hdom' X y
    obtain ⟨g⟩ := hne p'.G p'.mem
    let p : PtGal Φ 𝒢 := ⟨p'.G, p'.mem, g⟩
    obtain ⟨σ, hσ⟩ := hgal' _ p'.mem (γ p) p'.g
    refine ⟨Φ.map (σ.hom ≫ f) g, ?_⟩
    rw [extendTo_eq hdom hrig hγ p (σ.hom ≫ f) rfl, Functor.map_comp_apply, hσ, hf]

/-- **The natural isomorphism `Φ ≅ Φ'` of a compatible family.** -/
noncomputable def natIsoOfCompatible (hgal' : IsGaloisClass Φ' 𝒢) (hdom' : IsDominating Φ' 𝒢)
    (hrig' : IsRigidTo Φ' Φ 𝒢) (hne : ∀ G, 𝒢 G → Nonempty (Φ.obj G)) : Φ ≅ Φ' :=
  NatIso.ofComponents
    (fun X => (Equiv.ofBijective _
      (extendTo_bijective hdom hrig hγ hgal' hdom' hrig' hne X)).toIso)
    fun {X Y} u => by
      ext x
      exact extendTo_naturality hdom hrig hγ u x

end Extend

/-! ### A compatible family along a chain -/

section Chain

variable (hdom : IsDominating Φ 𝒢)
  (hsurj : ∀ G H, 𝒢 G → 𝒢 H → ∀ f : G ⟶ H, Function.Surjective (Φ'.map f))

variable (Φ Φ' 𝒢) in
/-- A pointed Galois object of `Φ` with a point of its `Φ'`-fibre. -/
abbrev Pt₂ : Type _ := Σ p : PtGal Φ 𝒢, Φ'.obj p.G

include hdom hsurj in
lemma exists_step (x : Pt₂ Φ Φ' 𝒢) (q : PtGal Φ 𝒢) :
    ∃ y : Pt₂ Φ Φ' 𝒢, (∃ a : y.1.G ⟶ x.1.G, Φ.map a y.1.g = x.1.g ∧ Φ'.map a y.2 = x.2) ∧
      ∃ b : y.1.G ⟶ q.G, Φ.map b y.1.g = q.g := by
  obtain ⟨r, a, b, ha, hb⟩ := dom₂ hdom x.1.G x.1.g q.G q.g
  obtain ⟨y, hy⟩ := hsurj _ _ r.mem x.1.mem a x.2
  exact ⟨⟨r, y⟩, ⟨a, ha, hy⟩, b, hb⟩

/-- One step of the chain: a pointed Galois object over `x` and `q`, with a lift of the
`Φ'`-point of `x`. -/
noncomputable def step (x : Pt₂ Φ Φ' 𝒢) (q : PtGal Φ 𝒢) : Pt₂ Φ Φ' 𝒢 :=
  (exists_step hdom hsurj x q).choose

lemma step_spec (x : Pt₂ Φ Φ' 𝒢) (q : PtGal Φ 𝒢) :
    (∃ a : (step hdom hsurj x q).1.G ⟶ x.1.G, Φ.map a (step hdom hsurj x q).1.g = x.1.g ∧
      Φ'.map a (step hdom hsurj x q).2 = x.2) ∧
      ∃ b : (step hdom hsurj x q).1.G ⟶ q.G, Φ.map b (step hdom hsurj x q).1.g = q.g :=
  (exists_step hdom hsurj x q).choose_spec

variable (s : ℕ → PtGal Φ 𝒢) (y₀ : Φ'.obj (s 0).G)

/-- **The chain** `t₀ ⟵ t₁ ⟵ ⋯` starting at the point `y₀` of `Φ' (s 0)`: `t (n + 1)`
dominates `t n` and `s (n + 1)`. -/
noncomputable def chain : ℕ → Pt₂ Φ Φ' 𝒢
  | 0 => ⟨s 0, y₀⟩
  | n + 1 => step hdom hsurj (chain n) (s (n + 1))

lemma chain_le {m n : ℕ} (h : m ≤ n) :
    ∃ a : (chain hdom hsurj s y₀ n).1.G ⟶ (chain hdom hsurj s y₀ m).1.G,
      Φ.map a (chain hdom hsurj s y₀ n).1.g = (chain hdom hsurj s y₀ m).1.g ∧
      Φ'.map a (chain hdom hsurj s y₀ n).2 = (chain hdom hsurj s y₀ m).2 := by
  induction n, h using Nat.le_induction with
  | base => exact ⟨𝟙 _, Functor.map_id_apply _ _ _, Functor.map_id_apply _ _ _⟩
  | succ n _ ih =>
    obtain ⟨a, ha, ha'⟩ := ih
    obtain ⟨b, hb, hb'⟩ := (step_spec hdom hsurj (chain hdom hsurj s y₀ n) (s (n + 1))).1
    refine ⟨b ≫ a, ?_, ?_⟩
    · change Φ.map (b ≫ a) (step hdom hsurj (chain hdom hsurj s y₀ n) (s (n + 1))).1.g = _
      rw [Functor.map_comp_apply, hb, ha]
    · change Φ'.map (b ≫ a) (step hdom hsurj (chain hdom hsurj s y₀ n) (s (n + 1))).2 = _
      rw [Functor.map_comp_apply, hb', ha']

lemma chain_dom (n : ℕ) :
    ∃ b : (chain hdom hsurj s y₀ n).1.G ⟶ (s n).G,
      Φ.map b (chain hdom hsurj s y₀ n).1.g = (s n).g := by
  cases n with
  | zero => exact ⟨𝟙 _, Functor.map_id_apply _ _ _⟩
  | succ n => exact (step_spec hdom hsurj (chain hdom hsurj s y₀ n) (s (n + 1))).2

variable (hs : ∀ q, ∃ n, Nonempty (s n ⟶ q))
include hs

lemma exists_chain_hom (p : PtGal Φ 𝒢) :
    ∃ n, ∃ f : (chain hdom hsurj s y₀ n).1.G ⟶ p.G,
      Φ.map f (chain hdom hsurj s y₀ n).1.g = p.g := by
  obtain ⟨n, ⟨φ⟩⟩ := hs p
  obtain ⟨⟨f, hf⟩, hφ⟩ := φ.2
  obtain ⟨b, hb⟩ := chain_dom hdom hsurj s y₀ n
  refine ⟨n, b ≫ f, ?_⟩
  rw [Functor.map_comp_apply, hb]
  exact (congrFun hf (s n).g).trans hφ

/-- The family along the chain: `γ_p = Φ' f (t n)` for a pointed `f : t n ⟶ p`. -/
noncomputable def chainFamily (p : PtGal Φ 𝒢) : Φ'.obj p.G :=
  Φ'.map (exists_chain_hom hdom hsurj s y₀ hs p).choose_spec.choose
    (chain hdom hsurj s y₀ (exists_chain_hom hdom hsurj s y₀ hs p).choose).2

variable (hrig : IsRigidTo Φ Φ' 𝒢)
include hrig

lemma chainFamily_eq (p : PtGal Φ 𝒢) (n : ℕ) (f : (chain hdom hsurj s y₀ n).1.G ⟶ p.G)
    (hf : Φ.map f (chain hdom hsurj s y₀ n).1.g = p.g) :
    chainFamily hdom hsurj s y₀ hs p = Φ'.map f (chain hdom hsurj s y₀ n).2 := by
  set m := (exists_chain_hom hdom hsurj s y₀ hs p).choose
  set f₀ := (exists_chain_hom hdom hsurj s y₀ hs p).choose_spec.choose
  have hf₀ : Φ.map f₀ (chain hdom hsurj s y₀ m).1.g = p.g :=
    (exists_chain_hom hdom hsurj s y₀ hs p).choose_spec.choose_spec
  change Φ'.map f₀ (chain hdom hsurj s y₀ m).2 = _
  obtain ⟨a, ha, ha'⟩ := chain_le hdom hsurj s y₀ (le_max_left m n)
  obtain ⟨a', ha₂, ha₂'⟩ := chain_le hdom hsurj s y₀ (le_max_right m n)
  have he : Φ'.map (a ≫ f₀) = Φ'.map (a' ≫ f) :=
    hrig _ (chain hdom hsurj s y₀ (max m n)).1.mem _ _ (chain hdom hsurj s y₀ (max m n)).1.g (by
      rw [Functor.map_comp_apply, Functor.map_comp_apply, ha, ha₂, hf₀, hf])
  rw [← ha', ← ha₂', ← Functor.map_comp_apply, ← Functor.map_comp_apply, he]

lemma isCompatibleTo_chainFamily : IsCompatibleTo (chainFamily hdom hsurj s y₀ hs) := by
  intro p q f hf
  obtain ⟨n, f₀, hf₀⟩ := exists_chain_hom hdom hsurj s y₀ hs p
  rw [chainFamily_eq hdom hsurj s y₀ hs hrig p n f₀ hf₀,
    chainFamily_eq hdom hsurj s y₀ hs hrig q n (f₀ ≫ f)
      (by rw [Functor.map_comp_apply, hf₀, hf]), Functor.map_comp_apply]

end Chain

/-- **A compatible family from a dominating sequence.** If a sequence of pointed Galois objects
of `Φ` dominates all of them, morphisms between objects of `𝒢` are surjective on `Φ'`-fibres
and these fibres are nonempty, then a compatible family over the pointed Galois objects of `Φ`
with values in `Φ'` exists. -/
theorem exists_compatibleTo (hdom : IsDominating Φ 𝒢) (hrig : IsRigidTo Φ Φ' 𝒢)
    (hsurj : ∀ G H, 𝒢 G → 𝒢 H → ∀ f : G ⟶ H, Function.Surjective (Φ'.map f))
    (hne' : ∀ G, 𝒢 G → Nonempty (Φ'.obj G))
    (hctbl : ∃ s : ℕ → PtGal Φ 𝒢, ∀ q, ∃ n, Nonempty (s n ⟶ q)) :
    ∃ γ : ∀ p : PtGal Φ 𝒢, Φ'.obj p.G, IsCompatibleTo γ := by
  obtain ⟨s, hs⟩ := hctbl
  exact ⟨_, isCompatibleTo_chainFamily hdom hsurj s (hne' (s 0).G (s 0).mem).some hs hrig⟩

/-- **Change of fibre functor.** Two functors with the same class of Galois objects satisfying
(gal) and (dom), with cross-rigidity in both directions, nonempty fibres on `𝒢`, surjective
`Φ'`-fibre maps between objects of `𝒢`, and a sequence of pointed Galois objects of `Φ`
dominating all of them, are isomorphic. -/
theorem exists_natIso (hdom : IsDominating Φ 𝒢) (hgal' : IsGaloisClass Φ' 𝒢)
    (hdom' : IsDominating Φ' 𝒢) (hrig : IsRigidTo Φ Φ' 𝒢) (hrig' : IsRigidTo Φ' Φ 𝒢)
    (hne : ∀ G, 𝒢 G → Nonempty (Φ.obj G)) (hne' : ∀ G, 𝒢 G → Nonempty (Φ'.obj G))
    (hsurj : ∀ G H, 𝒢 G → 𝒢 H → ∀ f : G ⟶ H, Function.Surjective (Φ'.map f))
    (hctbl : ∃ s : ℕ → PtGal Φ 𝒢, ∀ q, ∃ n, Nonempty (s n ⟶ q)) : Nonempty (Φ ≅ Φ') := by
  obtain ⟨γ, hγ⟩ := exists_compatibleTo hdom hrig hsurj hne' hctbl
  exact ⟨natIsoOfCompatible hdom hrig hγ hgal' hdom' hrig' hne⟩

/-- **A compatible family taking a prescribed value at one pointed Galois object.** As
`exists_compatibleTo`, with the chain started at `p` and at the point `y` of `Φ' p.G` (the
dominating sequence is `p, s 0, s 1, …`). -/
theorem exists_compatibleTo_eq (hdom : IsDominating Φ 𝒢) (hrig : IsRigidTo Φ Φ' 𝒢)
    (hsurj : ∀ G H, 𝒢 G → 𝒢 H → ∀ f : G ⟶ H, Function.Surjective (Φ'.map f))
    (hctbl : ∃ s : ℕ → PtGal Φ 𝒢, ∀ q, ∃ n, Nonempty (s n ⟶ q))
    (p : PtGal Φ 𝒢) (y : Φ'.obj p.G) :
    ∃ γ : ∀ p : PtGal Φ 𝒢, Φ'.obj p.G, IsCompatibleTo γ ∧ γ p = y := by
  obtain ⟨s, hs⟩ := hctbl
  let s' : ℕ → PtGal Φ 𝒢 := fun n => Nat.casesOn n p s
  have hs' : ∀ q, ∃ n, Nonempty (s' n ⟶ q) := fun q =>
    (hs q).elim fun n h => ⟨n + 1, h⟩
  refine ⟨_, isCompatibleTo_chainFamily hdom hsurj s' y hs' hrig, ?_⟩
  exact (chainFamily_eq hdom hsurj s' y hs' hrig p 0 (𝟙 _) (Functor.map_id_apply _ _ _)).trans
    (Functor.map_id_apply _ _ _)

/-- **Transitivity of `Aut Φ` on the fibres of the Galois objects** (proved; formal). If `Φ` has
(gal), (dom), (rig) for `𝒢`, nonempty fibres on `𝒢`, surjective fibre maps between objects of
`𝒢`, and a sequence of pointed Galois objects dominating all of them, then for every pointed
Galois object `(G, g)` and every `y ∈ Φ G` some automorphism `α` of `Φ` has `α_G(g) = y`. The
automorphism is `natIsoOfCompatible` (with `Φ' = Φ`) of the family of
`exists_compatibleTo_eq`. -/
theorem exists_fibreAut_app_eq (hgal : IsGaloisClass Φ 𝒢) (hdom : IsDominating Φ 𝒢)
    (hrig : IsRigid Φ 𝒢) (hne : ∀ G, 𝒢 G → Nonempty (Φ.obj G))
    (hsurj : ∀ G H, 𝒢 G → 𝒢 H → ∀ f : G ⟶ H, Function.Surjective (Φ.map f))
    (hctbl : ∃ s : ℕ → PtGal Φ 𝒢, ∀ q, ∃ n, Nonempty (s n ⟶ q))
    (p : PtGal Φ 𝒢) (y : Φ.obj p.G) : ∃ α : FibreAut Φ, α.app p.G p.g = y := by
  obtain ⟨γ, hγ, hγp⟩ := exists_compatibleTo_eq hdom hrig hsurj hctbl p y
  refine ⟨natIsoOfCompatible hdom hrig hγ hgal hdom hrig hne, ?_⟩
  change extendTo hdom γ p.G p.g = y
  rw [extendTo_eq hdom hrig hγ p (𝟙 _) (Functor.map_id_apply _ _ _), Functor.map_id_apply, hγp]

end GaloisLimit

/-! ### Conjugation by a natural isomorphism -/

namespace FibreIso

variable {C : Type u} [Category.{v} C] {Φ Φ' : C ⥤ Type w}

/-- **Conjugation by a natural isomorphism** `η : Φ ≅ Φ'`, as an isomorphism of topological
groups `FibreAut Φ ≃ₜ* FibreAut Φ'` (`FibreAut.restrict` along the identity functor). -/
noncomputable def conjEquiv (η : Φ ≅ Φ') : FibreAut Φ ≃ₜ* FibreAut Φ' where
  toFun := Pi1.Orbifold.FibreAut.restrict (𝟭 C) (Φ.leftUnitor ≪≫ η)
  invFun := Pi1.Orbifold.FibreAut.restrict (𝟭 C) (Φ'.leftUnitor ≪≫ η.symm)
  left_inv σ := by
    ext c x
    change η.inv.app c (η.hom.app c (σ.app c (η.inv.app c (η.hom.app c x)))) = σ.app c x
    rw [Iso.hom_inv_id_app_apply, Iso.hom_inv_id_app_apply]
  right_inv σ := by
    ext c x
    change η.hom.app c (η.inv.app c (σ.app c (η.hom.app c (η.inv.app c x)))) = σ.app c x
    rw [Iso.inv_hom_id_app_apply, Iso.inv_hom_id_app_apply]
  map_mul' := map_mul (Pi1.Orbifold.FibreAut.restrict (𝟭 C) (Φ.leftUnitor ≪≫ η))
  continuous_toFun := Pi1.Orbifold.FibreAut.continuous_restrict _ _
  continuous_invFun := Pi1.Orbifold.FibreAut.continuous_restrict _ _

lemma conjEquiv_app (η : Φ ≅ Φ') (σ : FibreAut Φ) (c : C) (x : Φ'.obj c) :
    (conjEquiv η σ).app c x = η.hom.app c (σ.app c (η.inv.app c x)) :=
  rfl

variable {C' : Type u'} [Category.{v'} C'] {F : C' ⥤ Type w} (G : C' ⥤ C)

/-- The automorphism `e'⁻¹ ∘ η ∘ e` of `F` attached to `G ⋙ Φ ≅ F`, `G ⋙ Φ' ≅ F` and
`η : Φ ≅ Φ'`. -/
def transport (e : G ⋙ Φ ≅ F) (e' : G ⋙ Φ' ≅ F) (η : Φ ≅ Φ') : FibreAut F :=
  e.symm ≪≫ Functor.isoWhiskerLeft G η ≪≫ e'

/-- **Restriction after conjugation is conjugate to restriction**: for `G : C' ⥤ C` with
`G ⋙ Φ ≅ F` and `G ⋙ Φ' ≅ F`, restricting `conjEquiv η σ` along `G` is the conjugate of the
restriction of `σ` by `transport G e e' η`. -/
lemma restrict_conjEquiv (e : G ⋙ Φ ≅ F) (e' : G ⋙ Φ' ≅ F) (η : Φ ≅ Φ') (σ : FibreAut Φ) :
    Pi1.Orbifold.FibreAut.restrict G e' (conjEquiv η σ) =
      transport G e e' η * Pi1.Orbifold.FibreAut.restrict G e σ * (transport G e e' η)⁻¹ := by
  ext c x
  change e'.hom.app c (η.hom.app (G.obj c) (σ.app (G.obj c) (η.inv.app (G.obj c)
      (e'.inv.app c x)))) =
    e'.hom.app c (η.hom.app (G.obj c) (e.inv.app c (e.hom.app c (σ.app (G.obj c)
      (e.inv.app c (e.hom.app c (η.inv.app (G.obj c) (e'.inv.app c x))))))))
  rw [Iso.hom_inv_id_app_apply, Iso.hom_inv_id_app_apply]

end FibreIso

end PrimeStrip

end Multiradial

end Iut
