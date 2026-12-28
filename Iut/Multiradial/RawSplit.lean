/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.LogLink.Split
import Iut.Multiradial.PsiLGP
import Iut.Multiradial.Raw

/-!
# (b) of IUT III, Theorem 3.11 (i): the splitting monoids `Ψ⊥` inside the packets (MR30 WP-RAW3)

IUT III, Theorem 3.11 (i)(b): "for `V^bad ∋ v`, the splitting monoid `Ψ⊥_LGP(n,◦HT^{D-Θ±ellNF})_v`
of Proposition 3.5, (ii), (c) […], which we regard — via the natural poly-isomorphisms
`I^ℚ(S±_{j+1,j}; n,◦D⊢_v) ⥲ I^ℚ(S±_{j+1,j} F⊢×μ(n,◦D≻)_v) ⥲ I^ℚ(S±_{j+1,j} F(n,◦D≻)_v)` for
`j ∈ F*_l` […] — as a subset of `∏_{j ∈ F*_l} I^ℚ(S±_{j+1,j}; n,◦D⊢_v)` equipped with a(n)
[multiplicative] action on `∏_{j ∈ F*_l} I^ℚ(S±_{j+1,j}; n,◦D⊢_v)`" (`references/iut3.txt`).
IUT III, Proposition 3.5 (ii)(c): `Ψ⊥ ⊆ Ψ` is the submonoid corresponding to the splitting up to
torsion, and "the subgroup of units of `Ψ⊥` consists of the `2l`-torsion subgroup of `Ψ`".
IUT III, Proposition 3.1 (ii): `log(A,α F_v) = log(α F_v) ⊗ ⨂_{β ∈ A∖{α}} log(β F_{v_ℚ})`, and
"by forming the tensor product with `1`'s in the factors labeled by `β ∈ A ∖ {α}`, one obtains a
natural injective homomorphism of ind-topological rings `log(α F_v) ↪ log(A,α F_v)`".

## What is constructed

* `Raw.perpAt D v = μ_{2l} · (q_v^{j²})_j^ℕ ⊆ ∏_{j=1}^{l*} K_v` (`LogLink.perpMonoid (2l)` of
  `ThetaLink.gaussGen D v`, the values `q_v^{j²}` of P16's `lgpValue`), at every `v ∈ V^non`; at
  `v ∈ V^bad` this is the splitting monoid of Proposition 3.5 (ii)(c) **on the field side**:
  its generator is computed from the Tate parameter of `D` (`D.qroot`, a chosen root
  `q_v = D.qroot v` with `q_v^{2l} = q`), not obtained through the Kummer theory of the
  étale-like theta monoids of `Π_v`.
* `Raw.modelSplitEmb j p t w y = 1 ⊗ ⋯ ⊗ (y at w, 0 elsewhere) ⊗ ⋯ ⊗ 1` (the summand `w` of the
  factor `t` of `⊗_{t' ≤ j} ⊕_{w' ∣ p} K_{w'}`, tensored with `1`'s; Prop. 3.1 (ii)).
* **`Raw.splitPosF` / `Raw.splitPosRun`**: for every prime `p`, the set of families
  `(s_{j,t})_{1 ≤ j ≤ l*, t ≤ j}` of elements of the packets `I^ℚ(P_j)_p` of the form
  `s_{j,t} = [(e_j, 1 ⊗ ⋯ ⊗ x_j|_w ⊗ ⋯ ⊗ 1)]` (factor `t`), for some bad place `w ∣ p`, some
  `x = (x_j)_j ∈ (K_w^×)^{F*_l}` whose Kummer classes form an element of the étale-like
  `Ψ⊥_LGP(w) = PsiLGP.psiLGP w ⊆ ∏_j H¹(G_w, Ẑ(1))` (since WP-PSI; WP-RAW3 used `x ∈ Ψ⊥(w)`
  directly) and some identifications `e_j` of the capsules — the positions of
  `Ψ⊥_LGP` in the packets, read through the inverse Kummer isomorphism and **through all
  identifications** (union, as for the positions of `M^⊛_MOD` in `Raw.modPosRun`).
  **`splitPosRun_eq_perpAt`** (proved, from the injectivity of the Kummer map of `K_w`): the
  families `x` are exactly the elements of `Ψ⊥(w)`, so the set is the one of WP-RAW3.
  Naturality (`splitPosF_map_run`) is proved from the behaviour of `modelSplitEmb` under
  relabelling (`reindex_modelSplitEmb`); the independence of the identifications holds
  **by construction** (the datum is the union over all of them).
* `splitAct`, `splitPosF_map_smul`: the (Ind2)-group acts on these families through its action
  on the packets (`LogShell.ismPacket`), and the transport is equivariant
  (`TensorPacket.map_ismPacket`).

**Inputs.** `splitPosRun D P` depends on `P` only through the constituents `P_{j,t,w}` (`w ∣ p`)
of the capsules `j ≥ 1` and their identifications with `B(G_w)⁰`; the monoid itself depends on
`D` only through `K_w ⊆ \bar{ℚ}_p` (Kummer theory), `D.qroot` at the bad places and `l`.

## Deviations and what is missing (honest scope)

* **`Ψ⊥_LGP` is the Kummer image of the field-side monoid.** The paper's monoid is constructed
  from the vertically coric `D-Θ±ellNF`-Hodge theater (Prop. 3.5 (i), via the Kummer isomorphisms
  of IUT II, Cor. 4.6 (iii)), i.e. from the theta class of `Π_v` evaluated along the evaluation
  sections. Since WP-PSI the datum is defined from the étale-like `PsiLGP.psiLGP` (Kummer classes
  in `H¹(G_v, Ẑ(1))`), but its Gaussian element is **defined** as the Kummer class of the
  field-side values `q_v^{j²}` (`D.qroot`), not computed from the theta class: the gaps (base
  points, evaluation sections, the `l`-th root, coefficients) are listed precisely in
  `Multiradial/PsiLGP.lean`. In particular the datum is the same set as WP-RAW3's
  (`splitPosRun_eq_perpAt`).
* **Labels.** The paper places the `j`-component in the factor labelled `j` of the capsule
  `S_{j+1}`.
  Isomorphisms of processions permute the labels of a capsule, so the family is recorded at every
  label `t ≤ j` (as for (c)).
* **No multiplicative action** on `∏_j I^ℚ(S_{j+1,j})` is constructed: the action of `Aut(G_v)` on
  `K_v` through the Kummer identification (`kvAct`) is not multiplicative, so multiplication by an
  element of `Ψ⊥` read through one identification depends on it (a poly-action); this is not
  formalised.
* The datum is defined at all `w ∈ V^non` with `IsBadK`; at the other places `q_v = 1` and the
  monoid would be `μ_{2l}` (not used).
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.Multiradial.LogShell Iut.LocalConstruct
open scoped Pointwise TensorProduct

namespace Raw

variable (D : InitialThetaData.{0})

/-- **The field-side splitting monoid `Ψ⊥ = μ_{2l} · (q_v^{j²})_j^ℕ ⊆ ∏_{j=1}^{l*} K_v`** at a place
`v ∈ V^non` (IUT III, Proposition 3.5 (ii)(c); IUT II, Definition 2.4 (i)); the generator is
`ThetaLink.gaussGen D v` (`q_v^{j²}`, `j = 1, …, l*`, label `j` at the index `j - 1`). -/
noncomputable def perpAt (v : Vnon D) : Submonoid (Fin (Iut.Wall.nC D) → Kv D v) :=
  Iut.LogLink.perpMonoid (2 * D.ℓ) (Iut.ThetaLink.gaussGen D (D.V.sectFin v))

/-- The capsules `j ≥ 1` (the labels `j ∈ F*_l` of Theorem 3.11 (i)(b)). -/
abbrev PosCapsule : Type := {j : Fin (lstar D + 1) // 0 < j.1}

variable {D}

/-- The index of the component of `∏_{j=1}^{l*}` belonging to the capsule `j ≥ 1`. -/
noncomputable def splitIdx (j : PosCapsule D) : Fin (Iut.Wall.nC D) :=
  ⟨j.1.1 - 1, by
    have h := j.1.2
    have h0 := j.2
    unfold lstar at h
    unfold Iut.Wall.nC
    omega⟩

open scoped Classical in
/-- **The model embedding of the summand `w` of the factor `t`**:
`y ↦ 1 ⊗ ⋯ ⊗ (y at w, 0 elsewhere) ⊗ ⋯ ⊗ 1` (IUT III, Proposition 3.1 (ii): tensor product with
`1`'s in the other factors). -/
noncomputable def modelSplitEmb (j : ℕ) (p : Nat.Primes) (t : Fin (j + 1)) (w : Vp D p)
    (y : Kv D w.1) :
    ⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1) :=
  PiTensorProduct.tprod ℚ_[p] fun u => if u = t then Pi.single w (factorMk p (placeOf w.1) y)
    else 1

theorem reindex_modelSplitEmb (j : ℕ) (p : Nat.Primes) (π : Fin (j + 1) ≃ Fin (j + 1))
    (t : Fin (j + 1)) (w : Vp D p) (y : Kv D w.1) :
    PiTensorProduct.reindex ℚ_[p] (fun _ => ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) π
      (modelSplitEmb j p t w y) = modelSplitEmb j p (π t) w y := by
  rw [modelSplitEmb, PiTensorProduct.reindex_tprod, modelSplitEmb]
  congr 1
  funext u
  simp only [Equiv.symm_apply_eq]

variable (D)

/-- **(b), families of positions in the packets**: `P ↦ ∏_p Set (∏_{j ≥ 1, t ≤ j} I^ℚ(P_j)_p)`,
transported by `(f_* s)_{j,t} = f_*(s_{j, π_f⁻¹ t})`. -/
noncomputable def splitPosF : Input D ⥤ Type where
  obj P := ∀ p : Nat.Primes, Set (∀ j : PosCapsule D, Fin (j.1 + 1) → TensorPacket P j.1 p)
  map f := TypeCat.ofHom fun S p =>
    (fun s j t => TensorPacket.map f j.1 p (s j ((Procession.Hom.perm f j.1).symm t))) '' S p
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro S
    funext p
    change (fun s j t => TensorPacket.map (𝟙 P) j.1 p
      (s j ((Procession.Hom.perm (𝟙 P) j.1).symm t))) '' S p = S p
    have h : (fun (s : ∀ j : PosCapsule D, Fin (j.1 + 1) → TensorPacket P j.1 p) j t =>
        TensorPacket.map (𝟙 P) j.1 p (s j ((Procession.Hom.perm (𝟙 P) j.1).symm t))) = id := by
      funext s j t
      rw [TensorPacket.map_id_apply]
      rfl
    rw [h, Set.image_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro S
    funext p
    change (fun s j t => TensorPacket.map (f ≫ g) j.1 p
        (s j ((Procession.Hom.perm (f ≫ g) j.1).symm t))) '' S p =
      (fun s j t => TensorPacket.map g j.1 p (s j ((Procession.Hom.perm g j.1).symm t))) ''
        ((fun s j t => TensorPacket.map f j.1 p (s j ((Procession.Hom.perm f j.1).symm t))) ''
          S p)
    rw [Set.image_image]
    refine Set.image_congr fun s _ => funext fun j => funext fun t => ?_
    rw [TensorPacket.map_comp_apply]
    rfl

/-- **The datum (b) inside the packets** (since WP-PSI: the positions of the vertically coric
`Ψ⊥_LGP`): for every prime `p`, the families
`s_{j,t} = [(e_j, 1 ⊗ ⋯ ⊗ (x_j at w) ⊗ ⋯ ⊗ 1)]` (factor `t` of the capsule `j ≥ 1`) for a bad place
`w ∣ p`, a family `x = (x_j)_j` of elements of `K_w^×` whose Kummer classes
`(κ(x_j))_j = PsiLGP.kumVec w x` form an element of the étale-like splitting monoid
`PsiLGP.psiLGP w ⊆ ∏_j H¹(G_w, Ẑ(1))` (i.e. `Ψ⊥_LGP` read through the inverse of the Kummer
isomorphism, the paper's "natural poly-isomorphisms" `I^ℚ(S±_{j+1,j}; D⊢_v) ⥲ I^ℚ(S±_{j+1,j}
F(D≻)_v)`), and identifications `e_j` of the capsules, **read through all identifications** (the
union over all `e`). Depends on `P` only through the constituents `P_{j,t,w}` (`w ∣ p`) of the
capsules `j ≥ 1`. By `kum_injective`, the families `x` are exactly those of `Ψ⊥_FLGP`
(`splitPosRun_eq_perpAt`, proved). -/
noncomputable def splitPosRun (P : Input D) : (splitPosF D).obj P := fun p =>
  {s | ∃ (e : ∀ j : PosCapsule D,
        Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j.1 p))
      (w : Vp D p), Iut.IsBadK D (D.V.sectFin w.1) ∧ ∃ y ∈ PsiLGP.psiLGP w.1,
      ∃ x : Fin (Iut.Wall.nC D) → (Kv D w.1)ˣ, PsiLGP.kumVec w.1 x = y ∧
      s = fun j t => Packet.mk (e j) (modelSplitEmb j.1 p t w ((x (splitIdx j) : (Kv D w.1)ˣ) :
        Kv D w.1))}

/-- **The positions of `Ψ⊥_LGP`, read through the inverse Kummer isomorphism, are those of the
field-side `Ψ⊥_FLGP = perpAt`** (proved: `PsiLGP.kumVec_injective`, `PsiLGP.coe_mem_perpUnits`).
So the datum (b) of the raw output did not change as a set when WP-PSI replaced `perpAt` by the
Kummer transport of `psiLGP`; what changed is that it is now defined from the étale-like monoid. -/
theorem splitPosRun_eq_perpAt (P : Input D) (p : Nat.Primes) :
    splitPosRun D P p =
      {s | ∃ (e : ∀ j : PosCapsule D,
            Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j.1 p))
          (w : Vp D p), Iut.IsBadK D (D.V.sectFin w.1) ∧ ∃ x ∈ perpAt D w.1,
          s = fun j t => Packet.mk (e j) (modelSplitEmb j.1 p t w (x (splitIdx j)))} := by
  ext s
  constructor
  · rintro ⟨e, w, hw, _, ⟨x', hx', rfl⟩, x, hx, rfl⟩
    obtain rfl := PsiLGP.kumVec_injective w.1 hx
    exact ⟨e, w, hw, fun j => ((x j : (Kv D w.1)ˣ) : Kv D w.1),
      (PsiLGP.coe_mem_perpUnits w.1 _).2 ⟨x, hx', fun _ => rfl⟩, rfl⟩
  · rintro ⟨e, w, hw, y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := (PsiLGP.coe_mem_perpUnits w.1 y).1 hy
    refine ⟨e, w, hw, _, ⟨x, hx, rfl⟩, x, rfl, ?_⟩
    funext j t
    rw [hxy]

theorem splitPos_map_subset {P Q : Input D} (f : P ⟶ Q) (p : Nat.Primes) :
    (splitPosF D).map f (splitPosRun D P) p ⊆ splitPosRun D Q p := by
  rintro _ ⟨_, ⟨e, w, hw, y, hy, x, hxy, rfl⟩, rfl⟩
  refine ⟨fun j s v => (isoAtClass f j.1 p s v).out.symm.trans
    (e j ((Procession.Hom.perm f j.1).symm s) v), w, hw, y, hy, x, hxy, ?_⟩
  funext j t
  change Packet.mk _ (PiTensorProduct.reindex ℚ_[p] _ (Procession.Hom.perm f j.1)
    (modelSplitEmb j.1 p ((Procession.Hom.perm f j.1).symm t) w
      ((x (splitIdx j) : (Kv D w.1)ˣ) : Kv D w.1))) = _
  rw [reindex_modelSplitEmb, Equiv.apply_symm_apply]

/-- **The positions of `Ψ⊥` in the packets are natural** (with the relabelling of the factors).
Proved from `reindex_modelSplitEmb`; the invariance under the identifications holds by
construction (the datum is the union over all of them). -/
theorem splitPosF_map_run {P Q : Input D} (f : P ⟶ Q) :
    (splitPosF D).map f (splitPosRun D P) = splitPosRun D Q := by
  funext p
  refine (splitPos_map_subset D f p).antisymm fun y hy => ?_
  have hperm : ∀ j : Fin (lstar D + 1),
      (Procession.Hom.perm (inv f) j).trans (Procession.Hom.perm f j) = Equiv.refl _ :=
    fun j => congrArg (fun g => Procession.Hom.perm g j) (IsIso.inv_hom_id f)
  refine ⟨fun j t =>
    TensorPacket.map (inv f) j.1 p (y j ((Procession.Hom.perm (inv f) j.1).symm t)),
    splitPos_map_subset D (inv f) p ⟨y, hy, rfl⟩, ?_⟩
  funext j t
  change TensorPacket.map f j.1 p (TensorPacket.map (inv f) j.1 p
    (y j ((Procession.Hom.perm (inv f) j.1).symm ((Procession.Hom.perm f j.1).symm t)))) = y j t
  rw [← TensorPacket.map_comp_apply, IsIso.inv_hom_id, TensorPacket.map_id_apply,
    ← Equiv.symm_trans_apply, hperm]
  rfl

/-! ### The (Ind2)-action -/

/-- **The (Ind2)-group acts on the families of positions** through its action on the packets
(the copies of `Ism(P_{j,t,v})`, `LogShell.ismPacket`), by images. -/
noncomputable instance splitAct (P : Input D) : MulAction (Ind2At P) ((splitPosF D).obj P) where
  smul β S p := (fun s j t => β • s j t) '' S p
  one_smul S := funext fun p => by
    change (fun s j t => (1 : Ind2At P) • s j t) '' S p = S p
    simp only [one_smul]
    exact Set.image_id' _
  mul_smul β γ S := funext fun p => by
    change (fun s j t => (β * γ) • s j t) '' S p =
      (fun s j t => β • s j t) '' ((fun s j t => γ • s j t) '' S p)
    rw [Set.image_image]
    simp only [mul_smul]

theorem splitPosF_map_smul {P Q : Input D} (f : P ⟶ Q) (β : Ind2At P) (S : (splitPosF D).obj P) :
    (splitPosF D).map f (β • S) = Ind2At.map f β • (splitPosF D).map f S :=
  funext fun p => by
    change (fun s j t => TensorPacket.map f j.1 p (s j ((Procession.Hom.perm f j.1).symm t))) ''
        ((fun s j t => β • s j t) '' S p) =
      (fun s j t => Ind2At.map f β • s j t) ''
        ((fun s j t => TensorPacket.map f j.1 p (s j ((Procession.Hom.perm f j.1).symm t))) ''
          S p)
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun s _ => funext fun j => funext fun t =>
      TensorPacket.map_ismPacket f β _

end Raw

end Iut.Multiradial
