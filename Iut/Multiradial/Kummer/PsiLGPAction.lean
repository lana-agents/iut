/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Concrete.LocalConstruct.ScaleVolume
import Iut.Multiradial.LogShell.TensorPacket
import Iut.Multiradial.PsiLGP
import Iut.Wall.IdentifiedCopies

/-!
# The multiplicative action of `Ψ⊥_LGP` on the tensor packets (MR30 WP-GAP7)

IUT III, Theorem 3.11 (i)(b) (`references/iut3.txt` l.8964–8990): "for `V^bad ∋ v`, the
splitting monoid `Ψ⊥_LGP(n,◦HT^{D-Θ±ellNF})_v` of Proposition 3.5, (ii), (c) […], which we regard
— via the natural poly-isomorphisms `I^ℚ(S±_{j+1,j}; n,◦D⊢_v) ⥲ I^ℚ(S±_{j+1,j}F⊢×μ(n,◦D≻)_v) ⥲
I^ℚ(S±_{j+1,j}F(n,◦D≻)_v)` for `j ∈ F*_l` […] — as a subset of `∏_{j ∈ F*_l} I^ℚ(S±_{j+1,j};
n,◦D⊢_v)` equipped with a(n) [multiplicative] action on `∏_{j ∈ F*_l} I^ℚ(S±_{j+1,j}; n,◦D⊢_v)`".
IUT III, Prop. 3.4 (l.5809–5817): "the component labeled `j ∈ {1, …, l*}` of the submonoid of
Galois invariants […] of the entire LGP-monoid `Ψ_FLGP(†HT^{Θ±ellNF})_v` is a subset of
`I^ℚ(S±_{j+1,j}; ‡F_v)` […] that acts multiplicatively on `I^ℚ(S±_{j+1,j}; ‡F_v)`". Here
(Prop. 3.2, l.5489–5530) `I^ℚ(S±_{j+1,j}; D⊢_v)` is the summand of the tensor packet of the capsule
`S±_{j+1} = {0, …, j}` given by the tensor product of the factors labelled `β ≠ j` with the direct
summand at `v` of the factor labelled `j`.

## What is constructed, and from which inputs

Let `j : Fin l*` be the index of the label `j + 1 ∈ F*_l` (the convention of `PsiLGP.gaussUnit`),
`p` a prime and `c : Fin (j + 2) → V_p` a choice of a place over `p` for every label of the capsule
`S±_{j+2} = {0, …, j + 1}`, with `v := c (j + 1)` (the place of the distinguished label). The
summand `⊗_t K_{c t}` (`LocalConstruct.Tensor`, the summand of the raw output's packets of WP-A3
in which Prop. 3.9 (i) measures, `LogShell.packetVol`) contains `I^ℚ(S±_{j+2,j+1}; D⊢_v)` as the
summands with `c (j + 1) = v`.

* `inclUnits c α : K_{c α}^× →* (⊗_t K_{c t})^×`: the inclusion `x ↦ 1 ⊗ ⋯ ⊗ x ⊗ ⋯ ⊗ 1` of the
  factor labelled `α` (`LocalConstruct.incl`), on units.
* **`psiLGPAct c j : Ψ⊥_LGP(v) →* (⊗_t K_{c t})^×`**: the `j`-th component of an element of
  `Ψ⊥_LGP = PsiLGP.psiLGP v`, read back in `K_v^×` through the inverse of the Kummer isomorphism
  `PsiLGP.psiLGPEquiv` (the paper's "natural poly-isomorphisms" `D⊢ ⥲ F⊢×μ ⥲ F`, here the
  inverse Kummer map), placed in the factor labelled `j + 1`; it acts on the summand by
  multiplication. **By construction** (this *is* the paper's "regard as a subset […] equipped
  with a multiplicative action"; not a result): `psiLGPAct_psiLGPEquiv`.

**Inputs actually used.** `psiLGPAct c j` depends on `D` only through `K_v`, `ι : K_v → \bar{ℚ}_p`
(in the Kummer map), `l` and `D.qroot` at `v` (through `PsiLGP.psiLGP`), and the completions
`K_{c t}` (the packet summand). No Hodge theater, strip or vertex enters; `Ψ⊥_LGP` is still the
Kummer image of the field-side `Ψ⊥_FLGP` (its Gaussian element **defined** from `D.qroot`; see
`PsiLGP.lean`, WP-GAP's `MonoTheta.PsiGaussFromPiV` for the comparison with the theta class of
`Π_v`).

## What is proved (at `v ∈ V^bad`, `IsBadK`)

* `psiLGPAct_injective`: the action is **faithful**: distinct elements of `Ψ⊥_LGP` act by distinct
  multiplications (the `j`-th component `ζ·q_v^{N(j+1)²}` determines `ζ` and `N`, since
  `‖q_v‖ < 1`; the factor inclusion into the nonzero ring `⊗_t K_{c t}` is injective).
* `componentVol_psiLGPAct_smul`: **the log-volume change**: for `y = κ(ζ)·γ^N ∈ Ψ⊥_LGP`
  (`ζ ∈ μ_{2l}(K_v)`, `γ = PsiLGP.gaussEt v`) and every region `X` of the summand of positive
  finite Haar measure, `μ^log(y·X) = μ^log(X) − N·(j+1)²·ord_p(q_v)·log p` (normalised log-volume
  `componentVol`, `ord_p(p) = 1`). From the Haar modulus of multiplication by a unit
  (`LocalConstruct.componentVol_units_smul`) and the elementary-scaling formula IUT IV,
  Prop. 1.4 (`LocalConstruct.componentVol_prod_incl_smul_integral`, proved).
* `ordp_qroot_pos`: `ord_p(q_v) > 0`, so the Gaussian element strictly decreases log-volumes and
  `γ^N` with `N > 0` moves every region.
* `isUnit_iff_smul_integral`, `isUnit_iff_componentVol`: an element of `Ψ⊥_LGP` is a unit (i.e.,
  by `PsiLGP.isUnit_psiLGP_iff`, a diagonal Kummer class of `μ_{2l}(K_v)`) **iff** it preserves the
  integral structure `(R_I)^∼` of the summand **iff** it preserves the log-volume of one (every)
  region of positive finite measure.
* `PsiLGPActV`, `psiLGPActV`: the bundle of these four statements, conjunct of `Thm311i`.

## What is not asserted

* The action on the mono-analytic `I^ℚ(S±_{j+1,j}; n,◦D⊢_v)` built from `D⊢`-prime-strips (the
  summand here is the model `⊗_t K_{c t}`; WP-A3's `TensorPacket.modelEquiv` identifies the raw
  output's packets with it through chosen identifications, the log-volume being independent of
  them, `LogShell.packetVol_eq`). The (Ind2)-equivariance is not stated.
* Anything about the integral structure `I` of the log-shells (Prop. 3.2 (ii)): the integral
  structure used is the maximal order `(R_I)^∼`, the normalisation of `componentVol`.
* That `Ψ⊥_LGP` is computed from `Π_v` (it is not; see above). The volume formula is about
  `q_v = D.qroot v`, which is the same element whose `ℓ`-th power WP-GAP compares with the theta
  class of `Π_v` (through `s_v² = q_v^{2ℓ}`).
* `∞Ψ⊥` (`ℚ_{≥0}`-exponents) and `Ψ_LGP ⊇ Ψ⊥_LGP`: only `Ψ⊥_LGP = κ(μ_{2l})·γ^ℕ`.
-/

noncomputable section

namespace Iut.Multiradial.Kummer

open NumberField MeasureTheory Iut.LocalConstruct Iut.Multiradial.PrimeStrip
  Iut.Multiradial.LogShell
open scoped Pointwise

variable {D : InitialThetaData.{0}} {p : Nat.Primes} {J : ℕ}

/-- The places `c t` of the summand `⊗_t K_{c t}`, as places of `K`. -/
abbrev cPl (c : Fin (J + 1) → Vp D p) : Fin (J + 1) → Iut.Place D.Kt := fun t => placeOf (c t).1

/-- **The inclusion of the factor labelled `α`** `K_{c α}^× → (⊗_t K_{c t})^×`,
`x ↦ 1 ⊗ ⋯ ⊗ x ⊗ ⋯ ⊗ 1` (`LocalConstruct.incl`), on units. -/
def inclUnits (c : Fin (J + 1) → Vp D p) (α : Fin (J + 1)) :
    (Kv D (c α).1)ˣ →* (Tensor D.Kt (.finite p) (cPl c))ˣ :=
  Units.map (incl p (cPl c) α (D.V.sectFin (c α).1) rfl).toMonoidHom

@[simp] lemma coe_inclUnits (c : Fin (J + 1) → Vp D p) (α : Fin (J + 1)) (x : (Kv D (c α).1)ˣ) :
    ((inclUnits c α x : (Tensor D.Kt (.finite p) (cPl c))ˣ) : Tensor D.Kt (.finite p) (cPl c)) =
      incl p (cPl c) α (D.V.sectFin (c α).1) rfl (x : Kv D (c α).1) :=
  rfl

lemma isOver_cPl (c : Fin (J + 1) → Vp D p) : ∀ t, IsOver D.Kt p (cPl c t) :=
  fun t => isOver_placeOf (c t)

instance (c : Fin (J + 1) → Vp D p) : Nontrivial (Tensor D.Kt (.finite p) (cPl c)) :=
  Module.nontrivial_of_finrank_pos (finrank_tensor_finite_pos p (isOver_cPl c))

lemma inclUnits_injective (c : Fin (J + 1) → Vp D p) (α : Fin (J + 1)) :
    Function.Injective (inclUnits c α) := fun _ _ h => Units.ext <|
  (incl p (cPl c) α (D.V.sectFin (c α).1) rfl).injective (congrArg Units.val h)

/-- **The action of `Ψ⊥_LGP` on the summand `⊗_t K_{c t}` of the capsule `S±_{j+2}`** (IUT III,
Thm. 3.11 (i)(b); Prop. 3.4): the `j`-th component (label `j + 1`) of `y ∈ Ψ⊥_LGP(v)`,
`v = c (j + 1)`, read in `K_v^×` through the inverse Kummer isomorphism `PsiLGP.psiLGPEquiv`,
placed in the factor labelled `j + 1`. **By construction.** -/
def psiLGPAct (j : Fin (Iut.Wall.nC D)) (c : Fin (j.1 + 1 + 1) → Vp D p) :
    PsiLGP.psiLGP (c (Fin.last _)).1 →* (Tensor D.Kt (.finite p) (cPl c))ˣ :=
  (inclUnits c (Fin.last _)).comp <| (Pi.evalMonoidHom _ j).comp <|
    (PsiLGP.perpUnits (c (Fin.last _)).1).subtype.comp
      (PsiLGP.psiLGPEquiv (c (Fin.last _)).1).symm.toMonoidHom

/-- **The action on Kummer classes is multiplication by the `j`-th component** of the field-side
element (**by construction**, `rfl` up to `MulEquiv.symm_apply_apply`). -/
@[simp] theorem psiLGPAct_psiLGPEquiv (j : Fin (Iut.Wall.nC D)) (c : Fin (j.1 + 1 + 1) → Vp D p)
    (x : PsiLGP.perpUnits (c (Fin.last _)).1) :
    psiLGPAct j c (PsiLGP.psiLGPEquiv _ x) = inclUnits c (Fin.last _) ((x : Fin _ → _) j) := by
  simp [psiLGPAct]

/-! ### Faithfulness -/

section Faithful

variable {v : Vnon D}

/-- **At `v ∈ V^bad`, an element of `Ψ⊥_FLGP` is determined by any one of its components**
(proved, from `‖q_v‖ < 1`). -/
theorem perpUnits_eq_of_apply_eq (hv : IsBadK D (D.V.sectFin v))
    {x x' : Fin (Iut.Wall.nC D) → (Kv D v)ˣ} (hx : x ∈ PsiLGP.perpUnits v)
    (hx' : x' ∈ PsiLGP.perpUnits v) (j : Fin (Iut.Wall.nC D)) (h : x j = x' j) : x = x' := by
  obtain ⟨ζ, hζ, N, rfl⟩ := hx
  obtain ⟨ζ', hζ', N', rfl⟩ := hx'
  have hn := congrArg (fun u : (Kv D v)ˣ => ‖(u : Kv D v)‖) h
  simp only [Units.val_mul, norm_mul, PsiLGP.norm_root_of_unity hζ,
    PsiLGP.norm_root_of_unity hζ', one_mul, Units.val_pow_eq_pow_val, norm_pow] at hn
  have hg0 : 0 < ‖((PsiLGP.gaussUnit v j : (Kv D v)ˣ) : Kv D v)‖ :=
    norm_pos_iff.2 (Units.ne_zero _)
  have hNN : N = N' :=
    pow_right_injective₀ hg0 (PsiLGP.norm_gaussUnit_lt_one hv j).ne hn
  subst hNN
  have hζζ : ζ = ζ' := mul_right_cancel h
  subst hζζ
  rfl

/-- **The action of `Ψ⊥_LGP` is faithful** (proved, `v ∈ V^bad`): distinct elements act by
distinct multiplications. -/
theorem psiLGPAct_injective (j : Fin (Iut.Wall.nC D)) (c : Fin (j.1 + 1 + 1) → Vp D p)
    (hv : IsBadK D (D.V.sectFin (c (Fin.last _)).1)) : Function.Injective (psiLGPAct j c) := by
  intro y y' h
  obtain ⟨x, rfl⟩ := (PsiLGP.psiLGPEquiv _).surjective y
  obtain ⟨x', rfl⟩ := (PsiLGP.psiLGPEquiv _).surjective y'
  rw [psiLGPAct_psiLGPEquiv, psiLGPAct_psiLGPEquiv] at h
  congr 1
  exact Subtype.ext (perpUnits_eq_of_apply_eq hv x.2 x'.2 j (inclUnits_injective c _ h))

end Faithful

/-! ### Log-volumes -/

section Volume

/-- **`ord_p(q_v) > 0` at `v ∈ V^bad`** (proved, from `‖q_v‖ < 1`). -/
theorem ordp_qroot_pos {v : Vnon D} (hv : IsBadK D (D.V.sectFin v)) :
    0 < ordp D.Kt (D.V.sectFin v) (D.qroot (D.V.sectFin v)) := by
  unfold ordp
  have hq1 := Iut.ThetaLink.norm_qroot_lt_one D hv
  have hq0 : 0 < ‖D.qroot (D.V.sectFin v)‖ := norm_pos_iff.2 (D.qroot_ne_zero _)
  have hlog : Real.log ‖D.qroot (D.V.sectFin v)‖ < 0 := Real.log_neg hq0 hq1
  have hd : (0 : ℝ) < localDeg D.Kt (D.V.sectFin v) := by
    exact_mod_cast LocalTheory.localDeg_pos D.Kt _
  have hp : 0 < Real.log (residueChar (D.V.sectFin v) : ℝ) := by
    apply Real.log_pos
    exact_mod_cast (residueChar_prime (D.V.sectFin v)).one_lt
  exact div_pos (neg_pos.2 hlog) (mul_pos hd hp)

variable (j : Fin (Iut.Wall.nC D)) (c : Fin (j.1 + 1 + 1) → Vp D p)

/-- The element `ζ·γ^N` of `Ψ⊥_FLGP` at `v = c (j + 1)`. -/
def perpElt (ζ : (Kv D (c (Fin.last _)).1)ˣ) (hζ : ζ ^ (2 * D.ℓ) = 1) (N : ℕ) :
    PsiLGP.perpUnits (c (Fin.last _)).1 :=
  ⟨fun i => ζ * PsiLGP.gaussUnit _ i ^ N, ζ, hζ, N, rfl⟩

lemma ordp_perpElt (ζ : (Kv D (c (Fin.last _)).1)ˣ) (hζ : ζ ^ (2 * D.ℓ) = 1) (N : ℕ) :
    ordp D.Kt (D.V.sectFin (c (Fin.last _)).1)
        ((((perpElt j c ζ hζ N : Fin _ → _) j : (Kv D (c (Fin.last _)).1)ˣ)) :
          Kv D (c (Fin.last _)).1) =
      (N * ((j.1 + 1 : ℕ) : ℝ) ^ 2) *
        ordp D.Kt (D.V.sectFin (c (Fin.last _)).1) (D.qroot (D.V.sectFin (c (Fin.last _)).1)) := by
  simp only [perpElt, ordp, Units.val_mul, norm_mul, PsiLGP.norm_root_of_unity hζ, one_mul,
    Units.val_pow_eq_pow_val, norm_pow, PsiLGP.coe_gaussUnit, Iut.ThetaLink.gaussGen]
  rw [Real.log_pow, Real.log_pow]
  push_cast
  ring

/-- A single factor inclusion as a product of elementary scalings (with all other factors `1`). -/
lemma incl_eq_prod {J : ℕ} (c : Fin (J + 1) → Vp D p) (α : Fin (J + 1)) (a : Kv D (c α).1) :
    incl p (cPl c) α (D.V.sectFin (c α).1) rfl a =
      ∏ t, incl p (cPl c) t (D.V.sectFin (c t).1) rfl
        ((Function.update (fun _ => 1) α a : ∀ t, completionAt D.Kt (D.V.sectFin (c t).1)) t) := by
  classical
  rw [Finset.prod_eq_single α]
  · simp only [Function.update_self]
  · intro t _ ht
    simp only [Function.update_of_ne ht, map_one]
  · intro h
    exact absurd (Finset.mem_univ α) h

lemma sum_ordp_update {J : ℕ} (c : Fin (J + 1) → Vp D p) (α : Fin (J + 1)) (a : Kv D (c α).1) :
    (∑ t, ordp D.Kt (D.V.sectFin (c t).1)
        ((Function.update (fun _ => 1) α a : ∀ t, completionAt D.Kt (D.V.sectFin (c t).1)) t)) =
      ordp D.Kt (D.V.sectFin (c α).1) a := by
  classical
  rw [Finset.sum_eq_single α]
  · simp only [Function.update_self]
  · intro t _ ht
    simp only [Function.update_of_ne ht, ordp, norm_one, Real.log_one, neg_zero, zero_div]
  · intro h
    exact absurd (Finset.mem_univ α) h

lemma update_ne_zero {J : ℕ} (c : Fin (J + 1) → Vp D p) (α : Fin (J + 1)) {a : Kv D (c α).1}
    (ha : a ≠ 0) (t : Fin (J + 1)) :
    (Function.update (fun _ => 1) α a : ∀ t, completionAt D.Kt (D.V.sectFin (c t).1)) t ≠ 0 := by
  classical
  by_cases h : t = α
  · subst h
    simpa only [Function.update_self] using ha
  · simp only [Function.update_of_ne h]
    exact one_ne_zero

/-- **The log-volume of `(R_I)^∼` moved by `y = κ(ζ)·γ^N ∈ Ψ⊥_LGP`** (proved, from IUT IV,
Prop. 1.4, `LocalConstruct.componentVol_prod_incl_smul_integral`):
`μ^log(y·(R_I)^∼) = −N·(j+1)²·ord_p(q_v)·log p`. -/
theorem componentVol_psiLGPAct_smul_integral (ζ : (Kv D (c (Fin.last _)).1)ˣ)
    (hζ : ζ ^ (2 * D.ℓ) = 1) (N : ℕ) :
    componentVol (.finite p) (cPl c)
        (((psiLGPAct j c (PsiLGP.psiLGPEquiv _ (perpElt j c ζ hζ N)) :
          (Tensor D.Kt (.finite p) (cPl c))ˣ) : Tensor D.Kt (.finite p) (cPl c)) •
          integralAt (.finite p) (cPl c)) =
      -((N * ((j.1 + 1 : ℕ) : ℝ) ^ 2) *
        ordp D.Kt (D.V.sectFin (c (Fin.last _)).1) (D.qroot (D.V.sectFin (c (Fin.last _)).1))) *
        Real.log p := by
  have h := componentVol_prod_incl_smul_integral (isOver_cPl c)
    (fun t => D.V.sectFin (c t).1) (fun _ => rfl) _
    (update_ne_zero c (Fin.last _) (Units.ne_zero ((perpElt j c ζ hζ N : Fin _ → _) j)))
  rw [← incl_eq_prod, sum_ordp_update, ordp_perpElt] at h
  rw [psiLGPAct_psiLGPEquiv, coe_inclUnits]
  exact h

/-- **The log-volume change under the action of `y = κ(ζ)·γ^N ∈ Ψ⊥_LGP`** (proved): for every
region `X` of the summand `⊗_t K_{c t}` of positive finite Haar measure,
`μ^log(y·X) = μ^log(X) − N·(j+1)²·ord_p(q_v)·log p`. -/
theorem componentVol_psiLGPAct_smul (ζ : (Kv D (c (Fin.last _)).1)ˣ) (hζ : ζ ^ (2 * D.ℓ) = 1)
    (N : ℕ) {X : Set (Tensor D.Kt (.finite p) (cPl c))} (hX : 0 < haar (.finite p) (cPl c) X)
    (hX' : haar (.finite p) (cPl c) X < ⊤) :
    componentVol (.finite p) (cPl c)
        (((psiLGPAct j c (PsiLGP.psiLGPEquiv _ (perpElt j c ζ hζ N)) :
          (Tensor D.Kt (.finite p) (cPl c))ˣ) : Tensor D.Kt (.finite p) (cPl c)) • X) =
      componentVol (.finite p) (cPl c) X -
        (N * ((j.1 + 1 : ℕ) : ℝ) ^ 2) *
          ordp D.Kt (D.V.sectFin (c (Fin.last _)).1) (D.qroot (D.V.sectFin (c (Fin.last _)).1)) *
          Real.log p := by
  rw [componentVol_units_smul (Units.isUnit _) hX hX',
    componentVol_psiLGPAct_smul_integral]
  ring

lemma log_prime_pos (p : Nat.Primes) : 0 < Real.log (p : ℝ) :=
  Real.log_pos (by exact_mod_cast p.2.one_lt)

lemma exists_perpElt (y : PsiLGP.psiLGP (c (Fin.last _)).1) :
    ∃ ζ hζ N, y = PsiLGP.psiLGPEquiv _ (perpElt j c ζ hζ N) := by
  obtain ⟨x, rfl⟩ := (PsiLGP.psiLGPEquiv _).surjective y
  obtain ⟨ζ, hζ, N, hx⟩ := x.2
  exact ⟨ζ, hζ, N, congrArg _ (Subtype.ext hx)⟩

/-- At `v ∈ V^bad`: `κ(ζ)·γ^N` is a unit of `Ψ⊥_LGP` iff `N = 0`. -/
lemma isUnit_perpElt_iff (hv : IsBadK D (D.V.sectFin (c (Fin.last _)).1))
    (ζ : (Kv D (c (Fin.last _)).1)ˣ) (hζ : ζ ^ (2 * D.ℓ) = 1) (N : ℕ) :
    IsUnit (PsiLGP.psiLGPEquiv _ (perpElt j c ζ hζ N)) ↔ N = 0 := by
  rw [MulEquiv.isUnit_map, PsiLGP.isUnit_perpUnits_iff hv]
  constructor
  · rintro ⟨ζ', hζ', h⟩
    have h1 : ζ * PsiLGP.gaussUnit _ j ^ N = ζ' := congrFun h j
    exact PsiLGP.eq_zero_of_norm_eq_one hv hζ j (by rw [h1, PsiLGP.norm_root_of_unity hζ'])
  · rintro rfl
    exact ⟨ζ, hζ, funext fun _ => by simp [perpElt]⟩

/-- **The units of `Ψ⊥_LGP` are exactly the elements whose action preserves the log-volume** of a
given region of positive finite measure (proved, `v ∈ V^bad`). -/
theorem isUnit_iff_componentVol (hv : IsBadK D (D.V.sectFin (c (Fin.last _)).1))
    (y : PsiLGP.psiLGP (c (Fin.last _)).1) {X : Set (Tensor D.Kt (.finite p) (cPl c))}
    (hX : 0 < haar (.finite p) (cPl c) X) (hX' : haar (.finite p) (cPl c) X < ⊤) :
    IsUnit y ↔ componentVol (.finite p) (cPl c)
        (((psiLGPAct j c y : (Tensor D.Kt (.finite p) (cPl c))ˣ) :
          Tensor D.Kt (.finite p) (cPl c)) • X) = componentVol (.finite p) (cPl c) X := by
  obtain ⟨ζ, hζ, N, rfl⟩ := exists_perpElt j c y
  rw [componentVol_psiLGPAct_smul j c ζ hζ N hX hX', isUnit_perpElt_iff j c hv]
  have hq := ordp_qroot_pos hv
  have hlp := log_prime_pos p
  have hj : (0 : ℝ) < ((j.1 + 1 : ℕ) : ℝ) ^ 2 := by positivity
  constructor
  · rintro rfl
    simp
  · intro h
    have h' : (N : ℝ) * (((j.1 + 1 : ℕ) : ℝ) ^ 2 *
        ordp D.Kt (D.V.sectFin (c (Fin.last _)).1) (D.qroot (D.V.sectFin (c (Fin.last _)).1)) *
        Real.log p) = 0 := by linarith
    have hpos : 0 < ((j.1 + 1 : ℕ) : ℝ) ^ 2 *
        ordp D.Kt (D.V.sectFin (c (Fin.last _)).1) (D.qroot (D.V.sectFin (c (Fin.last _)).1)) *
        Real.log p := by positivity
    exact_mod_cast (mul_eq_zero.1 h').resolve_right hpos.ne'

/-- **The units of `Ψ⊥_LGP` are exactly the elements whose action preserves the integral
structure** `(R_I)^∼` of the summand (proved, `v ∈ V^bad`). -/
theorem isUnit_iff_smul_integral (hv : IsBadK D (D.V.sectFin (c (Fin.last _)).1))
    (y : PsiLGP.psiLGP (c (Fin.last _)).1) :
    IsUnit y ↔ ((psiLGPAct j c y : (Tensor D.Kt (.finite p) (cPl c))ˣ) :
        Tensor D.Kt (.finite p) (cPl c)) • integralAt (.finite p) (cPl c) =
      integralAt (.finite p) (cPl c) := by
  constructor
  · intro hy
    obtain ⟨ζ, hζ, N, rfl⟩ := exists_perpElt j c y
    obtain rfl := (isUnit_perpElt_iff j c hv ζ hζ N).1 hy
    have ha : (((perpElt j c ζ hζ 0 : Fin _ → _) j : (Kv D (c (Fin.last _)).1)ˣ) :
        Kv D (c (Fin.last _)).1) ≠ 0 := Units.ne_zero _
    have h := prod_incl_smul_integral_eq (isOver_cPl c) (fun t => D.V.sectFin (c t).1)
      (fun _ => rfl) _ (update_ne_zero c (Fin.last _) ha)
      (by rw [sum_ordp_update, ordp_perpElt]; simp)
    rw [← incl_eq_prod] at h
    rw [psiLGPAct_psiLGPEquiv, coe_inclUnits]
    exact h
  · intro h
    rw [isUnit_iff_componentVol j c hv y haar_integralAt_pos haar_integralAt_lt_top, h]

/-! ### The bundle -/

/-- **IUT III, Thm. 3.11 (i)(b): the multiplicative action of `Ψ⊥_LGP(v)` on the summand
`⊗_t K_{c t}` of the capsule `S±_{j+2}` with `v = c (j + 1)`** (WP-GAP7). At `v ∈ V^bad`:
the action `psiLGPAct j c` (**by construction**: inverse Kummer map, then the factor labelled
`j + 1`) is faithful; `y = κ(ζ)·γ^N` changes the normalised log-volume of every region of positive
finite measure by `−N·(j+1)²·ord_p(q_v)·log p`; `ord_p(q_v) > 0`; and `y` is a unit of `Ψ⊥_LGP`
iff its action preserves `(R_I)^∼`. See the module docstring for what is not asserted. -/
def PsiLGPActV (j : Fin (Iut.Wall.nC D)) (c : Fin (j.1 + 1 + 1) → Vp D p) : Prop :=
  IsBadK D (D.V.sectFin (c (Fin.last _)).1) →
    Function.Injective (psiLGPAct j c) ∧
      (∀ (ζ : (Kv D (c (Fin.last _)).1)ˣ) (hζ : ζ ^ (2 * D.ℓ) = 1) (N : ℕ)
        (X : Set (Tensor D.Kt (.finite p) (cPl c))), 0 < haar (.finite p) (cPl c) X →
        haar (.finite p) (cPl c) X < ⊤ →
        componentVol (.finite p) (cPl c)
            (((psiLGPAct j c (PsiLGP.psiLGPEquiv _ (perpElt j c ζ hζ N)) :
              (Tensor D.Kt (.finite p) (cPl c))ˣ) : Tensor D.Kt (.finite p) (cPl c)) • X) =
          componentVol (.finite p) (cPl c) X -
            (N * ((j.1 + 1 : ℕ) : ℝ) ^ 2) *
              ordp D.Kt (D.V.sectFin (c (Fin.last _)).1)
                (D.qroot (D.V.sectFin (c (Fin.last _)).1)) * Real.log p) ∧
      0 < ordp D.Kt (D.V.sectFin (c (Fin.last _)).1) (D.qroot (D.V.sectFin (c (Fin.last _)).1)) ∧
      ∀ y : PsiLGP.psiLGP (c (Fin.last _)).1,
        IsUnit y ↔ ((psiLGPAct j c y : (Tensor D.Kt (.finite p) (cPl c))ˣ) :
            Tensor D.Kt (.finite p) (cPl c)) • integralAt (.finite p) (cPl c) =
          integralAt (.finite p) (cPl c)

/-- `PsiLGPActV` (proved; no hypothesis beyond `v ∈ V^bad`). -/
theorem psiLGPActV (j : Fin (Iut.Wall.nC D)) (c : Fin (j.1 + 1 + 1) → Vp D p) :
    PsiLGPActV j c := fun hv =>
  ⟨psiLGPAct_injective j c hv, fun ζ hζ N _ hX hX' => componentVol_psiLGPAct_smul j c ζ hζ N hX hX',
    ordp_qroot_pos hv, isUnit_iff_smul_integral j c hv⟩

end Volume

end Iut.Multiradial.Kummer

end
