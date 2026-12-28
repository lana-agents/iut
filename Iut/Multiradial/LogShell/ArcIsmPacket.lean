/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogShell.ArcPacketVol
import Iut.Multiradial.LogShell.Packet

/-!
# The `ℤ/2`-copies of (Ind2) on the archimedean tensor packets (MR30 WP-RAW4)

IUT III, Theorem 3.11 (i) (`references/iut3.txt` l.9024–9031): "(Ind2) for each `v_ℚ ∈ V^non_ℚ`
(respectively, `v_ℚ ∈ V^arc_ℚ`), the indeterminacies induced by the action of independent copies
of Ism [cf. Proposition 1.2, (vi)] (respectively, copies of each of the automorphisms of order 2
whose orbit constitutes the poly-automorphism discussed in Proposition 1.2, (vii)) on each of the
direct summands of the `j+1` factors appearing in the tensor product used to define
`I^ℚ(S^±_{j+1}; n,∘D⊢_{v_ℚ})`".

`ArcPacket.lean` (WP-ARC) and `ArcPacketVol.lean` (WP-ARC2) work in the coordinates of the model:
the packet `log(S_j; D⊢_∞) = ⊗_{t ≤ j} ⊕_{v ∈ V^arc} log(D⊢_{j,t,v})` is `ArcPkt D j` after
identifying every `D⊢_{j,t,v}` with `(O^▷_ℂ, (0, 1])`. Such an identification is not unique: two
of them differ, on the log-shell, by the identity or by the automorphism of order 2 (WP-A2,
`ArcLogShell.map_eq_or`). This file makes the packet an object computed from the procession `P`,
so that the `ℤ/2`-copies of `Ind2At P` (`LogShell/Packet.lean`, the second factor of `IsmFull`)
and the isomorphisms of processions (Ind1) act on it.

## What is constructed

* `ArcFrames P j`: the families `ψ = (ψ_{t,v})` of isomorphisms of topological monoids
  `ψ_{t,v} : C(P_{j,t,v}) ≃ O^▷_ℂ` (`C` the `TM^⊢`-object of the constituent at `v ∈ V^arc`).
* `FlagRel ψ ψ' b`: `ψ'` reads every point of the log-shell as `ψ` does (`b = false`) or as its
  complex conjugate (`b = true`). **`exists_flagRel`** (proved, from WP-A2's
  `ArcLogShell.map_eq_or`): any two identifications are related by some flag.
* **`ArcPacket P j`**: the functions `F : ArcFrames P j → ArcPkt D j` such that
  `F ψ' = flips b (F ψ)` whenever `ψ'` differs from `ψ` by the flags `b` (`ArcReading.flips b`:
  complex conjugation on the summand `(t, v)` iff `b t v`). This is the contracted product of the
  model packet with the identifications (as `Packet` of `LogShell/TensorFrame.lean` at `V^non`),
  written as equivariant functions. **No choice is made.** `ArcPacket.eval ψ` reads an element
  through `ψ`; `ArcPacket.mkAt ψ y` is the element read as `y` through `ψ`
  (`eval_mkAt`, `mkAt_eval`: `eval ψ` is a bijection `ArcPacket P j ≃ ArcPkt D j`, `modelEquiv`).
* **`ArcPacket.map f j`**: the transport along an isomorphism `f : P ⟶ Q` of processions (the
  components of `f` at `V^arc` pull identifications back; the label bijection of `f` relabels the
  factors). **`map_id`**, **`map_comp`** (proved): a functor `arcPacketFunctor D j`.
* **`Ind2At P` acts on `ArcPacket P j`** (`MulAction`): the copy `β_{j,t}` of `ℤ/2` at the
  summand `v` of the factor `t` acts as complex conjugation on that summand iff it is the
  generator (`ind2Flags`). The `Ism`-copies at `V^non` act trivially here (they act on the
  non-archimedean packets, `LogShell/IsmPacket.lean`).
* `arcElem x`: the elementary tensor `⊗_t (x_{j,t,v})_v` of a family of points of the genuine
  log-shells `𝓘(P_{j,t,v})` (WP-A2's `ArcLogShell`, the closed `π`-disc of `TM^⊢`).
* `arcIntegralAt P j`: the integral structure `I(S_j; P_∞)` (the elements read in the closed
  unit ball through one, equivalently every, identification); `arcPacketVolAt`, `arcProcVolAt`:
  the packet- and procession-normalised log-volumes of regions of the genuine packets (read
  through any identification; the value does not depend on it, `arcPacketVolAt_eq`).

## What is proved

* **`map_smul`**: the transport is (Ind2)-equivariant, `f_*(β · s) = (Ind2At.map f β) · f_*(s)`.
  Real inputs: the `ℤ/2`-copies are transported along `f` by relabelling only (`IsmFull.map` is
  the identity on the `V^arc` factor), and conjugating a summand commutes with relabelling
  (`relabel_act_flips`).
* **`arcElem_smul`**: `arcElem (β · x) = β · arcElem x`, i.e. the action on the packets is the one
  induced by the action of `ℤ/2` on the log-shells (WP-A2's `ArcLogShell.act`, complex conjugation
  in every identification, `conj_equivClosedBall`). This is how the paper's "action […] on each of
  the direct summands of the `j+1` factors" is read: the summand `log(D⊢_{j,t,v})` is acted on
  through its log-shell.
* `FlagRel.unique`, `ArcPacket.modelEquiv`: the flag relating two identifications is unique, and
  reading through any identification is a bijection onto the model packet.
* **`smul_arcIntegralAt`**: `ℤ/2` fixes `I(S_j; P_∞)`; **`map_image_arcIntegralAt`**: the
  integral structures are natural.
* **`arcPacketVolAt_smul`**, **`arcProcVolAt_smul`**: the log-volumes are `(Ind2)`-invariant
  (IUT III, Prop. 3.9 (i), (ii) at `∞`, invariance under the `ℤ/2`-copies; the paper regards the
  data (a) "equipped with the procession-normalized mono-analytic log-volumes" up to (Ind2) and
  does not state the invariance separately). **`arcPacketVolAt_map`**: they are natural (from
  WP-ARC2's `ArcReading.arcPacketVol_act`, invariance under relabelling).

## Positions read through all identifications

`posAt P A t`: the elements whose reading through some identifications lies in `A t`, for a
label-indexed family `A` of model positions that is `PosStable` (closed under conjugation of
summands, moved to `A (π t)` by a relabelling `π`). Proved: `mem_posAt_iff` (one identification
suffices), `smul_posAt` (`ℤ/2` fixes the positions), `map_image_posAt` (naturality, with the
relabelling). Used in `Raw.lean` for the positions of `M^⊛_MOD` in the archimedean packets.

## What this depends on

An element of `ArcPacket P j` depends on `P` only through the `TM^⊢`-objects `C(P_{j,t,v})`,
`v ∈ V^arc`, of the capsule `j` (their identifications with `O^▷_ℂ`); the action of `β ∈ Ind2At P`
only through the `V^arc`-factors `β_{j,t,v} ∈ ℤ/2`. The volumes use WP-ARC2's normalisation (by
the mono-analytic integral structure, not the local holomorphic one; see `ArcPacketVol.lean`).

## What is not done

* **Scope of (Ind2) at `V^arc`.** Only the `ℤ/2` of automorphisms of `C(P_{j,t,v})` acts, i.e. the
  angular inversion, which is complex conjugation. The paper's poly-automorphism of IUT III
  Prop. 1.2 (vii) is the orbit under independent `{±1}` on the radial and on the angular factor;
  the radial-sign copies and the `−1` copies of (Ind2) are not made to act (as in the deviation
  note of WP-A2).
* The Hermitian metric is that of WP-ARC (`ArcPkt` with `norm_sq_arcTprod`); its universal
  property as a tensor product is not formalised (as in `ArcPacket.lean`).
* `arcElem` is not proved natural in `P` (the transport of log-shells along `f` uses the
  label-corrected `Procession.Hom.isoAt`); `map_smul` does not need it.
-/

noncomputable section

namespace Iut.Multiradial.LogShell

open CategoryTheory PrimeStrip Iut.Frobenioid.Angular
open scoped Pointwise

variable {D : InitialThetaData.{0}}

/-! ### Flips and relabellings of the model packet -/

namespace ArcReading

variable {j : ℕ}

/-- **Complex conjugation on the summands `(t, v)` with `b t v = true`** (no relabelling). -/
def flips (b : Fin (j + 1) → Varc D → Bool) : ArcReading D j := ⟨Equiv.refl _, b⟩

/-- **The relabelling of the factors by `π`** (no conjugation). -/
def relabel (π : Equiv.Perm (Fin (j + 1))) : ArcReading D j := ⟨π, fun _ _ => false⟩

lemma sign_ite_mul (b b' : Bool) (e : Fin 2) :
    (if b = true ∧ e = 1 then (-1 : ℝ) else 1) * (if b' = true ∧ e = 1 then -1 else 1) =
      if (b ^^ b') = true ∧ e = 1 then -1 else 1 := by
  by_cases he : e = 1 <;> cases b <;> cases b' <;> simp [he]

theorem flips_act_flips (b b' : Fin (j + 1) → Varc D → Bool) (y : ArcPkt D j) :
    (flips b).act ((flips b').act y) = (flips fun t v => b t v ^^ b' t v).act y := by
  ext c
  simp only [act, flips, signAt, PiLp.toLp_apply]
  change (∏ t, _) * ((∏ t, _) * y c) = (∏ t, _) * y c
  rw [← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun t _ => sign_ite_mul _ _ _

theorem flips_false (y : ArcPkt D j) : (flips fun _ _ => false).act y = y := by
  ext c
  simp only [act, flips, signAt, PiLp.toLp_apply]
  change (∏ t, _) * y c = y c
  simp

theorem flips_act_flips_self (b : Fin (j + 1) → Varc D → Bool) (y : ArcPkt D j) :
    (flips b).act ((flips b).act y) = y := by
  rw [flips_act_flips]
  simp only [Bool.xor_self]
  exact flips_false y

theorem flips_comm (b b' : Fin (j + 1) → Varc D → Bool) (y : ArcPkt D j) :
    (flips b).act ((flips b').act y) = (flips b').act ((flips b).act y) := by
  rw [flips_act_flips, flips_act_flips]
  simp only [Bool.xor_comm]

theorem relabel_one (y : ArcPkt D j) : (relabel (Equiv.refl _)).act y = y := by
  ext c
  simp [act, relabel, signAt]

theorem relabel_act_relabel (π π' : Equiv.Perm (Fin (j + 1))) (y : ArcPkt D j) :
    (relabel π').act ((relabel π).act y) = (relabel (π.trans π')).act y := by
  ext c
  simp [act, relabel, signAt]
  rfl

/-- **Conjugating the summands commutes with relabelling** (the flags are relabelled). -/
theorem relabel_act_flips (π : Equiv.Perm (Fin (j + 1))) (b b' : Fin (j + 1) → Varc D → Bool)
    (h : ∀ t v, b' t v = b (π t) v) (y : ArcPkt D j) :
    (relabel π).act ((flips b').act y) = (flips b).act ((relabel π).act y) := by
  ext c
  simp only [act, relabel, flips, signAt, PiLp.toLp_apply, Bool.false_eq_true, false_and,
    if_false, Finset.prod_const_one, one_mul]
  change (∏ t, _) * y _ = (∏ t, _) * y (c ∘ π)
  congr 1
  simp only [h, Function.comp_apply]
  exact Fintype.prod_equiv π _ _ fun t => rfl

theorem norm_flips_act (b : Fin (j + 1) → Varc D → Bool) (y : ArcPkt D j) :
    ‖(flips b).act y‖ = ‖y‖ :=
  (flips b).norm_act y

end ArcReading

open ArcReading

/-! ### Identifications with the model and their flags -/

section Flag

variable {M : Type} [Monoid M] [TopologicalSpace M]

/-- **`ψ'` reads the log-shell as `ψ`, up to the flag `b`**: identically (`b = false`) or with
the automorphism of order 2 (`b = true`). -/
def FlagRel (ψ ψ' : M ≃ₜ* orhdC) (b : Bool) : Prop :=
  ∀ p : ArcLogShell M, ArcLogShell.map ψ' p =
    cond b (ArcLogShell.conj (ArcLogShell.map ψ p)) (ArcLogShell.map ψ p)

theorem flagRel_refl (ψ : M ≃ₜ* orhdC) : FlagRel ψ ψ false := fun _ => rfl

theorem FlagRel.symm {ψ ψ' : M ≃ₜ* orhdC} {b : Bool} (h : FlagRel ψ ψ' b) : FlagRel ψ' ψ b := by
  intro p
  cases b
  · exact (h p).symm
  · change _ = ArcLogShell.conj _
    rw [h p]
    exact (ArcLogShell.conj_conj _).symm

theorem FlagRel.trans {ψ ψ' ψ'' : M ≃ₜ* orhdC} {b b' : Bool} (h : FlagRel ψ ψ' b)
    (h' : FlagRel ψ' ψ'' b') : FlagRel ψ ψ'' (b ^^ b') := by
  intro p
  rw [h' p, h p]
  cases b <;> cases b' <;> simp [ArcLogShell.conj_conj]

/-- **Any two identifications are related by a flag** (from WP-A2's `ArcLogShell.map_eq_or`:
an automorphism of `O^▷_ℂ` acts on the log-shell trivially or by the automorphism of order 2). -/
theorem exists_flagRel (ψ ψ' : M ≃ₜ* orhdC) : ∃ b, FlagRel ψ ψ' b := by
  have key : ∀ p : ArcLogShell M, ArcLogShell.map ψ' p =
      ArcLogShell.map (ψ.symm.trans ψ') (ArcLogShell.map ψ p) := by
    intro p
    rw [← ArcLogShell.map_trans]
    congr 1
    ext x
    simp
  rcases ArcLogShell.map_eq_or (ψ.symm.trans ψ') with h | h
  · exact ⟨false, fun p => by rw [key, h]; rfl⟩
  · exact ⟨true, fun p => by rw [key, h]; rfl⟩

/-- The point of the log-shell of `O^▷_ℂ` with coordinate `i` (`|i| = 1 ≤ π`). -/
def pointI : ArcLogShell orhdC :=
  ArcLogShell.equivClosedBall.symm ⟨Complex.I, by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_I]
    linarith [Real.pi_gt_three]⟩

theorem conj_pointI_ne : ArcLogShell.conj pointI ≠ pointI := by
  intro h
  have h' := congrArg (fun q => (ArcLogShell.equivClosedBall q : ℂ)) h
  simp only [ArcLogShell.conj_equivClosedBall, pointI, Equiv.apply_symm_apply,
    Complex.conj_I] at h'
  have := congrArg Complex.im h'
  simp at this
  linarith

/-- **The flag relating two identifications is unique** (the automorphism of order 2 is not the
identity on the log-shell of `O^▷_ℂ`). -/
theorem FlagRel.unique {ψ ψ' : M ≃ₜ* orhdC} {b b' : Bool} (h : FlagRel ψ ψ' b)
    (h' : FlagRel ψ ψ' b') : b = b' := by
  have hq : ArcLogShell.map ψ (ArcLogShell.map ψ.symm pointI) = pointI := by
    rw [← ArcLogShell.map_trans]
    convert ArcLogShell.map_refl pointI using 2
    ext x
    simp
  have e := (h (ArcLogShell.map ψ.symm pointI)).symm.trans (h' _)
  rw [hq] at e
  cases b <;> cases b'
  · rfl
  · exact absurd e.symm conj_pointI_ne
  · exact absurd e conj_pointI_ne
  · rfl

theorem FlagRel.comp_left {N : Type} [Monoid N] [TopologicalSpace N] (e : N ≃ₜ* M)
    {ψ ψ' : M ≃ₜ* orhdC} {b : Bool} (h : FlagRel ψ ψ' b) :
    FlagRel (e.trans ψ) (e.trans ψ') b := by
  intro p
  rw [ArcLogShell.map_trans, ArcLogShell.map_trans]
  exact h _

/-- **The coordinate `z/π` of a point of the log-shell read through `ψ`** (`log(D⊢_v) ≅ ℂ`,
the coordinate of `ArcPacket.lean`). -/
def arcRead (ψ : M ≃ₜ* orhdC) (p : ArcLogShell M) : ℂ :=
  (ArcLogShell.equivClosedBall (ArcLogShell.map ψ p) : ℂ) / Real.pi

theorem arcRead_conj (ψ : M ≃ₜ* orhdC) (p : ArcLogShell M) :
    arcRead ψ (ArcLogShell.conj p) = (starRingEnd ℂ) (arcRead ψ p) := by
  simp only [arcRead, ArcLogShell.map_conj, ArcLogShell.conj_equivClosedBall, map_div₀,
    Complex.conj_ofReal]

theorem FlagRel.arcRead {ψ ψ' : M ≃ₜ* orhdC} {b : Bool} (h : FlagRel ψ ψ' b)
    (p : ArcLogShell M) :
    LogShell.arcRead ψ' p = if b then (starRingEnd ℂ) (LogShell.arcRead ψ p)
      else LogShell.arcRead ψ p := by
  unfold LogShell.arcRead
  rw [h p]
  cases b
  · rfl
  · simp only [cond_true, if_true, ArcLogShell.conj_equivClosedBall, map_div₀,
      Complex.conj_ofReal]

/-- **A log-shell point has coordinate of absolute value `≤ 1`** (the log-shell is the closed
disc of radius `π`, WP-A2's `equivClosedBall`). -/
theorem norm_arcRead_le (ψ : M ≃ₜ* orhdC) (p : ArcLogShell M) : ‖arcRead ψ p‖ ≤ 1 := by
  have h := (ArcLogShell.equivClosedBall (ArcLogShell.map ψ p)).2
  rw [Metric.mem_closedBall, dist_zero_right] at h
  rw [arcRead, norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    div_le_one Real.pi_pos]
  exact h

end Flag

/-! ### The archimedean packet of a capsule -/

/-- **The identifications of the factors of the capsule `j`** of `P` at `V^arc` with the model:
isomorphisms of topological monoids `C(P_{j,t,v}) ≃ O^▷_ℂ`. -/
abbrev ArcFrames (P : Input D) (j : Fin (lstar D + 1)) : Type :=
  ∀ (t : Fin (j + 1)) (v : Varc D), ((P.obj j t).arc v).T.M ≃ₜ* orhdC

/-- `ψ'` differs from `ψ` by the flags `b` on every summand. -/
def FramesRel {P : Input D} {j : Fin (lstar D + 1)} (ψ ψ' : ArcFrames P j)
    (b : Fin (j + 1) → Varc D → Bool) : Prop :=
  ∀ t v, FlagRel (ψ t v) (ψ' t v) (b t v)

theorem exists_framesRel {P : Input D} {j : Fin (lstar D + 1)} (ψ ψ' : ArcFrames P j) :
    ∃ b, FramesRel ψ ψ' b :=
  ⟨fun t v => (exists_flagRel (ψ t v) (ψ' t v)).choose,
    fun t v => (exists_flagRel (ψ t v) (ψ' t v)).choose_spec⟩

/-- Some identifications (they exist since `C(P_{j,t,v}) ≅ O^▷_ℂ`). -/
def someArcFrames (P : Input D) (j : Fin (lstar D + 1)) : ArcFrames P j :=
  fun t v => ((P.obj j t).arc v).T.iso_orhd.some

/-- **The archimedean tensor packet `log(S_j; P_∞) = ⊗_{t ≤ j} ⊕_{v ∈ V^arc} log(P_{j,t,v})` of
the capsule `j` of `P`** (IUT III, Proposition 3.2 at `v_ℚ = ∞`): the elements of the model packet
`ArcPkt D j` read through every family of identifications, compatibly with the changes of
identifications (`flips`). -/
def ArcPacket (P : Input D) (j : Fin (lstar D + 1)) : Type :=
  {F : ArcFrames P j → ArcPkt D j // ∀ ψ ψ' b, FramesRel ψ ψ' b → F ψ' = (flips b).act (F ψ)}

namespace ArcPacket

variable {P Q R : Input D} {j : Fin (lstar D + 1)}

/-- **Reading an element of the packet through the identifications `ψ`.** -/
def eval (ψ : ArcFrames P j) (s : ArcPacket P j) : ArcPkt D j := s.1 ψ

theorem ext {s s' : ArcPacket P j} (ψ : ArcFrames P j) (h : s.eval ψ = s'.eval ψ) :
    s = s' := by
  refine Subtype.ext (funext fun ψ' => ?_)
  obtain ⟨b, hb⟩ := exists_framesRel ψ ψ'
  rw [s.2 ψ ψ' b hb, s'.2 ψ ψ' b hb]
  exact congrArg _ h

theorem eval_of_rel {ψ ψ' : ArcFrames P j} {b} (h : FramesRel ψ ψ' b) (s : ArcPacket P j) :
    s.eval ψ' = (flips b).act (s.eval ψ) :=
  s.2 ψ ψ' b h

/-- **The element read as `y` through `ψ`.** -/
def mkAt (ψ : ArcFrames P j) (y : ArcPkt D j) : ArcPacket P j :=
  ⟨fun ψ' => (flips (exists_framesRel ψ ψ').choose).act y, by
    intro ψ₁ ψ₂ b hb
    have hspec₁ := (exists_framesRel ψ ψ₁).choose_spec
    have hspec₂ := (exists_framesRel ψ ψ₂).choose_spec
    change (flips _).act y = _
    rw [flips_act_flips]
    exact congrArg (fun c => (flips c).act y) (funext fun t => funext fun v => by
      rw [Bool.xor_comm]
      exact FlagRel.unique (hspec₂ t v) ((hspec₁ t v).trans (hb t v)))⟩

theorem eval_mkAt (ψ : ArcFrames P j) (y : ArcPkt D j) : (mkAt ψ y).eval ψ = y := by
  change (flips (exists_framesRel ψ ψ).choose).act y = y
  rw [show (exists_framesRel ψ ψ).choose = fun _ _ => false from funext fun t => funext fun v =>
    ((exists_framesRel ψ ψ).choose_spec t v).unique (flagRel_refl _)]
  exact flips_false y

theorem mkAt_eval (ψ : ArcFrames P j) (s : ArcPacket P j) : mkAt ψ (s.eval ψ) = s :=
  ext ψ (eval_mkAt ψ _)

/-- **Reading through `ψ` is a bijection** `log(S_j; P_∞) ≃ ArcPkt D j` (proved). -/
def modelEquiv (ψ : ArcFrames P j) : ArcPacket P j ≃ ArcPkt D j :=
  ⟨eval ψ, mkAt ψ, mkAt_eval ψ, eval_mkAt ψ⟩

/-! ### Transport along isomorphisms of processions (Ind1) -/

/-- **The identifications pulled back along `f`**: the factor `t` of `P` is identified through
the component `f_{j,t,v} : C(P_{j,t,v}) ≃ C(Q_{j,π t,v})` of `f` at `v ∈ V^arc`. -/
def pullFrames (f : P ⟶ Q) (j : Fin (lstar D + 1)) (ψ : ArcFrames Q j) : ArcFrames P j :=
  fun t v => (((Procession.Hom.iso f j t).hom : (P.obj j t).IsoClass _).2 v).e.trans
    (ψ (Procession.Hom.perm f j t) v)

theorem framesRel_pull (f : P ⟶ Q) {ψ ψ' : ArcFrames Q j} {b} (h : FramesRel ψ ψ' b) :
    FramesRel (pullFrames f j ψ) (pullFrames f j ψ') fun t v => b (Procession.Hom.perm f j t) v :=
  fun _ v => (h _ v).comp_left _

/-- **The transport of the archimedean packet along an isomorphism `f : P ⟶ Q` of
processions**: read through `ψ`, the element `f_*(s)` is `s` read through the pulled-back
identifications, with the factors relabelled by the label bijection `π` of `f`. -/
def map (f : P ⟶ Q) (j : Fin (lstar D + 1)) (s : ArcPacket P j) : ArcPacket Q j :=
  ⟨fun ψ => (relabel (Procession.Hom.perm f j)).act (s.1 (pullFrames f j ψ)), fun _ _ b hb =>
    (congrArg (relabel (Procession.Hom.perm f j)).act (s.2 _ _ _ (framesRel_pull f hb))).trans
      (relabel_act_flips _ b _ (fun _ _ => rfl) _)⟩

theorem eval_map (f : P ⟶ Q) (ψ : ArcFrames Q j) (s : ArcPacket P j) :
    (map f j s).eval ψ = (relabel (Procession.Hom.perm f j)).act (s.eval (pullFrames f j ψ)) :=
  rfl

theorem map_id (s : ArcPacket P j) : map (𝟙 P) j s = s := by
  refine Subtype.ext (funext fun ψ => ?_)
  change (relabel (Equiv.refl _)).act (s.1 (pullFrames (𝟙 P) j ψ)) = s.1 ψ
  rw [relabel_one]
  congr 1

theorem map_comp (f : P ⟶ Q) (g : Q ⟶ R) (s : ArcPacket P j) :
    map (f ≫ g) j s = map g j (map f j s) := by
  refine Subtype.ext (funext fun ψ => ?_)
  change (relabel ((Procession.Hom.perm f j).trans (Procession.Hom.perm g j))).act
      (s.1 (pullFrames (f ≫ g) j ψ)) =
    (relabel (Procession.Hom.perm g j)).act ((relabel (Procession.Hom.perm f j)).act
      (s.1 (pullFrames f j (pullFrames g j ψ))))
  rw [relabel_act_relabel]
  congr 2

theorem map_inv_map (f : P ⟶ Q) (s : ArcPacket Q j) : map f j (map (inv f) j s) = s := by
  rw [← map_comp, IsIso.inv_hom_id, map_id]

theorem map_surjective (f : P ⟶ Q) : Function.Surjective (map f j) :=
  fun s => ⟨_, map_inv_map f s⟩

theorem map_injective (f : P ⟶ Q) : Function.Injective (map f j) := by
  intro s s' h
  have := congrArg (map (inv f) j) h
  rwa [← map_comp, ← map_comp, IsIso.hom_inv_id, map_id, map_id] at this

end ArcPacket

/-! ### The `ℤ/2`-copies of (Ind2) -/

/-- **The flags of `β ∈ Ind2At P` on the capsule `j`**: `true` at `(t, v)` iff the copy
`β_{j,t,v} ∈ ℤ/2` at the summand `v` of the factor `t` is the generator. -/
def ind2Flags {P : Input D} (β : Ind2At P) (j : Fin (lstar D + 1)) :
    Fin (j + 1) → Varc D → Bool :=
  fun t v => decide (Multiplicative.toAdd ((β j t : IsmFull (P.obj j t)).2 v) ≠ 0)

theorem ind2Flags_one (P : Input D) (j : Fin (lstar D + 1)) :
    ind2Flags (1 : Ind2At P) j = fun _ _ => false := by
  funext t v
  simp [ind2Flags]
  rfl

theorem decide_add_ne_zero (a b : ZMod 2) :
    decide (a + b ≠ 0) = (decide (a ≠ 0) ^^ decide (b ≠ 0)) := by
  revert a b
  decide

theorem ind2Flags_mul {P : Input D} (β γ : Ind2At P) (j : Fin (lstar D + 1)) :
    ind2Flags (β * γ) j = fun t v => ind2Flags β j t v ^^ ind2Flags γ j t v := by
  funext t v
  exact decide_add_ne_zero _ _

namespace ArcPacket

variable {P Q : Input D} {j : Fin (lstar D + 1)}

/-- **The action of the (Ind2)-group on the archimedean packet**: the copies of `ℤ/2` act as
complex conjugation on the corresponding summands `log(P_{j,t,v})` (read through any
identification; well defined since conjugations of different summands commute). -/
instance (P : Input D) (j : Fin (lstar D + 1)) : MulAction (Ind2At P) (ArcPacket P j) where
  smul β s := ⟨fun ψ => (flips (ind2Flags β j)).act (s.1 ψ), by
    intro ψ ψ' b hb
    change (flips _).act (s.1 ψ') = (flips b).act ((flips _).act (s.1 ψ))
    rw [s.2 _ _ _ hb]
    exact flips_comm _ _ _⟩
  one_smul s := Subtype.ext (funext fun ψ => by
    change (flips (ind2Flags 1 j)).act (s.1 ψ) = s.1 ψ
    rw [ind2Flags_one]
    exact flips_false _)
  mul_smul β γ s := Subtype.ext (funext fun ψ => by
    change (flips (ind2Flags (β * γ) j)).act (s.1 ψ) =
      (flips (ind2Flags β j)).act ((flips (ind2Flags γ j)).act (s.1 ψ))
    rw [flips_act_flips, ind2Flags_mul])

theorem eval_smul (β : Ind2At P) (ψ : ArcFrames P j) (s : ArcPacket P j) :
    (β • s).eval ψ = (flips (ind2Flags β j)).act (s.eval ψ) :=
  rfl

/-- **The transport is (Ind2)-equivariant** (proved): `f_*(β · s) = (Ind2At.map f β) · f_*(s)`.
The copy at `Q_{j,s}` of `Ind2At.map f β` is the copy at `P_{j,π⁻¹ s}` of `β` (`IsmFull.map` is
the identity on the `ℤ/2`-factors), and conjugating summands commutes with relabelling. -/
theorem map_smul (f : P ⟶ Q) (β : Ind2At P) (s : ArcPacket P j) :
    map f j (β • s) = Ind2At.map f β • map f j s := by
  refine Subtype.ext (funext fun ψ => ?_)
  change (relabel (Procession.Hom.perm f j)).act
      ((flips (ind2Flags β j)).act (s.1 (pullFrames f j ψ))) =
    (flips (ind2Flags (Ind2At.map f β) j)).act
      ((relabel (Procession.Hom.perm f j)).act (s.1 (pullFrames f j ψ)))
  refine relabel_act_flips _ _ _ (fun t v => ?_) _
  change ind2Flags β j t v = ind2Flags β j ((Procession.Hom.perm f j).symm
    (Procession.Hom.perm f j t)) v
  rw [Equiv.symm_apply_apply]

theorem _root_.Set.mem_image_inv_smul_iff {G α : Type*} [Group G] [MulAction G α] (g : G)
    (A : Set α) (a : α) : a ∈ (fun b => g⁻¹ • b) '' A ↔ g • a ∈ A :=
  ⟨by rintro ⟨b, hb, rfl⟩; rwa [smul_inv_smul], fun h => ⟨g • a, h, inv_smul_smul g a⟩⟩

/-- The transport of regions commutes with the (Ind2)-action (form used for volume functions). -/
theorem image_inv_smul_preimage_map (f : P ⟶ Q) (β : Ind2At P) (T : Set (ArcPacket Q j)) :
    (fun s => β⁻¹ • s) '' (map f j ⁻¹' T) =
      map f j ⁻¹' ((fun s => (Ind2At.map f β)⁻¹ • s) '' T) := by
  ext s
  rw [Set.mem_image_inv_smul_iff, Set.mem_preimage, Set.mem_preimage,
    Set.mem_image_inv_smul_iff, map_smul]

theorem smul_injective (β : Ind2At P) : Function.Injective fun s : ArcPacket P j => β • s :=
  MulAction.injective β

end ArcPacket

/-! ### Elementary tensors of log-shell points -/

/-- **The elementary tensor `⊗_t (x_{j,t,v})_{v ∈ V^arc}`** of the archimedean log-shell points
of `x ∈ ∏_{j,t,v} 𝓘(P_{j,t,v})` (WP-A2's `ArcLogShell`), an element of `log(S_j; P_∞)`: read
through `ψ` it is `arcTprod` of the coordinates `arcRead ψ_{t,v} x_{j,t,v}`. -/
def arcElem {P : Input D} (x : (capsuleShells D).obj P) (j : Fin (lstar D + 1)) :
    ArcPacket P j :=
  ⟨fun ψ => arcTprod fun t v => arcRead (ψ t v) ((x j t : (stripShells D).obj _).2 v),
    fun ψ _ b hb => (congrArg arcTprod (funext fun t => funext fun v => (hb t v).arcRead _)).trans
      (act_arcTprod (flips b) fun t v =>
        arcRead (ψ t v) ((x j t : (stripShells D).obj _).2 v)).symm⟩

/-- **The action of `ℤ/2` on the packet is the one induced by its action on the log-shells**
(proved; WP-A2's `ArcLogShell.act`, read as complex conjugation through every identification,
`conj_equivClosedBall`): `arcElem (β · x) = β · arcElem x`. -/
theorem arcElem_smul {P : Input D} (β : Ind2At P) (x : (capsuleShells D).obj P)
    (j : Fin (lstar D + 1)) : arcElem (β • x) j = β • arcElem x j := by
  refine Subtype.ext (funext fun ψ => ?_)
  have h2 : (β • arcElem x j).1 ψ = (flips (ind2Flags β j)).act ((arcElem x j).1 ψ) := rfl
  have h1 : (arcElem (β • x) j).1 ψ = arcTprod fun t v =>
      arcRead (ψ t v) (((β • x) j t : (stripShells D).obj _).2 v) := rfl
  rw [h1, h2]
  refine (congrArg arcTprod (funext fun t => funext fun v => ?_)).trans
    (act_arcTprod (flips (ind2Flags β j)) fun t v =>
      arcRead (ψ t v) ((x j t : (stripShells D).obj _).2 v)).symm
  change arcRead (ψ t v) (ArcLogShell.act ((β j t : IsmFull (P.obj j t)).2 v)
    ((x j t : (stripShells D).obj _).2 v)) = _
  simp only [ArcReading.readFactors, flips, ind2Flags, ArcLogShell.act]
  by_cases h : Multiplicative.toAdd ((β j t : IsmFull (P.obj j t)).2 v) = 0
  · simp [h]
    rfl
  · simp [h, arcRead_conj]
    rfl

/-! ### The integral structure and the log-volumes of the genuine packet -/

variable (P : Input D) (j : Fin (lstar D + 1))

/-- **The integral structure `I(S_j; P_∞)`** (IUT III, Prop. 3.2 (ii) at `v_ℚ = ∞`): the elements
whose reading through every identification lies in the closed unit ball of the tensor product
Hermitian metric (`arcIntegral`). -/
def arcIntegralAt : Set (ArcPacket P j) := {s | ∀ ψ, s.eval ψ ∈ arcIntegral D j}

variable {P j}

theorem mem_arcIntegral_flips (b : Fin (j + 1) → Varc D → Bool) (y : ArcPkt D j) :
    (flips b).act y ∈ arcIntegral D j ↔ y ∈ arcIntegral D j := by
  simp only [arcIntegral, Metric.mem_closedBall, dist_zero_right, norm_flips_act]

/-- One identification suffices (proved: the changes of identification are isometries). -/
theorem mem_arcIntegralAt_iff (ψ : ArcFrames P j) (s : ArcPacket P j) :
    s ∈ arcIntegralAt P j ↔ s.eval ψ ∈ arcIntegral D j := by
  refine ⟨fun h => h ψ, fun h ψ' => ?_⟩
  obtain ⟨b, hb⟩ := exists_framesRel ψ ψ'
  rw [ArcPacket.eval_of_rel hb, mem_arcIntegral_flips]
  exact h

theorem eval_image_arcIntegralAt (ψ : ArcFrames P j) :
    ArcPacket.eval ψ '' arcIntegralAt P j = arcIntegral D j := by
  ext y
  refine ⟨?_, fun hy => ⟨ArcPacket.mkAt ψ y, ?_, ArcPacket.eval_mkAt ψ y⟩⟩
  · rintro ⟨s, hs, rfl⟩
    exact hs ψ
  · rw [mem_arcIntegralAt_iff ψ, ArcPacket.eval_mkAt]
    exact hy

/-- **`ℤ/2` fixes the integral structure** (proved): `β · s ∈ I ↔ s ∈ I`. -/
theorem smul_mem_arcIntegralAt (β : Ind2At P) (s : ArcPacket P j) :
    β • s ∈ arcIntegralAt P j ↔ s ∈ arcIntegralAt P j := by
  let ψ := someArcFrames P j
  rw [mem_arcIntegralAt_iff ψ, mem_arcIntegralAt_iff ψ, ArcPacket.eval_smul,
    mem_arcIntegral_flips]

theorem _root_.Set.image_smul_eq_of_forall {G α : Type*} [Group G] [MulAction G α] {A : Set α}
    (hA : ∀ (g : G) a, g • a ∈ A ↔ a ∈ A) (g : G) : (fun a => g • a) '' A = A := by
  ext a
  refine ⟨?_, fun ha => ⟨g⁻¹ • a, (hA g _).1 (by rwa [smul_inv_smul]), smul_inv_smul g a⟩⟩
  rintro ⟨a', ha', rfl⟩
  exact (hA g a').2 ha'

theorem smul_arcIntegralAt (β : Ind2At P) :
    (fun s => β • s) '' arcIntegralAt P j = arcIntegralAt P j :=
  Set.image_smul_eq_of_forall (fun g s => smul_mem_arcIntegralAt g s) β

theorem map_mem_arcIntegralAt {Q : Input D} (f : P ⟶ Q) (s : ArcPacket P j) :
    ArcPacket.map f j s ∈ arcIntegralAt Q j ↔ s ∈ arcIntegralAt P j := by
  let ψ := someArcFrames Q j
  rw [mem_arcIntegralAt_iff ψ, mem_arcIntegralAt_iff (ArcPacket.pullFrames f j ψ),
    ArcPacket.eval_map]
  simp only [arcIntegral, Metric.mem_closedBall, dist_zero_right, ArcReading.norm_act]

/-- **The integral structures are natural** (proved). -/
theorem map_image_arcIntegralAt {Q : Input D} (f : P ⟶ Q) :
    ArcPacket.map f j '' arcIntegralAt P j = arcIntegralAt Q j := by
  ext s
  refine ⟨?_, fun hs => ⟨ArcPacket.map (inv f) j s, ?_, ArcPacket.map_inv_map f s⟩⟩
  · rintro ⟨s', hs', rfl⟩
    exact (map_mem_arcIntegralAt f s').2 hs'
  · rw [← map_mem_arcIntegralAt f, ArcPacket.map_inv_map]
    exact hs

variable (P j) in
/-- **The packet-normalised log-volume of a region of `log(S_j; P_∞)`** (IUT III, Prop. 3.9 (i),
(ii) at `v_ℚ = ∞`): WP-ARC2's `arcPacketVol` of its reading through some identifications. The
value does not depend on them (`arcPacketVolAt_eq`). -/
def arcPacketVolAt (S : Set (ArcPacket P j)) : ℝ :=
  arcPacketVol D j (ArcPacket.eval (someArcFrames P j) '' S)

theorem eval_image_of_rel {ψ ψ' : ArcFrames P j} {b} (h : FramesRel ψ ψ' b)
    (S : Set (ArcPacket P j)) :
    ArcPacket.eval ψ' '' S = (flips b).act '' (ArcPacket.eval ψ '' S) := by
  rw [Set.image_image]
  exact Set.image_congr fun s _ => ArcPacket.eval_of_rel h s

/-- **The log-volume is independent of the identifications** (proved, WP-ARC2's
`ArcReading.arcPacketVol_act`). -/
theorem arcPacketVolAt_eq (ψ : ArcFrames P j) (S : Set (ArcPacket P j)) :
    arcPacketVolAt P j S = arcPacketVol D j (ArcPacket.eval ψ '' S) := by
  obtain ⟨b, hb⟩ := exists_framesRel (someArcFrames P j) ψ
  rw [eval_image_of_rel hb, ArcReading.arcPacketVol_act]
  rfl

/-- `μ^log(I(S_j; P_∞)) = 0`. **By definition** (the normalisation of WP-ARC2). -/
theorem arcPacketVolAt_arcIntegralAt : arcPacketVolAt P j (arcIntegralAt P j) = 0 := by
  rw [arcPacketVolAt, eval_image_arcIntegralAt]
  exact arcPacketVol_arcIntegral _

/-- **The (Ind2)-invariance of the archimedean log-volume** (proved; IUT III, Prop. 3.9 (i) at
`∞` for the `ℤ/2`-copies): `μ^log(β · S) = μ^log(S)`. -/
theorem arcPacketVolAt_smul (β : Ind2At P) (S : Set (ArcPacket P j)) :
    arcPacketVolAt P j ((fun s => β • s) '' S) = arcPacketVolAt P j S := by
  unfold arcPacketVolAt
  have h : ArcPacket.eval (someArcFrames P j) '' ((fun s => β • s) '' S) =
      (flips (ind2Flags β j)).act '' (ArcPacket.eval (someArcFrames P j) '' S) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun s _ => ArcPacket.eval_smul β _ s
  rw [h]
  exact ArcReading.arcPacketVol_act (flips (ind2Flags β j)) _

/-- **The archimedean log-volume is natural** (proved; invariance under relabelling, WP-ARC2's
`ArcReading.arcPacketVol_act`). -/
theorem arcPacketVolAt_map {Q : Input D} (f : P ⟶ Q) (S : Set (ArcPacket P j)) :
    arcPacketVolAt Q j (ArcPacket.map f j '' S) = arcPacketVolAt P j S := by
  let ψ := someArcFrames Q j
  have h : ArcPacket.eval ψ '' (ArcPacket.map f j '' S) =
      (relabel (Procession.Hom.perm f j)).act ''
        (ArcPacket.eval (ArcPacket.pullFrames f j ψ) '' S) := by
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun s _ => ArcPacket.eval_map f ψ s
  rw [arcPacketVolAt_eq ψ, arcPacketVolAt_eq (ArcPacket.pullFrames f j ψ), h]
  exact ArcReading.arcPacketVol_act (relabel (Procession.Hom.perm f j)) _

variable (P) in
/-- **The procession-normalised log-volume at `v_ℚ = ∞`** of regions of the genuine packets:
the average over the capsules of `arcPacketVolAt` (WP-ARC2's `arcProcVol` of the readings). -/
def arcProcVolAt (S : ∀ j : Fin (lstar D + 1), Set (ArcPacket P j)) : ℝ :=
  (∑ j : Fin (lstar D + 1), arcPacketVolAt P j (S j)) / (lstar D + 1 : ℕ)

theorem arcProcVolAt_eq_arcProcVol (S : ∀ j : Fin (lstar D + 1), Set (ArcPacket P j)) :
    arcProcVolAt P S = arcProcVol D fun j => ArcPacket.eval (someArcFrames P j) '' S j :=
  rfl

/-- **The (Ind2)-invariance of the procession-normalised archimedean log-volume** (proved). -/
theorem arcProcVolAt_smul (β : Ind2At P) (S : ∀ j : Fin (lstar D + 1), Set (ArcPacket P j)) :
    arcProcVolAt P (fun j => (fun s => β • s) '' S j) = arcProcVolAt P S := by
  simp only [arcProcVolAt, arcPacketVolAt_smul]

/-- **Naturality of the procession-normalised archimedean log-volume** (proved). -/
theorem arcProcVolAt_map {Q : Input D} (f : P ⟶ Q)
    (S : ∀ j : Fin (lstar D + 1), Set (ArcPacket P j)) :
    arcProcVolAt Q (fun j => ArcPacket.map f j '' S j) = arcProcVolAt P S := by
  simp only [arcProcVolAt, arcPacketVolAt_map]

/-! ### Label-indexed positions read through all identifications -/

section Positions

variable {j : Fin (lstar D + 1)}

/-- A label-indexed family `A t ⊆ ArcPkt D j` of model positions is **stable** if it is closed
under complex conjugation of any summands and moved to `A (π t)` by the relabelling `π`. -/
def PosStable (A : Fin (j + 1) → Set (ArcPkt D j)) : Prop :=
  (∀ b t y, y ∈ A t → (flips b).act y ∈ A t) ∧
    ∀ π t y, y ∈ A t → (relabel π).act y ∈ A (π t)

variable (P) in
/-- **The positions `A t`, read through all identifications**: the elements of `log(S_j; P_∞)`
whose reading through some identifications lies in `A t`. -/
def posAt (A : Fin (j + 1) → Set (ArcPkt D j)) (t : Fin (j + 1)) : Set (ArcPacket P j) :=
  {s | ∃ ψ, s.eval ψ ∈ A t}

theorem mem_posAt_iff {A : Fin (j + 1) → Set (ArcPkt D j)} (hA : PosStable A)
    (ψ : ArcFrames P j) (t : Fin (j + 1)) (s : ArcPacket P j) :
    s ∈ posAt P A t ↔ s.eval ψ ∈ A t := by
  refine ⟨fun ⟨ψ', h⟩ => ?_, fun h => ⟨ψ, h⟩⟩
  obtain ⟨b, hb⟩ := exists_framesRel ψ' ψ
  rw [ArcPacket.eval_of_rel hb]
  exact hA.1 b t _ h

/-- **The `ℤ/2`-copies fix the positions** (proved: the positions are read through all
identifications, so they are closed under the conjugation of summands). -/
theorem smul_mem_posAt {A : Fin (j + 1) → Set (ArcPkt D j)} (hA : PosStable A) (β : Ind2At P)
    (t : Fin (j + 1)) (s : ArcPacket P j) : β • s ∈ posAt P A t ↔ s ∈ posAt P A t := by
  let ψ := someArcFrames P j
  rw [mem_posAt_iff hA ψ, mem_posAt_iff hA ψ, ArcPacket.eval_smul]
  refine ⟨fun h => ?_, hA.1 _ t _⟩
  have := hA.1 (ind2Flags β j) t _ h
  rwa [flips_act_flips_self] at this

theorem smul_posAt {A : Fin (j + 1) → Set (ArcPkt D j)} (hA : PosStable A) (β : Ind2At P)
    (t : Fin (j + 1)) : (fun s => β • s) '' posAt P A t = posAt P A t :=
  Set.image_smul_eq_of_forall (fun g s => smul_mem_posAt hA g t s) β

theorem map_mem_posAt {Q : Input D} {A : Fin (j + 1) → Set (ArcPkt D j)} (hA : PosStable A)
    (f : P ⟶ Q) (t : Fin (j + 1)) (s : ArcPacket P j) :
    ArcPacket.map f j s ∈ posAt Q A (Procession.Hom.perm f j t) ↔ s ∈ posAt P A t := by
  let ψ := someArcFrames Q j
  rw [mem_posAt_iff hA ψ, mem_posAt_iff hA (ArcPacket.pullFrames f j ψ), ArcPacket.eval_map]
  refine ⟨fun h => ?_, hA.2 _ t _⟩
  have := hA.2 (Procession.Hom.perm f j).symm _ _ h
  rwa [relabel_act_relabel, Equiv.symm_apply_apply, Equiv.self_trans_symm, relabel_one] at this

/-- **The positions read through all identifications are natural** (proved; the label `t` of `P`
goes to the label `π t` of `Q`). -/
theorem map_image_posAt {Q : Input D} {A : Fin (j + 1) → Set (ArcPkt D j)} (hA : PosStable A)
    (f : P ⟶ Q) (u : Fin (j + 1)) :
    ArcPacket.map f j '' posAt P A ((Procession.Hom.perm f j).symm u) = posAt Q A u := by
  ext s
  constructor
  · rintro ⟨s', hs', rfl⟩
    have := (map_mem_posAt hA f _ s').2 hs'
    rwa [Equiv.apply_symm_apply] at this
  · intro hs
    refine ⟨ArcPacket.map (inv f) j s, ?_, ArcPacket.map_inv_map f s⟩
    rw [← map_mem_posAt hA f, ArcPacket.map_inv_map, Equiv.apply_symm_apply]
    exact hs

end Positions

end Iut.Multiradial.LogShell
