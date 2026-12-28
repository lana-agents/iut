/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Global.KummerMMOD
import Iut.Multiradial.LogShell.ArcIsmPacket
import Iut.Multiradial.LogShell.IsmPacket
import Iut.Multiradial.LogShell.PacketIntegral
import Iut.Multiradial.MonoTheta.GaussSS

/-!
# The components of the raw output of IUT III, Theorem 3.11 (i) (MR30 WP-RAW, WP-RAW2/3/4)

IUT III, Theorem 3.11 (i) lists the data (a), (b), (c) of the multiradial representation, "regarded
up to the indeterminacies (Ind1), (Ind2)". This file builds, as functors on the input groupoid
`Input D` (processions of `D⊢`-prime-strips), the components of the raw output that the library
can compute from the input today, each with the section that the algorithm picks. `Main.lean`
assembles them into `raw D : RawOutput (Input D) LogShell.Ind2At`.

## The components, and what each depends on

* **(a), integral structures** (`shellsF`, datum `shellsRun`): `P ↦ Set (∏_{j,t,v} 𝓘(P_{j,t,v}))`,
  where `𝓘(P_{j,t,v})` is the mono-analytic log-shell of WP-A1 (`V^non`, in `k∼(G_v)`) and WP-A2
  (`V^arc`, the closed `π`-disc of `TM^⊢`) (`LogShell.capsuleShells`). The datum is the whole set,
  i.e. the log-shells themselves (`Set.univ`). The (Ind2)-group `Ind2At P` (independent copies of
  `Ism(P_{j,t,v})` and `ℤ/2`, one for each factor) acts by images (`capsuleShells_map_smul`).
  The datum is fixed by it, as in the paper (`Ism` preserves the log-shell); in Lean this holds
  by construction (the datum is the whole set). These are the *factors*; the tensor packets with
  their integral structures are the next component.
* **(a), integral structures of the tensor packets** (`integralF`, datum `integralRun`, WP-RAW2):
  `P ↦ ∏_{j,p} Set (I^ℚ(P_j)_p)` with `I^ℚ(P_j)_p = ⊗_{t ≤ j} ⊕_{v ∣ p} 𝓘^ℚ(P_{j,t,v})` WP-A3's
  `TensorPacket P j p`; the datum is the integral structure `I(P_j)_p` of IUT III, Proposition 3.2
  (ii) (`LogShell.packetIntegral`: read through any identifications it is the `ℤ_p`-span
  `⊗_t ⊕_v 𝓘_v`). Proved about this object: it spans the packet over `ℚ`
  (`exists_pow_smul_mem_packetIntegral`, so the packet *is* `I^ℚ`), its projection to each summand
  is `⊗_t 𝓘_{c t}` (`packetProj_image_modelLattice`), and it is natural
  (`TensorPacket.map_image_packetIntegral`). It depends on `P` only through the constituents
  `P_{j,t,v}`, `v ∣ p`, of the capsule `j` and the identifications `P_{j,t,v} ≌ B(G_v)⁰`. Places
  `V^non` only; the archimedean packets are the component `arcIntegralF` (WP-ARC).
* **(a), log-volumes** (`volF`, datum `volRun`): the function `(j, p, c, S) ↦ packetVol P j p c S`,
  the log-volume (IUT III, Proposition 3.9 (i)) of a region `S` of the tensor packet
  `⊗_{t ≤ j} ⊕_{v ∣ p} 𝓘^ℚ(P_{j,t,v})` of WP-A3 in the summand `⊗_t K_{c t}`. Places `V^non` only.
  Its naturality is WP-A3's `packetVol_map`, a proved theorem (invariance of the log-volume under
  the identifications `P_{j,t,v} ≌ B(G_v)⁰`, `packetVol_eq`).
* **(a), procession-normalised log-volumes** (`nvolF`, datum `nvolRun`, WP-RAW2): IUT III,
  Proposition 3.9 (i), (ii). The packet-normalised volume `packetNormVol μ j p S = ∑_c w(c) μ(c, S)`
  with the normalised weights `w(c) = ∏_t [(F_mod)_{c t} : ℚ_p]/[F_mod : ℚ]` of Remark 3.1.1 (ii)
  (`summandWeight`, summing to `1`), and its average over the capsules `j = 0, …, ℓ*`
  (`procNormVol`). Naturality is proved from that of `packetVol` (`procNormVol_map`: the weights
  are invariant under relabelling). The volume of `I(P_j)_p` is computed from `D`
  (`packetNormVol_packetIntegral`). Deviations: the functions are defined on all subsets (the paper
  uses nonempty compact open subsets, where the values are meaningful); `componentVol` is
  normalised by `μ^log(R_I) = 0` (WP-A3) rather than by the "adjustment" of Remark 3.9.1; places
  `V^non` only.
* **(b), Gaussian monoids** (`gaussF`, datum `gaussRun`): WP-B2b's semi-simplified, mono-analytic
  Gaussian monoid `Ψ^ss_gau(G_v) = diag(O^×_{k̄}(G_v)) × ℝ_{≥0} · (…, j² log p_v, …)` (IUT II
  Prop. 4.1 (iv), Cor. 4.5 (iv), (v)) at every `v ∈ V^non` and every component of every capsule
  (`MonoTheta.gaussSSProc`). The datum is its generator `(1, (j² log p_v)_j)` (`gaussGen`), which
  is fixed by `Aut(G_v)` (`gaussGen_fixed`), so it gives a natural section. **This is not the
  splitting monoid `Ψ^⊥_LGP` of IUT III, Prop. 3.5 (ii)(c)** asked for by Theorem 3.11 (i)(b): it
  is not a subset of the packets, it is at all of `V^non` rather than `V^bad`, its values are the
  formal `j² log p_v` (IUT II Prop. 4.1 (iv): "a formal symbol"), not theta values, and the log-link
  (the "L" of LGP) is not applied. The étale-like Gaussian monoids at `V^bad`
  (`MonoTheta/GaussMonoid.lean`) need the theta class and the evaluation sections of `Π_v` as
  inputs (WP-B0b, WP-B2a open); they are **not** part of the raw output. WP-RAW2 kept this: the
  theta class `thetaClassV` of the genuine `Π_v` (WP-B0c, PR #73, merged) exists only under the
  flagged hypothesis `ThetaYddCompatV` and is not used, and `Ψ^ss_gau` has no field
  values that could be placed into the packets (its values are formal symbols), so (b) is not
  embedded into the packets either. The splitting monoid `Ψ⊥_LGP` itself enters the raw output
  as the component (b') `splitPosF` (`RawSplit.lean`; since WP-PSI defined from the Kummer
  classes `PsiLGP.psiLGP`, `Multiradial/PsiLGP.lean`); `Ψ^ss_gau` is kept here because WP-K/WP-ii
  use `gaussRun`.
* **(a), archimedean packets** (`arcIntegralF`, datum `arcIntegralRun`, WP-ARC, WP-RAW4):
  `P ↦ ∏_j Set (log(S_j; P_∞))`, `log(S_j; P_∞) = ⊗_{t ≤ j} ⊕_{v ∈ V^arc} log(P_{j,t,v})` the
  genuine packet `LogShell.ArcPacket P j` of WP-RAW4 (the model packet `LogShell.ArcPkt D j`, a real
  Hilbert space, read through all identifications `C(P_{j,t,v}) ≃ O^▷_ℂ`, compatibly with the
  changes of identification, `LogShell/ArcIsmPacket.lean`); the datum is the closed unit ball of
  the tensor product Hermitian metric, the integral structure of IUT III, Prop. 3.2 (ii) at
  `v_ℚ = ∞` (`LogShell.arcIntegralAt`; the norm on elementary tensors is proved to be the product
  of the direct sum metrics, `norm_sq_arcTprod`). Naturality is proved
  (`LogShell.map_image_arcIntegralAt`). Until WP-RAW4 this component was the input-independent
  functor of the model coordinates, with naturality by construction.
* **(a), archimedean log-volumes** (`arcNvolF`, datum `arcNvolRun`, WP-ARC2, WP-RAW4): the
  procession-normalised log-volume at `v_ℚ = ∞` (WP-ARC2's `LogShell.arcProcVol`, IUT III,
  Prop. 3.9 (i), (ii)) of regions of the genuine packets (`LogShell.arcProcVolAt`, read through
  some identifications; independent of them, `LogShell.arcPacketVolAt_eq`); normalised by the
  mono-analytic integral structures (not by the local holomorphic ones, see
  `LogShell/ArcPacketVol.lean`). Naturality is proved (`LogShell.arcProcVolAt_map`).
* **(c), the number field** (`modF`, datum `modRun`): the input-independent functor with value
  `Set (∏_{w fin} K_w × ∏_{w arc} K_w)` and datum `M^⊛_MOD(∘D^⊚)` (WP-C2's `Global.MMODk` at the
  tautological `∘D^⊚`, i.e. the Kummer classes of `F_mod^×`, localised). It **does not depend on
  the input `P`** at all: the paper's (c) is a function of the D-Hodge theater, which is coric;
  the only dependence on `P` in the paper is the position of `M^⊛_MOD` inside
  `I^ℚ(S^±_{j+1}; D⊢_{V_ℚ})` (`Plans/MR30Phase1.md` §1); that position is the next component
  (WP-RAW2). One copy (not one per label `j`); the Frobenioids `F^⊛_MOD ≅ F^⊛_mod` of (c) are
  not part of the datum. The subset is the model's image of `F_mod^×` (WP-C2 "not done").
* **(c), inside the packets** (`modPosF`, datum `modPosRun`, WP-RAW2): for every capsule `j`,
  prime `p` and label `t ≤ j`, the positions of `M^⊛_MOD(∘D^⊚)` in the factor `t` of
  `I^ℚ(P_j)_p`, `x ↦ 1 ⊗ ⋯ ⊗ (x_v)_{v ∣ p} ⊗ ⋯ ⊗ 1` (IUT III, Proposition 3.10 (ii): the copy
  labelled `α` lies in `∏_v I^ℚ(A,α F_v)`), **read through all identifications** (the union over
  them: `Aut(G_v)` does not act on `K_v` by field automorphisms, so one identification would give
  a position depending on it). Naturality, with the relabelling of `t`, is proved
  (`modPosF_map_run`, from `reindex_modelModEmb`); the independence of the identifications holds
  by construction (it is the union over all of them). Theorem 3.11 (i)(c) uses the label `j`; all
  labels are kept because isomorphisms of processions permute the labels of a capsule. Finite
  places only.

* **(c), inside the archimedean packets** (`arcModPosF`, datum `arcModPosRun`, WP-RAW4): for
  every capsule `j` and label `t ≤ j`, the positions of `M^⊛_MOD(∘D^⊚)` in the factor `t` of
  `log(S_j; P_∞)`, `1 ⊗ ⋯ ⊗ (σ_v(x_v))_{v ∈ V^arc} ⊗ ⋯ ⊗ 1` (`arcModEmb`, coordinate `z/π`), read
  through all identifications and all continuous embeddings `σ_v : K_v → ℂ`. IUT III, Thm 3.11
  (i)(c) puts `M^⊛_MOD` into
  `I^ℚ(S^±_{j+1}; D⊢_{V_ℚ}) = ∏_{v_ℚ ∈ V_ℚ} I^ℚ(S^±_{j+1}; D⊢_{v_ℚ})`; this is the factor
  `v_ℚ = ∞`, (c') the factors `v_ℚ = p`. Independence of the identifications holds by
  construction (`arcModModel_stable`); only the relabelling in `arcModPosF_map_run` is a proof.

## The (Ind2)-action (WP-RAW3)

The (Ind2)-group `Ind2At P` acts on the log-shell component (a) (`shellsAct`) and, since WP-RAW3,
on the packet components (a''), (a'), (a'''), (c') through its action on the tensor packets
(`LogShell.ismPacket`, `LogShell/IsmPacket.lean`): the copy of `Ism(P_{j,t,v})` at the label `t`
and the place `v ∣ p`, read through an identification `P_{j,t,v} ≌ B(G_v)⁰`, acts `ℚ_p`-linearly
on the factor `K_v` through the same Kummer identification `𝒪^×(G_v) ⊗ ℚ ≅ K_v` as `kvAct`
(`LogShell.factorIsm`, from the comparison `unitsQToTilde` of `LogShell/IsmField.lean`). It acts on
regions by images (`integralAct`, `modPosAct`) and on volume functions by precomposition with
`β⁻¹` (`volAct`, `nvolAct`). The transports are equivariant (`integralF_map_smul`,
`volF_map_smul`, `nvolF_map_smul`, `modPosF_map_smul`, from `TensorPacket.map_ismPacket`).
Proved about the genuine packets:

* `smul_integralRun`: `Ism` fixes the integral structures `I(P_j)_p`;
* `smul_volRun`, `smul_nvolRun`: `Ism` fixes the packet log-volumes and the procession-normalised
  log-volumes (the (Ind2)-invariance under which IUT III, Theorem 3.11 (i), regards the data (a)
  with "the procession-normalized mono-analytic log-volumes of Proposition 3.9, (ii)"; not stated
  as a separate assertion in the paper).

The positions of `M^⊛_MOD` (c') are moved by `Ism` (they are a datum up to (Ind2), as in the
paper).

**The `ℤ/2`-copies at `V^arc` (WP-RAW4).** `Ind2At P` acts on the archimedean components (a_∞),
(a'''_∞), (c'_∞) through its `ℤ/2`-copies: the copy at the summand `v` of the factor `t` acts as
complex conjugation on `log(P_{j,t,v})` (`LogShell/ArcIsmPacket.lean`; it is the action induced by
WP-A2's action on the log-shells, `LogShell.arcElem_smul`). The transports are equivariant
(`arcIntegralF_map_smul`, `arcNvolF_map_smul`, `arcModPosF_map_smul`, from
`LogShell.ArcPacket.map_smul`). Proved: `smul_arcIntegralRun` (`ℤ/2` fixes `I(S_j; P_∞)`),
`smul_arcNvolRun` (the archimedean log-volumes are (Ind2)-invariant, IUT III Prop 3.9 (i), (ii) at
`∞`), `smul_arcModPosRun` (`ℤ/2` fixes the archimedean positions of `M^⊛_MOD`: they are read
through all identifications, so they are closed under conjugation of summands).
Only the `ℤ/2` of automorphisms of `C(P_{j,t,v})` acts, i.e. the angular inversion, which is
complex conjugation. The paper's poly-automorphism of IUT III Prop. 1.2 (vii) is the orbit under
independent `{±1}` on the radial and the angular factor, so the radial-sign and `−1` copies of
(Ind2) are not made to act (as in WP-A2's deviation note).

**Why (Ind2) acts trivially on (b) and (c).** The paper's (Ind2) acts on the summands of the
factors of the tensor packets `I^ℚ(S^±_{j+1}; D⊢_{v_ℚ})` (Thm 3.11 (i), (Ind2)); its (b) and (c)
are regarded "as a subset of" these packets (Thm 3.11 (i)(b), (c)) and are acted on only through
them. In `raw D` the subsets of the packets are the components (b') `splitPosF` (acted on by `Ism`
since WP-RAW3), (c') `modPosF` (`Ism`, WP-RAW3) and (c'_∞) `arcModPosF` (`ℤ/2`, WP-RAW4). The
components `gaussF` and `modF` are not subsets of the packets: `modF` is the abstract field
`M^⊛_MOD ⊆ ∏_v K_v` (a datum of the coric `D^⊚`, used by WP-MOD and WP-ii), on which no copy of
`Ism` or `ℤ/2` acts in the paper; `gaussF` is IUT II's `Ψ^ss_gau(G_v)`, not the paper's (b); its
unit part `O^×_{k̄}(G_v)` is not acted on by `Ism(G_v)` (which acts on `O^{×μ}(G_v)` only), and
it is kept because WP-K/WP-ii use `gaussRun`. So the (Ind2)-action on `gaussF`, `modF` is the
identity, and this is not where the formalisation of (b) falls short of the paper (the gaps of
(b) are listed above: the theta values, and the multiplicative action of `Ψ⊥_LGP` on
`∏_j I^ℚ(S_{j+1,j})`, which is not constructed).
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.Multiradial.LogShell Iut.Multiradial.MonoTheta Iut.LocalConstruct
open scoped Pointwise TensorProduct

namespace Raw

/-! ### Generic helpers -/

section Generic

variable {C : Type*} [Category C]

/-- **The product of two functors to types**, `P ↦ F₁(P) × F₂(P)`. -/
def pairF (F₁ F₂ : C ⥤ Type) : C ⥤ Type where
  obj P := F₁.obj P × F₂.obj P
  map f := TypeCat.ofHom fun x => (F₁.map f x.1, F₂.map f x.2)
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Functor.map_id_apply F₁ P x.1) (Functor.map_id_apply F₂ P x.2)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (Functor.map_comp_apply F₁ f g x.1) (Functor.map_comp_apply F₂ f g x.2)

theorem pairF_map_apply (F₁ F₂ : C ⥤ Type) {P Q : C} (f : P ⟶ Q) (x : (pairF F₁ F₂).obj P) :
    (pairF F₁ F₂).map f x = (F₁.map f x.1, F₂.map f x.2) := rfl

/-- **Subsets of a functor to types**, `P ↦ Set (F(P))`, transported by images. -/
def setF (F : C ⥤ Type) : C ⥤ Type where
  obj P := Set (F.obj P)
  map f := TypeCat.ofHom fun S => F.map f '' S
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro S
    change F.map (𝟙 P) '' S = S
    rw [show (F.map (𝟙 P) : F.obj P → F.obj P) = id from funext (Functor.map_id_apply F P),
      Set.image_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro S
    change F.map (f ≫ g) '' S = F.map g '' (F.map f '' S)
    rw [Set.image_image]
    exact Set.image_congr fun x _ => Functor.map_comp_apply F f g x

theorem setF_map_apply (F : C ⥤ Type) {P Q : C} (f : P ⟶ Q) (S : (setF F).obj P) :
    (setF F).map f S = F.map f '' S := rfl

/-- The functor with the fixed value `X` and identity transports. -/
def constF (X : Type) : C ⥤ Type where
  obj _ := X
  map _ := TypeCat.ofHom id

end Generic

/-- **A datum fixed by `Aut(G)` reads the same through every identification** (given the
reconstruction of self-equivalences of `B(G)⁰`, `OrbitEquivRecon`). -/
theorem shell_mk_fixed {G : Type} [Group G] [TopologicalSpace G] {S : Type} {A : AutAction G S}
    {X : Type} [Category.{0} X] (hr : OrbitEquivRecon G G) {x : S}
    (hx : ∀ σ, A.act σ x = x) (e e' : X ≌ OrbitObj G) :
    (Shell.mk e x : Shell A X) = Shell.mk e' x := by
  obtain ⟨σ, hσ⟩ := Shell.exists_mk_eq_mk_act (A := A) hr e e'
  rw [hσ, hx]

/-- **The transport of a fixed datum is the fixed datum.** -/
theorem shell_map_mk_fixed {G : Type} [Group G] [TopologicalSpace G] {S : Type}
    {A : AutAction G S} {X Y : Type} [Category.{0} X] [Category.{0} Y] (hr : OrbitEquivRecon G G)
    {x : S} (hx : ∀ σ, A.act σ x = x) (c : CatIsom X Y) (e : X ≌ OrbitObj G)
    (e' : Y ≌ OrbitObj G) : Shell.map c (Shell.mk e x : Shell A X) = Shell.mk e' x := by
  obtain ⟨f, rfl⟩ := CatIsom.mk_surjective c
  rw [Shell.map_mk, Shell.mapEquiv_mk]
  exact shell_mk_fixed hr hx _ _

variable (D : InitialThetaData.{0})

/-! ### (a) The integral structures of the capsules, with the (Ind2)-action -/

/-- **(a), the log-shells of the capsules as regions**: `P ↦ Set (∏_{j,t,v} 𝓘(P_{j,t,v}))`
(`LogShell.capsuleShells`, WP-A1 at `V^non`, WP-A2 at `V^arc`). -/
def shellsF : Input D ⥤ Type := setF (capsuleShells D)

/-- **The datum of (a)**: the whole log-shells `𝓘(P_{j,t,v})` (the integral structures
themselves, IUT III, Proposition 3.2 (ii) at the level of the factors). -/
def shellsRun (P : Input D) : (shellsF D).obj P := Set.univ

/-- The datum is natural. **Holds by construction**: the image of the whole set under a
bijection is the whole set. -/
theorem shellsF_map_run {P Q : Input D} (f : P ⟶ Q) :
    (shellsF D).map f (shellsRun D P) = shellsRun D Q := by
  change (capsuleShells D).map f '' Set.univ = Set.univ
  rw [Set.image_univ]
  refine Set.range_eq_univ.2 fun y => ⟨(capsuleShells D).map (inv f) y, ?_⟩
  rw [← Functor.map_comp_apply, IsIso.inv_hom_id, Functor.map_id_apply]

/-- **The (Ind2)-group `Ind2At P` acts on (a) by images.** -/
instance shellsAct (P : Input D) : MulAction (Ind2At P) ((shellsF D).obj P) :=
  inferInstanceAs (MulAction (Ind2At P) (Set ((capsuleShells D).obj P)))

theorem shells_smul_def {P : Input D} (β : Ind2At P) (S : (shellsF D).obj P) :
    β • S = (fun x : (capsuleShells D).obj P => β • x) '' S := rfl

/-- **The transport of (a) is (Ind2)-equivariant**, from `capsuleShells_map_smul` (WP-A3). -/
theorem shellsF_map_smul {P Q : Input D} (f : P ⟶ Q) (β : Ind2At P) (S : (shellsF D).obj P) :
    (shellsF D).map f (β • S) = Ind2At.map f β • (shellsF D).map f S := by
  change (capsuleShells D).map f '' ((fun x => β • x) '' S) =
    (fun x => Ind2At.map f β • x) '' ((capsuleShells D).map f '' S)
  rw [Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => capsuleShells_map_smul f β x

/-- **The datum of (a) is fixed by the (Ind2)-group.** **Holds by construction** (the datum is
the whole set, and the group acts by bijections). This matches the paper (`Ism` preserves the
log-shell), but the Lean statement does not use any property of `Ism`. -/
theorem smul_shellsRun {P : Input D} (β : Ind2At P) : β • shellsRun D P = shellsRun D P := by
  change (fun x => β • x) '' Set.univ = Set.univ
  rw [Set.image_univ]
  exact Set.range_eq_univ.2 fun y => ⟨β⁻¹ • y, smul_inv_smul β y⟩

/-! ### (a) The log-volumes of the tensor packets -/

/-- The type of log-volume functions on the tensor packets of `P`:
`(j, p, c, S) ↦ μ(S)` for a region `S` of `⊗_{t ≤ j} ⊕_{v ∣ p} 𝓘^ℚ(P_{j,t,v})` and a choice `c`
of the summand `⊗_t K_{c t}`. -/
def VolData (P : Input D) : Type :=
  ∀ (j : Fin (lstar D + 1)) (p : Nat.Primes), (Fin (j + 1) → Vp D p) →
    Set (TensorPacket P j p) → ℝ

/-- **(a), the log-volumes as a functor**: a volume function on the packets of `P` is transported
to `Q` along `f : P ⟶ Q` by `(f_* μ)(c, S) = μ(c ∘ π, f⁻¹ S)` (`π` the label bijection of `f`). -/
def volF : Input D ⥤ Type where
  obj P := VolData D P
  map f := TypeCat.ofHom fun μ j p c S =>
    μ j p (c ∘ Procession.Hom.perm f j) (TensorPacket.map f j p ⁻¹' S)
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro μ
    funext j p c S
    change μ j p (c ∘ Equiv.refl _) (TensorPacket.map (𝟙 P) j p ⁻¹' S) = μ j p c S
    have h : ∀ x, TensorPacket.map (𝟙 P) j p x = x := TensorPacket.map_id_apply j p
    congr 1
    ext x
    rw [Set.mem_preimage, h]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro μ
    funext j p c S
    change μ j p (c ∘ (Procession.Hom.perm f j).trans (Procession.Hom.perm g j))
        (TensorPacket.map (f ≫ g) j p ⁻¹' S) =
      μ j p ((c ∘ Procession.Hom.perm g j) ∘ Procession.Hom.perm f j)
        (TensorPacket.map f j p ⁻¹' (TensorPacket.map g j p ⁻¹' S))
    have h : ∀ x, TensorPacket.map (f ≫ g) j p x =
        TensorPacket.map g j p (TensorPacket.map f j p x) := TensorPacket.map_comp_apply f g j p
    congr 1
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, h]

/-- **The datum of (a), log-volumes**: WP-A3's `packetVol` (IUT III, Proposition 3.9 (i)). -/
def volRun (P : Input D) : (volF D).obj P := fun j p c S => packetVol P j p c S

/-- **The log-volumes are natural** in isomorphisms of processions. This is WP-A3's
`packetVol_map` (a proved theorem: the log-volume is invariant under relabelling and under all
identifications `P_{j,t,v} ≌ B(G_v)⁰`), not a definitional identity. -/
theorem volF_map_run {P Q : Input D} (f : P ⟶ Q) : (volF D).map f (volRun D P) = volRun D Q := by
  funext j p c S
  change packetVol P j p (c ∘ Procession.Hom.perm f j) (TensorPacket.map f j p ⁻¹' S) =
    packetVol Q j p c S
  have h := packetVol_map f j p (c ∘ Procession.Hom.perm f j) (TensorPacket.map f j p ⁻¹' S)
  rw [Set.image_preimage_eq S (TensorPacket.map_surjective f j p)] at h
  rw [← h]
  congr 1
  funext t
  simp

/-! ### (b) The semi-simplified Gaussian monoids -/

section Gauss

variable (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (J : Type) (wt : J → ℕ)

/-- **The generator of `Ψ^ss_gau(G)`**: `(1, (…, wt(j)² log p_G, …))`, the image of
`(1, 1 · log(p)·log(Θ))` under the formal evaluation. -/
def gaussGen : gaussSS G J wt :=
  ⟨(fun _ => 1, Multiplicative.ofAdd (gaussVec G J wt)), ⟨1, rfl⟩, 1, by simp⟩

theorem gaussGen_eq_formalEval :
    gaussGen G J wt = formalEval G J wt (1, Multiplicative.ofAdd 1) :=
  Subtype.ext (Prod.ext rfl (by
    change Multiplicative.ofAdd (gaussVec G J wt) =
      Multiplicative.ofAdd (((1 : NNReal) : ℝ) • gaussVec G J wt)
    rw [NNReal.coe_one, one_smul]))

/-- **The generator is fixed by `Aut(G)`** (`unitsBarMap σ 1 = 1`; the real factor is
group-theoretic). -/
theorem gaussGen_fixed (σ : G ≃ₜ* G) : (gaussSSAct G J wt).act σ (gaussGen G J wt) =
    gaussGen G J wt :=
  Subtype.ext (Prod.ext (funext fun _ => map_one (unitsBarMap σ)) rfl)

end Gauss

/-- **(b), the semi-simplified Gaussian monoids of the strips of the capsules**
(`MonoTheta.gaussSSProc`, WP-B2b): `P ↦ ∏_{j,t} ∏_{v ∈ V^non} Ψ^ss_gau(P_{j,t,v})`. -/
def gaussF : Input D ⥤ Type := gaussSSProc D

/-- **The datum of (b)**: the generator `(1, (…, j² log p_v, …))` of `Ψ^ss_gau(P_{j,t,v})`, read
through any identification `P_{j,t,v} ≌ B(G_v)⁰` (it does not depend on it,
`shell_mk_fixed`). -/
def gaussRun (P : Input D) : (gaussF D).obj P := fun j t v =>
  Shell.mk ((P.obj j t).non.comp v).equiv_model.some (gaussGen (Gv D v) (Fin (lstar D)) (gaussWt D))

/-- The datum of (b) is natural, because the generator is fixed by `Aut(G_v)`
(`gaussGen_fixed`) and every identification gives the same reading (`shell_mk_fixed`, from the
reconstruction of `B(G_v)⁰`, [Mzk2] Prop. 3.2, `orbitEquivRecon_of_profinite`). -/
theorem gaussF_map_run {P Q : Input D} (f : P ⟶ Q) : (gaussF D).map f (gaussRun D P) =
    gaussRun D Q := by
  funext j s v
  exact shell_map_mk_fixed orbitEquivRecon_of_profinite
    (gaussGen_fixed (Gv D v) (Fin (lstar D)) (gaussWt D)) _ _ _

/-! ### (c) The number field `M^⊛_MOD` -/

/-- The ambient of `M^⊛_MOD`: `∏_{w ∈ V^non} K_w × ∏_{w ∈ V^arc} K_w`. -/
abbrev ModAmbient : Type :=
  (∀ w : FinitePlace (Iut.HodgeTheater.Fmod D), Iut.HodgeTheater.Kfin D w) ×
    (∀ w : InfinitePlace (Iut.HodgeTheater.Fmod D), Iut.HodgeTheater.Karc D w)

/-- **(c), the number field**: the functor with fixed value `Set (ModAmbient D)` (the datum
does not depend on the input, see the module docstring). -/
def modF : Input D ⥤ Type := constF (Set (ModAmbient D))

/-- **The datum of (c)**: `M^⊛_MOD(∘D^⊚) ⊆ ∏_{v ∈ V} K_v` (WP-C2's `Global.MMODk` at the
tautological `∘D^⊚`). -/
def modRun (_P : Input D) : (modF D).obj _P := Global.MMODk (DCircCat.ofThetaData D)

/-- The datum of (c) is natural: **holds by construction** (fixed value, the same datum for
every input). -/
theorem modF_map_run {P Q : Input D} (f : P ⟶ Q) : (modF D).map f (modRun D P) = modRun D Q :=
  rfl

/-! ### (a) The integral structures `I ⊆ I^ℚ` of the tensor packets (WP-RAW2) -/

/-- **(a), regions of the tensor packets**: `P ↦ ∏_{j, p} Set (I^ℚ(P_j)_p)`, transported by
images (`I^ℚ(P_j)_p = TensorPacket P j p`, the `ℚ`-span of `I(P_j)_p`,
`exists_pow_smul_mem_packetIntegral`). -/
def integralF : Input D ⥤ Type where
  obj P := ∀ (j : Fin (lstar D + 1)) (p : Nat.Primes), Set (TensorPacket P j p)
  map f := TypeCat.ofHom fun S j p => TensorPacket.map f j p '' S j p
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro S
    funext j p
    change TensorPacket.map (𝟙 P) j p '' S j p = S j p
    rw [show (TensorPacket.map (𝟙 P) j p : _ → _) = id from funext (TensorPacket.map_id_apply j p),
      Set.image_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro S
    funext j p
    change TensorPacket.map (f ≫ g) j p '' S j p =
      TensorPacket.map g j p '' (TensorPacket.map f j p '' S j p)
    rw [Set.image_image]
    exact Set.image_congr fun x _ => TensorPacket.map_comp_apply f g j p x

/-- **The datum of (a), integral structures**: `I(P_j)_p ⊆ I^ℚ(P_j)_p` for every capsule `j` and
prime `p` (IUT III, Proposition 3.2 (ii); `LogShell.packetIntegral`). -/
def integralRun (P : Input D) : (integralF D).obj P := fun j p => packetIntegral P j p

/-- **The integral structures are natural** (`TensorPacket.map_image_packetIntegral`: the lattice
`⊗_t ⊕_v 𝓘_v` is stable under relabelling, `reindex_mem_modelLattice`; independence of the
identifications holds by construction, `packetIntegral` being the union over all of them, as for
`modPosRun`; `Aut(G_v)`-stability is what makes each reading exactly the lattice,
`reading_packetIntegral`). -/
theorem integralF_map_run {P Q : Input D} (f : P ⟶ Q) :
    (integralF D).map f (integralRun D P) = integralRun D Q := by
  funext j p
  exact TensorPacket.map_image_packetIntegral f j p

/-! ### (a) The packet- and procession-normalised log-volumes (WP-RAW2) -/

variable {D} in
/-- **The packet-normalised log-volume** (IUT III, Proposition 3.9 (i), (ii); Remark 3.1.1 (ii))
of a region `S` of `I^ℚ(P_j)_p`, from a family `μ` of log-volumes of the summands:
`∑_c w(c) · μ(c, S)` with the normalised weights `w(c) = summandWeight c` (they sum to `1`,
`sum_summandWeight`). -/
def packetNormVol {P : Input D} (μ : VolData D P) (j : Fin (lstar D + 1)) (p : Nat.Primes)
    (S : Set (TensorPacket P j p)) : ℝ :=
  ∑ c : Fin (j + 1) → Vp D p, summandWeight c * μ j p c S

variable {D} in
/-- **The procession-normalised log-volume** (IUT III, Proposition 3.9 (i), (ii)): the average
over the capsules `j = 0, …, ℓ*` of the packet-normalised log-volumes ("normalize by taking the
average, over the various capsules under consideration"). -/
def procNormVol {P : Input D} (μ : VolData D P) (p : Nat.Primes)
    (S : ∀ j : Fin (lstar D + 1), Set (TensorPacket P j p)) : ℝ :=
  (∑ j, packetNormVol μ j p (S j)) / (lstar D + 1 : ℕ)

/-- **(a), procession-normalised log-volume functions**:
`P ↦ (p ↦ (∏_j Set (I^ℚ(P_j)_p) → ℝ))`, transported by preimages. -/
def nvolF : Input D ⥤ Type where
  obj P := ∀ p : Nat.Primes, (∀ j : Fin (lstar D + 1), Set (TensorPacket P j p)) → ℝ
  map f := TypeCat.ofHom fun ν p S => ν p fun j => TensorPacket.map f j p ⁻¹' S j
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro ν
    funext p S
    change ν p (fun j => TensorPacket.map (𝟙 P) j p ⁻¹' S j) = ν p S
    congr 1
    funext j
    ext x
    rw [Set.mem_preimage, TensorPacket.map_id_apply]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro ν
    funext p S
    change ν p (fun j => TensorPacket.map (f ≫ g) j p ⁻¹' S j) =
      ν p (fun j => TensorPacket.map f j p ⁻¹' (TensorPacket.map g j p ⁻¹' S j))
    congr 1
    funext j
    ext x
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, TensorPacket.map_comp_apply]

/-- **The normalised log-volumes commute with the transport**: normalising the transported
volume function is transporting the normalised one (reindexing of the summands `c ↦ c ∘ π`,
which preserves the weights, `summandWeight_comp`). -/
theorem procNormVol_map {P Q : Input D} (f : P ⟶ Q) (μ : VolData D P) :
    procNormVol ((volF D).map f μ) = (nvolF D).map f (procNormVol μ) := by
  funext p S
  change (∑ j, packetNormVol ((volF D).map f μ) j p (S j)) / _ =
    (∑ j, packetNormVol μ j p (TensorPacket.map f j p ⁻¹' S j)) / _
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Fintype.sum_equiv ((Procession.Hom.perm f j).symm.arrowCongr (Equiv.refl _)) _ _
    fun c => ?_
  change summandWeight c * μ j p (c ∘ Procession.Hom.perm f j) _ =
    summandWeight (c ∘ _) * μ j p (c ∘ _) _
  rw [Equiv.symm_symm, summandWeight_comp]

/-- **The datum of (a), procession-normalised log-volumes**: `procNormVol` of WP-A3's packet
log-volumes `packetVol`. -/
def nvolRun (P : Input D) : (nvolF D).obj P := procNormVol (volRun D P)

/-- The procession-normalised log-volumes are natural (from `procNormVol_map` and the naturality
of the packet log-volumes, `volF_map_run`, i.e. WP-A3's `packetVol_map`). -/
theorem nvolF_map_run {P Q : Input D} (f : P ⟶ Q) :
    (nvolF D).map f (nvolRun D P) = nvolRun D Q := by
  rw [nvolRun, ← procNormVol_map, volF_map_run]
  rfl

/-- **The packet-normalised log-volume of the integral structure** `I(P_j)_p`: the weighted sum
`∑_c w(c) · μ^log(⊗_t 𝓘_{c t})` of the concrete log-volumes of the tensor products of the
log-shells (`packetVol_packetIntegral`), a number computed from `D` that does not depend on `P`
(cf. IUT III, Remark 3.9.1 (i): these log-volumes may be computed "entirely in terms of the given
initial Θ-data"). -/
theorem packetNormVol_packetIntegral (P : Input D) (j : Fin (lstar D + 1)) (p : Nat.Primes) :
    packetNormVol (volRun D P) j p (packetIntegral P j p) =
      ∑ c : Fin (j + 1) → Vp D p, summandWeight c *
        componentVol (.finite p) (fun t => placeOf (c t).1)
          (tensorLogShell p fun t => placeOf (c t).1) :=
  Finset.sum_congr rfl fun c _ => by rw [volRun, packetVol_packetIntegral]

/-! ### (c) The number field inside the tensor packets (WP-RAW2) -/

variable {D} in
/-- The `p`-component `(x_v)_{v ∣ p} ∈ ⊕_{v ∣ p} K_v` of `x ∈ ∏_{w fin} K_w × ∏_{w arc} K_w`. -/
def locAt (p : Nat.Primes) (x : ModAmbient D) : ∀ v : Vp D p, Factor D.Kt p (placeOf v.1) :=
  fun v => factorMk p (placeOf v.1) (x.1 v.1)

variable {D} in
/-- **The model embedding of the label `t`**: `x ↦ 1 ⊗ ⋯ ⊗ (x_v)_{v ∣ p} ⊗ ⋯ ⊗ 1` (the factor `t`),
`∏_v K_v → ⊗_{t' ≤ j} ⊕_{v ∣ p} K_v`. Its image of a number field is the copy labelled `t`
inside `I^ℚ(^A F_v)` of IUT III, Proposition 3.10 (ii) ("`(†M^⊛_MOD)_α ⊆ ∏_v I^ℚ(A,α F_v)`"). -/
def modelModEmb (j : ℕ) (p : Nat.Primes) (t : Fin (j + 1)) (x : ModAmbient D) :
    ⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1) :=
  PiTensorProduct.tprod ℚ_[p] fun u => if u = t then locAt p x else 1

theorem reindex_modelModEmb (j : ℕ) (p : Nat.Primes) (π : Fin (j + 1) ≃ Fin (j + 1))
    (t : Fin (j + 1)) (x : ModAmbient D) :
    PiTensorProduct.reindex ℚ_[p] (fun _ => ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) π
      (modelModEmb j p t x) = modelModEmb j p (π t) x := by
  rw [modelModEmb, PiTensorProduct.reindex_tprod, modelModEmb]
  congr 1
  funext u
  simp only [Equiv.symm_apply_eq]

/-- **(c), label-indexed regions of the tensor packets**:
`P ↦ ∏_{j,p} (Fin (j+1) → Set (I^ℚ(P_j)_p))`,
transported by images, with the relabelling of `t`. -/
def modPosF : Input D ⥤ Type where
  obj P := ∀ (j : Fin (lstar D + 1)) (p : Nat.Primes), Fin (j + 1) → Set (TensorPacket P j p)
  map f := TypeCat.ofHom fun S j p s =>
    TensorPacket.map f j p '' S j p ((Procession.Hom.perm f j).symm s)
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro S
    funext j p s
    change TensorPacket.map (𝟙 P) j p '' S j p s = S j p s
    rw [show (TensorPacket.map (𝟙 P) j p : _ → _) = id from funext (TensorPacket.map_id_apply j p),
      Set.image_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro S
    funext j p s
    change TensorPacket.map (f ≫ g) j p ''
        S j p ((Procession.Hom.perm f j).symm ((Procession.Hom.perm g j).symm s)) =
      TensorPacket.map g j p '' (TensorPacket.map f j p ''
        S j p ((Procession.Hom.perm f j).symm ((Procession.Hom.perm g j).symm s)))
    rw [Set.image_image]
    exact Set.image_congr fun x _ => TensorPacket.map_comp_apply f g j p x

/-- **The datum of (c) inside the packets**: for every capsule `j`, prime `p` and label `t ≤ j`,
the positions of `M^⊛_MOD(∘D^⊚)` (WP-C2's `Global.MMODk`) in the factor `t` of `I^ℚ(P_j)_p`
(`modelModEmb`), **read through all identifications** `P_{j,t',v} ≌ B(G_v)⁰`: the classes
`[(e, 1 ⊗ ⋯ ⊗ x_p ⊗ ⋯ ⊗ 1)]` for all `e` and all `x ∈ M^⊛_MOD`.

The union over the identifications is needed: `Aut(G_v)` acts on `K_v` through the Kummer
identification (`kvAct`), not by field automorphisms, so a single identification would give a
position that depends on it. The union is the orbit of one position under `∏_{t,v} Aut(G_v)`.
The paper puts the field into the packets "via the natural poly-isomorphisms" `I^ℚ(D⊢_v) ⥲
I^ℚ(F_v)` (IUT III, Theorem 3.11 (i)(b), (c)), i.e. up to the same indeterminacy. This depends
on `P` only through the constituents `P_{j,t',v}` (`v ∣ p`) of the capsule `j`; the field itself
is the input-independent datum `Raw.modRun`. -/
def modPosRun (P : Input D) : (modPosF D).obj P := fun j p t =>
  {s | ∃ (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p)),
    ∃ x ∈ Global.MMODk (DCircCat.ofThetaData D), s = Packet.mk e (modelModEmb j p t x)}

theorem modPos_map_subset {P Q : Input D} (f : P ⟶ Q) (j : Fin (lstar D + 1)) (p : Nat.Primes)
    (s : Fin (j + 1)) :
    TensorPacket.map f j p '' modPosRun D P j p ((Procession.Hom.perm f j).symm s) ⊆
      modPosRun D Q j p s := by
  rintro _ ⟨_, ⟨e, x, hx, rfl⟩, rfl⟩
  refine ⟨fun s v => (isoAtClass f j p s v).out.symm.trans (e _ v), x, hx, ?_⟩
  change Packet.mk _ (PiTensorProduct.reindex ℚ_[p] _ (Procession.Hom.perm f j)
    (modelModEmb j p ((Procession.Hom.perm f j).symm s) x)) = _
  rw [reindex_modelModEmb, Equiv.apply_symm_apply]

/-- **The positions of `M^⊛_MOD` in the packets are natural** (with the relabelling of the
factors). Proved from `reindex_modelModEmb`; the invariance under the identifications holds by
construction (the datum is the union over all of them). -/
theorem modPosF_map_run {P Q : Input D} (f : P ⟶ Q) :
    (modPosF D).map f (modPosRun D P) = modPosRun D Q := by
  funext j p s
  refine (modPos_map_subset D f j p s).antisymm fun y hy => ?_
  refine ⟨TensorPacket.map (inv f) j p y, ?_, ?_⟩
  · have h := modPos_map_subset D (inv f) j p ((Procession.Hom.perm f j).symm s)
    have hperm : (Procession.Hom.perm (inv f) j).symm ((Procession.Hom.perm f j).symm s) = s := by
      have h1 : (Procession.Hom.perm (inv f) j).trans (Procession.Hom.perm f j) =
          Equiv.refl _ :=
        congrArg (fun g => Procession.Hom.perm g j) (IsIso.inv_hom_id f)
      rw [← Equiv.symm_trans_apply, h1]
      rfl
    rw [hperm] at h
    exact h ⟨y, hy, rfl⟩
  · rw [← TensorPacket.map_comp_apply, IsIso.inv_hom_id, TensorPacket.map_id_apply]

/-! ### (a) The integral structures of the archimedean tensor packets (WP-ARC, WP-RAW4) -/

/-- **(a), regions of the archimedean tensor packets**: `P ↦ ∏_j Set (log(S_j; P_∞))`, with
`log(S_j; P_∞) = ⊗_{t ≤ j} ⊕_{v ∈ V^arc} log(P_{j,t,v})` WP-RAW4's genuine packet
`LogShell.ArcPacket P j` (elements of the model packet `ArcPkt D j` read through all identifications
`C(P_{j,t,v}) ≃ O^▷_ℂ`, compatibly with the changes of identification); transported along
isomorphisms of processions by images under `LogShell.ArcPacket.map` (pull back the identifications
along the `V^arc`-components of `f`, relabel the factors). Since WP-RAW4 it depends on `P` (until
WP-RAW4 it was the input-independent functor of the model coordinates). -/
def arcIntegralF : Input D ⥤ Type where
  obj P := ∀ j : Fin (lstar D + 1), Set (LogShell.ArcPacket P j)
  map f := TypeCat.ofHom fun S j => LogShell.ArcPacket.map f j '' S j
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro S
    funext j
    change LogShell.ArcPacket.map (𝟙 P) j '' S j = S j
    simp only [LogShell.ArcPacket.map_id, Set.image_id']
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro S
    funext j
    change LogShell.ArcPacket.map (f ≫ g) j '' S j =
      LogShell.ArcPacket.map g j '' (LogShell.ArcPacket.map f j '' S j)
    rw [Set.image_image]
    simp only [LogShell.ArcPacket.map_comp]

/-- **The datum**: the integral structures `I(S_j; P_∞)` (closed unit balls of the tensor product
Hermitian metrics, IUT III, Prop. 3.2 (ii) at `v_ℚ = ∞`, read through any identification;
`LogShell.arcIntegralAt`). -/
def arcIntegralRun (P : Input D) : (arcIntegralF D).obj P := fun j => LogShell.arcIntegralAt P j

/-- **The archimedean integral structures are natural** (proved,
`LogShell.map_image_arcIntegralAt`: relabelling and changes of identification are isometries). -/
theorem arcIntegralF_map_run {P Q : Input D} (f : P ⟶ Q) :
    (arcIntegralF D).map f (arcIntegralRun D P) = arcIntegralRun D Q :=
  funext fun _ => LogShell.map_image_arcIntegralAt f

/-! ### (a) The procession-normalised log-volumes of the archimedean packets (WP-ARC2, WP-RAW4) -/

/-- **(a), procession-normalised log-volume functions at `v_ℚ = ∞`**:
`P ↦ (∏_j Set (log(S_j; P_∞)) → ℝ)` on the genuine packets (as `arcIntegralF`), transported by
precomposition with the preimages under `LogShell.ArcPacket.map`. -/
def arcNvolF : Input D ⥤ Type where
  obj P := (∀ j : Fin (lstar D + 1), Set (LogShell.ArcPacket P j)) → ℝ
  map f := TypeCat.ofHom fun μ S => μ fun j => LogShell.ArcPacket.map f j ⁻¹' S j
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro μ
    funext S
    change μ (fun j => LogShell.ArcPacket.map (𝟙 P) j ⁻¹' S j) = μ S
    congr 1
    funext j
    ext s
    rw [Set.mem_preimage, LogShell.ArcPacket.map_id]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro μ
    funext S
    change μ (fun j => LogShell.ArcPacket.map (f ≫ g) j ⁻¹' S j) =
      μ (fun j => LogShell.ArcPacket.map f j ⁻¹' (LogShell.ArcPacket.map g j ⁻¹' S j))
    congr 1
    funext j
    ext s
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, LogShell.ArcPacket.map_comp]

/-- **The datum**: the procession-normalised log-volume at `v_ℚ = ∞` of the genuine packets
(IUT III, Prop. 3.9 (i), (ii); `LogShell.arcProcVolAt`, WP-ARC2's `arcProcVol` of the readings
through some identifications, independent of them, `LogShell.arcPacketVolAt_eq`). Proved about
`arcProcVol` (`LogShell/ArcPacketVol.lean`): the packet-normalisation (`arcProcVol_smul`),
invariance under every change of identifications (`ArcReading.arcPacketVol_act`) and under `−1`
(`arcPacketVol_neg`). Its value on the integral structures is `0` **by definition**
(`LogShell.arcPacketVolAt_arcIntegralAt`). -/
def arcNvolRun (P : Input D) : (arcNvolF D).obj P := LogShell.arcProcVolAt P

/-- **The archimedean log-volumes are natural** (proved, `LogShell.arcProcVolAt_map`: invariance
under relabelling, WP-ARC2's `ArcReading.arcPacketVol_act`). -/
theorem arcNvolF_map_run {P Q : Input D} (f : P ⟶ Q) :
    (arcNvolF D).map f (arcNvolRun D P) = arcNvolRun D Q := by
  funext S
  change LogShell.arcProcVolAt P (fun j => LogShell.ArcPacket.map f j ⁻¹' S j) =
    LogShell.arcProcVolAt Q S
  rw [← LogShell.arcProcVolAt_map f]
  congr 1
  funext j
  exact Set.image_preimage_eq _ (LogShell.ArcPacket.map_surjective f)

/-! ### (c) The positions of `M^⊛_MOD` in the archimedean packets (WP-RAW4) -/

/-- **The position of `x ∈ ∏_{v ∈ V^arc} K_v` in the factor `t`** of the model archimedean packet,
through embeddings `σ_v : K_v → ℂ`: `1 ⊗ ⋯ ⊗ (σ_v(x_v))_v ⊗ ⋯ ⊗ 1` in the coordinate `z/π` of
`LogShell/ArcPacket.lean` (the log-shell is the closed `π`-disc, `I_v = π · O_{K_v}`, so `1 ∈ K_v`
has coordinate `1/π`). The identification of `log(D⊢_v) = ℝ × log(C^×)` with `K_v` is WP-A2's
`ArcLogShell.equivClosedBall` (`(x, φ_c) ↦ x + i c`) composed with `σ_v`. -/
def arcModEmb {j : ℕ} (σ : ∀ v : Varc D, Iut.HodgeTheater.Karc D v →+* ℂ) (t : Fin (j + 1))
    (x : ∀ v : Varc D, Iut.HodgeTheater.Karc D v) : Fin (j + 1) → Varc D → ℂ :=
  fun u v => if u = t then σ v (x v) / Real.pi else 1 / Real.pi

/-- **The model positions of `M^⊛_MOD(∘D^⊚)` in the factor `t` of the archimedean packet**: the
elementary tensors `arcModEmb σ t x` for all `x ∈ M^⊛_MOD` (its `V^arc`-components) and all
continuous embeddings `σ_v : K_v → ℂ`. -/
def arcModModel (j : Fin (lstar D + 1)) (t : Fin (j + 1)) : Set (ArcPkt D j) :=
  {y | ∃ σ : ∀ v : Varc D, Iut.HodgeTheater.Karc D v →+* ℂ, (∀ v, Continuous (σ v)) ∧
    ∃ x ∈ Global.MMODk (DCircCat.ofThetaData D), y = arcTprod (arcModEmb D σ t x.2)}

/-- **The model positions are stable** (proved): conjugating a summand replaces `σ_v` by its
complex conjugate (again a continuous embedding; `1/π` is real), relabelling moves the label. -/
theorem arcModModel_stable (j : Fin (lstar D + 1)) : PosStable (arcModModel D j) := by
  refine ⟨?_, ?_⟩
  · rintro b t _ ⟨σ, hσ, x, hx, rfl⟩
    refine ⟨fun v => if b t v then (starRingEnd ℂ).comp (σ v) else σ v, fun v => ?_, x, hx, ?_⟩
    · by_cases hb : b t v
      · simp only [hb, if_true]
        exact Complex.continuous_conj.comp (hσ v)
      · simp only [hb]
        exact hσ v
    · rw [ArcReading.act_arcTprod]
      congr 1
      funext u v
      simp only [ArcReading.readFactors, ArcReading.flips, arcModEmb, Equiv.refl_symm,
        Equiv.refl_apply]
      by_cases hu : u = t
      · subst hu
        by_cases hb : b u v <;> simp [hb, map_div₀, Complex.conj_ofReal]
      · by_cases hb : b u v <;> simp [hu, hb, Complex.conj_ofReal]
  · rintro π t _ ⟨σ, hσ, x, hx, rfl⟩
    refine ⟨σ, hσ, x, hx, ?_⟩
    rw [ArcReading.act_arcTprod]
    congr 1
    funext u v
    simp only [ArcReading.readFactors, ArcReading.relabel, arcModEmb, Bool.false_eq_true,
      if_false, Equiv.symm_apply_eq]

/-- **(c), label-indexed regions of the archimedean packets**:
`P ↦ ∏_j (Fin (j+1) → Set (log(S_j; P_∞)))`, transported by images with the relabelling of the
labels (as `modPosF` at `V^non`). -/
def arcModPosF : Input D ⥤ Type where
  obj P := ∀ j : Fin (lstar D + 1), Fin (j + 1) → Set (LogShell.ArcPacket P j)
  map f := TypeCat.ofHom fun S j s =>
    LogShell.ArcPacket.map f j '' S j ((Procession.Hom.perm f j).symm s)
  map_id P := by
    apply ConcreteCategory.hom_ext
    intro S
    funext j s
    change LogShell.ArcPacket.map (𝟙 P) j '' S j s = S j s
    simp only [LogShell.ArcPacket.map_id, Set.image_id']
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro S
    funext j s
    change LogShell.ArcPacket.map (f ≫ g) j ''
        S j ((Procession.Hom.perm f j).symm ((Procession.Hom.perm g j).symm s)) =
      LogShell.ArcPacket.map g j '' (LogShell.ArcPacket.map f j ''
        S j ((Procession.Hom.perm f j).symm ((Procession.Hom.perm g j).symm s)))
    rw [Set.image_image]
    simp only [LogShell.ArcPacket.map_comp]

/-- **The datum of (c) inside the archimedean packets** (IUT III, Thm 3.11 (i)(c): "the number
field `M^⊛_MOD ⊆ I^ℚ(S^±_{j+1}; D⊢_{V_ℚ}) = ∏_{v_ℚ ∈ V_ℚ} I^ℚ(S^±_{j+1}; D⊢_{v_ℚ})`", the factor
`v_ℚ = ∞`): for every capsule `j` and label `t ≤ j`, the positions of `M^⊛_MOD(∘D^⊚)` in the factor
`t` of `log(S_j; P_∞)`, **read through all identifications** `C(P_{j,t',v}) ≃ O^▷_ℂ` and all
continuous embeddings `K_v → ℂ` (`LogShell.posAt` of `arcModModel`). Depends on `P` only through
the `TM^⊢`-objects of the capsule `j`; the field is the input-independent datum `Raw.modRun`. -/
def arcModPosRun (P : Input D) : (arcModPosF D).obj P := fun j t =>
  LogShell.posAt P (arcModModel D j) t

/-- **The archimedean positions of `M^⊛_MOD` are natural.** As for (c'): independence of the
identifications holds **by construction** (the datum is the union over all identifications and all
`σ_v`, stable by `arcModModel_stable`); only the relabelling part is a proof
(`LogShell.map_image_posAt`). -/
theorem arcModPosF_map_run {P Q : Input D} (f : P ⟶ Q) :
    (arcModPosF D).map f (arcModPosRun D P) = arcModPosRun D Q :=
  funext fun j => funext fun s => LogShell.map_image_posAt (arcModModel_stable D j) f s

/-! ### The (Ind2)-action on the packet components (WP-RAW3) -/

section Ind2

variable {D}

/-- **The transport of regions of the packets is (Ind2)-equivariant** (from
`TensorPacket.map_ismPacket`). -/
theorem TensorPacket.image_map_smul {P Q : Input D} (f : P ⟶ Q) (j : Fin (lstar D + 1))
    (p : Nat.Primes) (β : Ind2At P) (S : Set (TensorPacket P j p)) :
    TensorPacket.map f j p '' (β • S) = Ind2At.map f β • (TensorPacket.map f j p '' S) := by
  rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
  exact Set.image_congr fun x _ => TensorPacket.map_ismPacket f β x

theorem TensorPacket.preimage_map_smul {P Q : Input D} (f : P ⟶ Q) (j : Fin (lstar D + 1))
    (p : Nat.Primes) (β : Ind2At P) (S : Set (TensorPacket Q j p)) :
    TensorPacket.map f j p ⁻¹' (Ind2At.map f β • S) = β • (TensorPacket.map f j p ⁻¹' S) := by
  ext x
  rw [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem,
    Set.mem_preimage, ← map_inv, ← TensorPacket.map_ismPacket]

variable (D)

/-- **The (Ind2)-group acts on the integral-structure component by images** (the copies of
`Ism(P_{j,t,v})` act on the packets, `LogShell.ismPacket`). -/
noncomputable instance integralAct (P : Input D) : MulAction (Ind2At P) ((integralF D).obj P) where
  smul β S j p := β • S j p
  one_smul S := funext fun j => funext fun p => by
    change (1 : Ind2At P) • S j p = S j p
    exact one_smul _ (S j p)
  mul_smul β γ S := funext fun j => funext fun p => by
    change (β * γ) • S j p = β • γ • S j p
    exact mul_smul β γ (S j p)

theorem integralF_map_smul {P Q : Input D} (f : P ⟶ Q) (β : Ind2At P)
    (S : (integralF D).obj P) :
    (integralF D).map f (β • S) = Ind2At.map f β • (integralF D).map f S :=
  funext fun j => funext fun p => by
    change TensorPacket.map f j p '' (β • S j p) =
      Ind2At.map f β • (TensorPacket.map f j p '' S j p)
    exact TensorPacket.image_map_smul f j p β (S j p)

/-- **`Ism` fixes the integral structures `I(P_j)_p`** (`LogShell.smul_packetIntegral`: the
copies of `Ism` preserve the log-shells `𝓘_v`, hence `⊗_t ⊕_v 𝓘_v`). A proved theorem about the
action on the genuine packets. -/
theorem smul_integralRun {P : Input D} (β : Ind2At P) : β • integralRun D P = integralRun D P :=
  funext fun j => funext fun p => by
    change β • packetIntegral P j p = packetIntegral P j p
    exact smul_packetIntegral β

/-- **The (Ind2)-group acts on log-volume functions** by `(β · μ)(c, S) = μ(c, β⁻¹ S)`. -/
noncomputable instance volAct (P : Input D) : MulAction (Ind2At P) ((volF D).obj P) where
  smul β μ j p c S := μ j p c (β⁻¹ • S)
  one_smul μ := funext fun j => funext fun p => funext fun c => funext fun S => by
    change μ j p c ((1 : Ind2At P)⁻¹ • S) = μ j p c S
    rw [inv_one, one_smul]
  mul_smul β γ μ := funext fun j => funext fun p => funext fun c => funext fun S => by
    change μ j p c ((β * γ)⁻¹ • S) = μ j p c (γ⁻¹ • β⁻¹ • S)
    rw [mul_inv_rev, mul_smul]

theorem volF_map_smul {P Q : Input D} (f : P ⟶ Q) (β : Ind2At P) (μ : (volF D).obj P) :
    (volF D).map f (β • μ) = Ind2At.map f β • (volF D).map f μ :=
  funext fun j => funext fun p => funext fun c => funext fun S => by
    change μ j p (c ∘ Procession.Hom.perm f j) (β⁻¹ • TensorPacket.map f j p ⁻¹' S) =
      μ j p (c ∘ Procession.Hom.perm f j) (TensorPacket.map f j p ⁻¹' ((Ind2At.map f β)⁻¹ • S))
    rw [← map_inv, TensorPacket.preimage_map_smul]

/-- **The (Ind2)-invariance of the packet log-volumes** (cf. IUT III, Theorem 3.11 (i)(a),
Proposition 3.9 (ii)): the packet log-volumes are fixed
by the (Ind2)-group (`LogShell.packetVol_smul`, proved for the genuine packets). -/
theorem smul_volRun {P : Input D} (β : Ind2At P) : β • volRun D P = volRun D P :=
  funext fun _ => funext fun _ => funext fun c => funext fun S => packetVol_smul β⁻¹ c S

/-- **The (Ind2)-group acts on procession-normalised log-volume functions** by
`(β · ν)(S) = ν(β⁻¹ S)`. -/
noncomputable instance nvolAct (P : Input D) : MulAction (Ind2At P) ((nvolF D).obj P) where
  smul β ν p S := ν p fun j => β⁻¹ • S j
  one_smul ν := funext fun p => funext fun S => by
    change ν p (fun j => (1 : Ind2At P)⁻¹ • S j) = ν p S
    simp only [inv_one, one_smul]
  mul_smul β γ ν := funext fun p => funext fun S => by
    change ν p (fun j => (β * γ)⁻¹ • S j) = ν p (fun j => γ⁻¹ • β⁻¹ • S j)
    simp only [mul_inv_rev, mul_smul]

theorem nvolF_map_smul {P Q : Input D} (f : P ⟶ Q) (β : Ind2At P) (ν : (nvolF D).obj P) :
    (nvolF D).map f (β • ν) = Ind2At.map f β • (nvolF D).map f ν :=
  funext fun p => funext fun S => by
    change ν p (fun j => β⁻¹ • TensorPacket.map f j p ⁻¹' S j) =
      ν p (fun j => TensorPacket.map f j p ⁻¹' ((Ind2At.map f β)⁻¹ • S j))
    simp only [← map_inv, TensorPacket.preimage_map_smul]

/-- Normalising commutes with the (Ind2)-action. **Holds by definition** (both sides are the
same weighted average of `μ(c, β⁻¹ S_j)`). -/
theorem procNormVol_smul {P : Input D} (β : Ind2At P) (μ : (volF D).obj P) :
    procNormVol (β • μ) = β • (show (nvolF D).obj P from procNormVol μ) := rfl

/-- **The procession-normalised log-volumes are fixed by the (Ind2)-group** (IUT III,
Theorem 3.11 (i)(a) with Proposition 3.9 (ii), for the copies of `Ism`; from `smul_volRun`). -/
theorem smul_nvolRun {P : Input D} (β : Ind2At P) : β • nvolRun D P = nvolRun D P :=
  (procNormVol_smul D β (volRun D P)).symm.trans (congrArg procNormVol (smul_volRun D β))

/-- **The (Ind2)-group acts on the label-indexed regions** (positions of `M^⊛_MOD`) by images. -/
noncomputable instance modPosAct (P : Input D) : MulAction (Ind2At P) ((modPosF D).obj P) where
  smul β S j p t := β • S j p t
  one_smul S := funext fun j => funext fun p => funext fun t => by
    change (1 : Ind2At P) • S j p t = S j p t
    exact one_smul _ (S j p t)
  mul_smul β γ S := funext fun j => funext fun p => funext fun t => by
    change (β * γ) • S j p t = β • γ • S j p t
    exact mul_smul β γ (S j p t)

theorem modPosF_map_smul {P Q : Input D} (f : P ⟶ Q) (β : Ind2At P) (S : (modPosF D).obj P) :
    (modPosF D).map f (β • S) = Ind2At.map f β • (modPosF D).map f S :=
  funext fun j => funext fun p => funext fun t => by
    change TensorPacket.map f j p '' (β • S j p ((Procession.Hom.perm f j).symm t)) =
      Ind2At.map f β • (TensorPacket.map f j p '' S j p ((Procession.Hom.perm f j).symm t))
    exact TensorPacket.image_map_smul f j p β (S j p ((Procession.Hom.perm f j).symm t))

/-! ### The `ℤ/2`-copies on the archimedean packets (WP-RAW4) -/

/-- **The (Ind2)-group acts on the regions of the archimedean packets** by images, through its
`ℤ/2`-copies (complex conjugation on the summands `log(P_{j,t,v})`,
`LogShell/ArcIsmPacket.lean`). -/
noncomputable instance arcIntegralAct (P : Input D) :
    MulAction (Ind2At P) ((arcIntegralF D).obj P) where
  smul β S j := (fun s => β • s) '' S j
  one_smul S := funext fun j => by
    change (fun s => (1 : Ind2At P) • s) '' S j = S j
    simp only [one_smul, Set.image_id']
  mul_smul β γ S := funext fun j => by
    change (fun s => (β * γ) • s) '' S j = (fun s => β • s) '' ((fun s => γ • s) '' S j)
    rw [Set.image_image]
    simp only [mul_smul]

theorem arcIntegralF_map_smul {P Q : Input D} (f : P ⟶ Q) (β : Ind2At P)
    (S : (arcIntegralF D).obj P) :
    (arcIntegralF D).map f (β • S) = Ind2At.map f β • (arcIntegralF D).map f S :=
  funext fun j => by
    change LogShell.ArcPacket.map f j '' ((fun s => β • s) '' S j) =
      (fun s => Ind2At.map f β • s) '' (LogShell.ArcPacket.map f j '' S j)
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun s _ => LogShell.ArcPacket.map_smul f β s

/-- **The `ℤ/2`-copies fix the archimedean integral structures** (proved,
`LogShell.smul_arcIntegralAt`). -/
theorem smul_arcIntegralRun {P : Input D} (β : Ind2At P) :
    β • arcIntegralRun D P = arcIntegralRun D P :=
  funext fun _ => LogShell.smul_arcIntegralAt β

/-- **The (Ind2)-group acts on the label-indexed regions of the archimedean packets** by images
(the `ℤ/2`-copies). -/
noncomputable instance arcModPosAct (P : Input D) :
    MulAction (Ind2At P) ((arcModPosF D).obj P) where
  smul β S j t := (fun s => β • s) '' S j t
  one_smul S := funext fun j => funext fun t => by
    change (fun s => (1 : Ind2At P) • s) '' S j t = S j t
    simp only [one_smul, Set.image_id']
  mul_smul β γ S := funext fun j => funext fun t => by
    change (fun s => (β * γ) • s) '' S j t = (fun s => β • s) '' ((fun s => γ • s) '' S j t)
    rw [Set.image_image]
    simp only [mul_smul]

theorem arcModPosF_map_smul {P Q : Input D} (f : P ⟶ Q) (β : Ind2At P)
    (S : (arcModPosF D).obj P) :
    (arcModPosF D).map f (β • S) = Ind2At.map f β • (arcModPosF D).map f S :=
  funext fun j => funext fun t => by
    change LogShell.ArcPacket.map f j ''
        ((fun s => β • s) '' S j ((Procession.Hom.perm f j).symm t)) =
      (fun s => Ind2At.map f β • s) ''
        (LogShell.ArcPacket.map f j '' S j ((Procession.Hom.perm f j).symm t))
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun s _ => LogShell.ArcPacket.map_smul f β s

/-- **The `ℤ/2`-copies fix the archimedean positions of `M^⊛_MOD`.** **Holds by construction**
(as (c')): the datum is the union over all identifications and all `σ_v`
(`arcModModel_stable`), so it is closed under the conjugation of summands
(`LogShell.smul_posAt` only unfolds this). -/
theorem smul_arcModPosRun {P : Input D} (β : Ind2At P) :
    β • arcModPosRun D P = arcModPosRun D P :=
  funext fun j => funext fun t => LogShell.smul_posAt (arcModModel_stable D j) β t

/-- **The (Ind2)-group acts on the archimedean volume functions** by precomposition with `β⁻¹`. -/
noncomputable instance arcNvolAct (P : Input D) : MulAction (Ind2At P) ((arcNvolF D).obj P) where
  smul β μ S := μ fun j => (fun s => β⁻¹ • s) '' S j
  one_smul μ := funext fun S => by
    change μ (fun j => (fun s => (1 : Ind2At P)⁻¹ • s) '' S j) = μ S
    simp only [inv_one, one_smul, Set.image_id']
  mul_smul β γ μ := funext fun S => by
    change μ (fun j => (fun s => (β * γ)⁻¹ • s) '' S j) =
      μ (fun j => (fun s => γ⁻¹ • s) '' ((fun s => β⁻¹ • s) '' S j))
    simp only [Set.image_image, mul_inv_rev, mul_smul]

theorem arcNvolF_map_smul {P Q : Input D} (f : P ⟶ Q) (β : Ind2At P) (μ : (arcNvolF D).obj P) :
    (arcNvolF D).map f (β • μ) = Ind2At.map f β • (arcNvolF D).map f μ :=
  funext fun S => by
    change μ (fun j => (fun s => β⁻¹ • s) '' (LogShell.ArcPacket.map f j ⁻¹' S j)) =
      μ (fun j => LogShell.ArcPacket.map f j ⁻¹' ((fun s => (Ind2At.map f β)⁻¹ • s) '' S j))
    simp only [LogShell.ArcPacket.image_inv_smul_preimage_map]

/-- **The `ℤ/2`-copies fix the procession-normalised archimedean log-volumes** (proved,
`LogShell.arcProcVolAt_smul`; IUT III, Prop. 3.9 (i), (ii) at `∞`, the (Ind2)-invariance under
which Thm 3.11 (i) regards the data (a), not stated separately in the paper). -/
theorem smul_arcNvolRun {P : Input D} (β : Ind2At P) : β • arcNvolRun D P = arcNvolRun D P :=
  funext fun S => LogShell.arcProcVolAt_smul β⁻¹ S

end Ind2

end Raw

end Iut.Multiradial

end
