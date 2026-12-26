/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.LogLink.ArcFrob
import Iut.Multiradial.PrimeStrip.Rebase
import Iut.Multiradial.PrimeStrip.KummerRigid
import Iut.Multiradial.PrimeStrip.Transport
import Iut.Reconstruction.Local.LogShellGalois

/-!
# The log-link of `F`-prime-strips at `V^non` (MR26, first step)

IUT III, Definition 1.1 (i), (iii) and Proposition 1.2 (i), (ii), (v), (vi) at `v ∈ V^non`, on the
genuine constituents of `Iut/Multiradial/PrimeStrip` (not on the local-field model of
`Iut/LogLink/Local.lean`, shell #15).

For `v ∈ V^non` the `F`-prime-strip constituent `C_v` is the model Frobenioid of the `Π_v`-module
`\bar{ℚ}_p^×` (`Cv`, `cvFrob`), and the `F^{⊢×μ}`-constituent is `G_v ↷ O^{×μ}_{\bar{ℚ}_p}`
(`fmuModel`). IUT III, Definition 1.1 (i): the `p`-adic logarithm determines a `Π_v`-equivariant
isomorphism `k∼ := (O^×_{\bar{ℚ}_p})^{pf} = ℚ ⊗ O^{×μ}_{\bar{ℚ}_p} ≅ \bar{ℚ}_p`
(`Iut.Reconstruction.logEquivMu`, MR11); the field structure of `\bar{ℚ}_p` transported to `k∼`
gives a new `Π_v`-field, and `log(†F_v)` is the Frobenioid constructed from it as `C_v` is
constructed from `\bar{ℚ}_p`. The *log-link* `†F →log ‡F` is the full poly-isomorphism
`log(†F) ≅ ‡F` (Definition 1.1 (iii)); it maps the units `O^{×μ}` of the domain into the field
`k∼` of the codomain by `a ↦ 1 ⊗ a`.

## Main definitions

* `oxMuEquiv p : O^{×μ}_{\bar{ℚ}_p} ≃* unitsMu p \bar{ℚ}_p`: the `O^{×μ}` of `Mu.lean` is the one of
  `LogShellGalois.lean` (same norm), `G_v`-equivariantly (`oxMuEquiv_smul`);
* `logUnits p : O^{×μ} →+ k∼`, `a ↦ 1 ⊗ a`: **the log-link on the units of the domain**
  (`logEquivMu_logUnits`: it is the `p`-adic logarithm, read in `\bar{ℚ}_p`); `G_v`-equivariant
  (`logUnits_smul`);
* `LogField p`: `k∼` with the field structure transported along `log_k`, `logRingEquiv p`;
* `logFrob D v`: **`log(C_v)`**, the model Frobenioid of the `Π_v`-module `LogField^×`;
  `logFrobIso D v : log(C_v) ≅ C_v` (through `log_k`, `GaloisModel.isoOf`), lying over the
  identity of `D_v` (`logFrobIso_D`, the coricity of `Π_v` of Proposition 1.2 (i));
* **`logLink : FStrip D → FStrip D`**, `†F ↦ log(†F)`, built over the `D`-prime-strip of `†F`
  (WP-L). It depends on `P` only through that `D`-prime-strip and the *chosen* Kummer
  identifications (`kummerIdNon`, `kummerIdArc`: `Classical.choice`); `†C_v` and `†κ_v` are used
  only through the existence of an isomorphism `†F_v ≅ F_v`. At
  `v ∈ V^non`, `log(†F)_v = logFrobOf (†F_v)` is `log(C_v)` rebuilt over the base `†D_v` of `†F_v`
  (`FrobCat.rebase`) along the base part of the Kummer identification `kummerIdNon : †F_v ≅ C_v`;
  at `v ∈ V^arc`, `log(†F)_v = (C_v, †D_v, κ_log)` (`ArcFrob.lean`, `logArcCompOf`, through
  `kummerIdArc : †D_v ≅ E_Λ`). `LogLinkHom P Q := (logLink P).Iso Q` (Definition 1.1 (iii)),
  `nonempty_logLinkHom`;
* **`logLink_toD`** (Proposition 1.2 (i)): `log(†F)` and `†F` have the same `D`-prime-strip, on
  the nose (true by construction, `rfl`: the construction copies the `D`-strip of `P`);
  `LogLinkHom.toD`; `logLinkKummerNon P v : log(†F)_v ≅ C_v`, lying over the Kummer
  identification of `†F_v` (`logLinkKummerNon_D`);
* `logLinkField P v`: the field `k∼` whose units are the rational functions of `log(C_v)`, with
  the `Π_v`-action `logLinkFieldAct`; `logLinkUnits P v`, the log-link on the units of the
  domain with values in it; `logLinkShell P v`, its log-shell `𝓘_{K_v}`.

## Main results (IUT III, Proposition 1.2 at `V^non`)

* `logUnits_mul` / `logEquivMu_logUnits` (Prop 1.2 (ii)): the log-link turns the multiplicative
  structure of the units of the domain into the additive structure of the codomain;
* **`logUnits_mem_logShellTilde`** (log-shell containment, Prop 1.2 (v)(c), (vi)): the units
  `O^×_E` of the domain (`E/ℚ_p` finite, e.g. `E = K_v`) are mapped into the log-shell
  `𝓘_E = (p*)⁻¹ · log(O^×_E)` of the codomain;
* **`logLink_prop12_vi`** (Prop 1.2 (vi) for the log-link): the units `O^×_{K_v}` of the domain
  are mapped by `logLinkUnits P v` into `logLinkShell P v`, which is fixed by `Π_v`
  (`logLinkFieldAct_logLinkShell`) and is carried by `log(†F)_v ≅ C_v` onto
  `𝓘_{K_v} ⊆ \bar{ℚ}_p` (`logRingEquiv_image_logLinkShell`); `logLinkUnits_mul` (Prop 1.2 (ii)
  in the field of `log(†F)_v`), `logLinkUnits_smul`;
* the MR11 statements specialised to `p = p_v`, `K = K_v` (in `k∼`, not phrased through
  `logLink P`): **`prop12_vi_ism`** (Prop 1.2 (vi)): every element of `Ism` (the
  `G_v`-isometries of `O^{×μ}`) preserves the log-shells of the codomain, for every finite `E/K_v`;
  `prop12_vi_inv` (the inversion `−1` belongs to `Ism`);
* **`prop12_vi_mono`** (Prop 1.2 (vi), mono-analytic log-shells; [AbsTopIII], Prop 5.8 (ii)):
  the log-shell `𝓘(G_v)` constructed group-theoretically from `G_v` alone (MR11,
  `monoLogShell`) is the log-shell `𝓘_{K_v}` of the codomain `k∼`, and lies in the
  `G_v`-invariants (`mono_invariant`).

## Remaining debts (`TODO(MR26)`)

* **Kummer identifications are chosen.** A constituent `†F_v` records only that an isomorphism
  `†F_v ≅ C_v` exists; `kummerIdNon`, `kummerIdArc` choose one. Only its base part enters
  `log(†F)` (the base `†D_v` and the way `π₁(†D_v)` acts on `k∼`). That a different choice
  gives an isomorphic `log(†F_v)` *over the identity of `†D_v`* needs the lifting of
  automorphisms of `D_v` to `log(C_v)` (`KummerLift`, Corollary 5.3 (ii)); it is not proved here.
* **The field `k∼` is the model's.** The monoid `O^▷(†C_v)` is not extracted from the category
  `†C_v`: through the Kummer identification it is `O^▷_{\bar{ℚ}_p}` (canonically, given the
  group part: `mvAut_eq_refl`), and `logLinkField P v` is the field `k∼` built from it, the same
  type for every `P`. Accordingly the field-level statements below (Proposition 1.2 (ii)–(vi))
  do not depend on `P`.
* Shells #15 (`LogLink.LocalLogLink`) and #16 (`LogLink.LogColumn`) are not yet retired: their
  consumers (`Iut/LogLink/*`) still use the local-field model; switching them to `logLink` is
  the next MR26 step.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace LogLink

open NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.PrimeStrip

variable {Λ : PeriodPair}
open scoped TensorProduct

/-! ### `O^{×μ}_{\bar{ℚ}_p}` of `Mu.lean` and of `LogShellGalois.lean` -/

section Units

variable (p : ℕ) [Fact p.Prime]

/-- `O^×_{\bar{ℚ}_p}` of `Mu.lean` (norm one for the norm of `\bar{ℚ}_p`) is `unitsΩ` (norm one for
the spectral norm `nrm`). -/
theorem unitsOneBar_eq : unitsOneBar p = unitsΩ p (PadicAlgCl p) := by
  ext u
  change ‖((u : (PadicAlgCl p)ˣ) : PadicAlgCl p)‖ = 1 ↔
    PadicField.nrm p (PadicAlgCl p) ((u : (PadicAlgCl p)ˣ) : PadicAlgCl p) = 1
  rw [PadicField.nrm_apply, PadicAlgCl.spectralNorm_eq]

/-- An isomorphism maps the torsion subgroup onto the torsion subgroup. -/
theorem map_torsion_eq {G H : Type*} [CommGroup G] [CommGroup H] (e : G ≃* H) :
    (CommGroup.torsion G).map (e : G →* H) = CommGroup.torsion H := by
  ext x
  simp only [Subgroup.mem_map, CommGroup.mem_torsion]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (e : G →* H).isOfFinOrder hy
  · intro hx
    exact ⟨e.symm x, (e.symm : H →* G).isOfFinOrder hx, by simp⟩

/-- The quotient by the torsion is functorial for isomorphisms. -/
def torsionQuotCongr {G H : Type*} [CommGroup G] [CommGroup H] (e : G ≃* H) :
    G ⧸ CommGroup.torsion G ≃* H ⧸ CommGroup.torsion H :=
  QuotientGroup.congr _ _ e (map_torsion_eq e)

/-- **`O^{×μ}_{\bar{ℚ}_p}` (`Mu.lean`) `≅` `unitsMu p \bar{ℚ}_p` (`LogShellGalois.lean`).** -/
def oxMuEquiv : OxMuBar p ≃* unitsMu p (PadicAlgCl p) :=
  torsionQuotCongr (MulEquiv.subgroupCongr (unitsOneBar_eq p))

theorem oxMuEquiv_mk (u : unitsOneBar p) :
    oxMuEquiv p (QuotientGroup.mk u) =
      QuotientGroup.mk (MulEquiv.subgroupCongr (unitsOneBar_eq p) u) :=
  QuotientGroup.congr_mk _ _ _ (map_torsion_eq _) u

variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- **`oxMuEquiv` is `G_K`-equivariant.** -/
theorem oxMuEquiv_smul (σ : PAdicGalois.GK p K) (x : OxMuBar p) :
    oxMuEquiv p (σ • x) = galMu σ (oxMuEquiv p x) := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    rw [PrimeStrip.smul_mk, oxMuEquiv_mk, oxMuEquiv_mk]
    rfl

/-! ### The log-link on the units of the domain -/

/-- **The log-link on `O^{×μ}`** (IUT III, Definition 1.1 (i)): the units of the domain become
elements of the field `k∼ = ℚ ⊗ O^{×μ}` of the codomain, `a ↦ 1 ⊗ a`. -/
def logUnits : Additive (OxMuBar p) →+ kTilde p (PadicAlgCl p) :=
  (TensorProduct.mk ℤ ℚ (Additive (unitsMu p (PadicAlgCl p))) 1).toAddMonoidHom.comp
    (MulEquiv.toAdditive (oxMuEquiv p)).toAddMonoidHom

theorem logUnits_apply (x : OxMuBar p) :
    logUnits p (Additive.ofMul x) = (1 : ℚ) ⊗ₜ Additive.ofMul (oxMuEquiv p x) :=
  TensorProduct.mk_apply _ _

/-- **The log-link is a homomorphism `(O^{×μ}, ·) → (k∼, +)`** (IUT III, Proposition 1.2 (ii)). -/
theorem logUnits_mul (x y : OxMuBar p) :
    logUnits p (Additive.ofMul (x * y)) =
      logUnits p (Additive.ofMul x) + logUnits p (Additive.ofMul y) :=
  map_add (logUnits p) (Additive.ofMul x) (Additive.ofMul y)

/-- **Read in `\bar{ℚ}_p` through `log_k`, the log-link is the `p`-adic logarithm.** -/
theorem logEquivMu_logUnits (u : unitsOneBar p) :
    logEquivMu p (PadicAlgCl p) (logUnits p (Additive.ofMul (QuotientGroup.mk u))) =
      logΩ p (MulEquiv.subgroupCongr (unitsOneBar_eq p) u) := by
  rw [logUnits_apply, oxMuEquiv_mk, logEquivMu_apply, logTensorMu_tmul, Rat.cast_one, one_mul]

/-- **The log-link is `G_K`-equivariant** (IUT III, Definition 1.1 (i): "`Π_v`-equivariant"). -/
theorem logUnits_smul (σ : PAdicGalois.GK p K) (x : OxMuBar p) :
    logUnits p (Additive.ofMul (σ • x)) = galTilde σ (logUnits p (Additive.ofMul x)) := by
  induction x using QuotientGroup.induction_on with
  | H u =>
    rw [logUnits_apply, logUnits_apply, oxMuEquiv_smul, oxMuEquiv_mk]
    rfl

/-- `a^n` stays in the lattice of `O^×_F`. -/
theorem pow_mem_lattice (F : IntermediateField ℚ_[p] (PadicAlgCl p)) {a : unitsMu p (PadicAlgCl p)}
    (ha : a ∈ lattice p F) (n : ℕ) : a ^ n ∈ lattice p F := by
  obtain ⟨u, hu, rfl⟩ := ha
  exact ⟨u ^ n, by simpa using pow_mem hu n, by rw [QuotientGroup.mk_pow]⟩

/-- **Log-shell containment** (IUT III, Proposition 1.2 (v)(c), (vi)): the log-link maps the
units `O^×_F` of the domain (`F/ℚ_p` finite, e.g. `F = K_v`) into the log-shell
`𝓘_F = (p*)⁻¹ · log(O^×_F)` of the codomain (`1 ⊗ a = (p*)⁻¹ ⊗ a^{p*}`). -/
theorem logUnits_mem_logShellTilde (F : IntermediateField ℚ_[p] (PadicAlgCl p)) {x : OxMuBar p}
    (hx : oxMuEquiv p x ∈ lattice p F) :
    logUnits p (Additive.ofMul x) ∈ logShellTilde p F := by
  refine ⟨oxMuEquiv p x ^ pStar p, pow_mem_lattice p F hx _, ?_⟩
  have hp0 : (pStar p : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero, pStar]
    split_ifs
    · norm_num
    · exact (Fact.out : p.Prime).ne_zero
  -- `c ⊗ (n • a) = (n • c) ⊗ a`
  have key : ∀ (c : ℚ) (a : Additive (unitsMu p (PadicAlgCl p))) (n : ℕ),
      c ⊗ₜ[ℤ] (n • a) = (n • c) ⊗ₜ[ℤ] a := fun c a n => by
    have h1 := map_nsmul (TensorProduct.mk ℤ ℚ (Additive (unitsMu p (PadicAlgCl p))) c) n a
    have h2 := map_nsmul
      ((TensorProduct.mk ℤ ℚ (Additive (unitsMu p (PadicAlgCl p)))).flip a) n c
    simp only [TensorProduct.mk_apply, LinearMap.flip_apply] at h1 h2
    exact h1.trans h2.symm
  rw [logUnits_apply, ofMul_pow, key, nsmul_eq_mul, mul_inv_cancel₀ hp0]

/-- The image of the log-link on the units fixed by `G_K`: the `G_K`-invariant units are mapped
into the `G_K`-invariants of `k∼`. -/
theorem logUnits_invariant {x : OxMuBar p} (hx : ∀ σ : PAdicGalois.GK p K, σ • x = x)
    (σ : PAdicGalois.GK p K) :
    galTilde σ (logUnits p (Additive.ofMul x)) = logUnits p (Additive.ofMul x) := by
  rw [← logUnits_smul, hx]

end Units

/-! ### The field `k∼` of the codomain and `log(C_v)` -/

section Field

variable (p : ℕ) [Fact p.Prime]

/-- **The field `k∼` of the codomain** (IUT III, Definition 1.1 (i); [AbsTopIII], Definition
3.1 (iv)): `k∼ = ℚ ⊗ O^{×μ}_{\bar{ℚ}_p}` with the field structure transported along `log_k`. -/
def LogField : Type := kTilde p (PadicAlgCl p)

instance : Field (LogField p) := (logEquivMu p (PadicAlgCl p)).toEquiv.field

/-- **`log_k : k∼ ≅ \bar{ℚ}_p` as a ring isomorphism** (the log-Frobenius functor is isomorphic to
the identity). -/
def logRingEquiv : LogField p ≃+* PadicAlgCl p where
  toFun := logEquivMu p (PadicAlgCl p)
  invFun := (logEquivMu p (PadicAlgCl p)).symm
  left_inv := (logEquivMu p (PadicAlgCl p)).symm_apply_apply
  right_inv := (logEquivMu p (PadicAlgCl p)).apply_symm_apply
  map_mul' _ _ := (logEquivMu p (PadicAlgCl p)).apply_symm_apply _
  map_add' _ _ := (logEquivMu p (PadicAlgCl p)).apply_symm_apply _

theorem logRingEquiv_apply (z : LogField p) :
    logRingEquiv p z = logEquivMu p (PadicAlgCl p) z := rfl

variable (K : IntermediateField ℚ_[p] (PadicAlgCl p))

/-- **The Galois action on the field of the codomain is the action on `k∼`**: transporting
`σ ∈ G_K` along `log_k` gives `galTilde σ` ([AbsTopIII], Definition 3.1 (i): `log_k` is
`Π_k`-equivariant). -/
theorem logRingEquiv_symm_smul (σ : PAdicGalois.GK p K) (z : LogField p) :
    (logRingEquiv p).symm (σ (logRingEquiv p z)) = galTilde σ z := by
  apply (logRingEquiv p).injective
  rw [RingEquiv.apply_symm_apply, logRingEquiv_apply, logRingEquiv_apply,
    logEquivMu_galTilde]

/-- `LogField^×`, written additively. -/
abbrev LogMul : Type := Additive (LogField p)ˣ

/-- `LogField^× ≅ \bar{ℚ}_p^×` through `log_k`. -/
def logMulEquiv : LogMul p ≃+ PAdicGalois.Mul p :=
  MulEquiv.toAdditive (Units.mapEquiv (logRingEquiv p).toMulEquiv)

end Field

/-- An action transported along an additive isomorphism. -/
@[reducible] def transportAction {G M N : Type*} [Monoid G] [AddCommGroup M] [AddCommGroup N]
    [DistribMulAction G N] (e : M ≃+ N) : DistribMulAction G M where
  smul g m := e.symm (g • e m)
  one_smul m := by
    change e.symm ((1 : G) • e m) = m
    rw [one_smul, AddEquiv.symm_apply_apply]
  mul_smul g h m := by
    change e.symm ((g * h) • e m) = e.symm (g • e (e.symm (h • e m)))
    rw [AddEquiv.apply_symm_apply, mul_smul]
  smul_zero g := by
    change e.symm (g • e 0) = 0
    rw [map_zero, smul_zero, map_zero]
  smul_add g m n := by
    change e.symm (g • e (m + n)) = e.symm (g • e m) + e.symm (g • e n)
    rw [map_add, smul_add, map_add]

section Frob

variable (D : InitialThetaData.{0}) (v : Vnon D)

/-- **`LogField^×` as a `Π_v`-module** (the rational functions of `log(C_v)`). -/
def LogPiMul : Type := LogMul (pv D v)

instance : AddCommGroup (LogPiMul D v) := inferInstanceAs (AddCommGroup (LogMul (pv D v)))

/-- `LogField^× ≅ \bar{ℚ}_p^×` as `Π_v`-modules (the action on the left is transported). -/
def logPiMulEquiv : LogPiMul D v ≃+ PiMul D v := logMulEquiv (pv D v)

instance : DistribMulAction (Piv D v).carrier (LogPiMul D v) :=
  transportAction (logPiMulEquiv D v)

theorem logPiMulEquiv_smul (g : (Piv D v).carrier) (m : LogPiMul D v) :
    logPiMulEquiv D v (g • m) = g • logPiMulEquiv D v m :=
  (logPiMulEquiv D v).apply_symm_apply _

/-- `ord` on the rational functions of `log(C_v)`. -/
def ordLog : LogPiMul D v →+ ℝ := (ordPi D v).comp (logPiMulEquiv D v).toAddMonoidHom

theorem ordLog_smul (g : (Piv D v).carrier) (m : LogPiMul D v) :
    ordLog D v (g • m) = ordLog D v m := by
  change ordPi D v (logPiMulEquiv D v (g • m)) = ordPi D v (logPiMulEquiv D v m)
  rw [logPiMulEquiv_smul, ordPi_smul]

/-- **`log(C_v)`** (IUT III, Definition 1.1 (i)): the `p_v`-adic Frobenioid over `D_v` of the
`Π_v`-field `k∼` of the codomain (constructed from `k∼` as `C_v` is constructed from
`\bar{ℚ}_p`). -/
abbrev LogCv : Type :=
  GaloisModel (Piv D v).carrier (ordLog D v) (ordLog_smul D v) PAdicGalois.gammaQ

/-- **`log(C_v)` with its base `D_v`.** -/
def logFrob : FrobCat :=
  FrobCat.ofModel (LogCv D v)
    (Model.toElem (constPhi (Dv D v) PAdicGalois.gammaQ)
      (bGal (Piv D v).carrier (ordLog D v) (ordLog_smul D v) PAdicGalois.gammaQ)
      (divGal (Piv D v).carrier (ordLog D v) (ordLog_smul D v) PAdicGalois.gammaQ))

/-- **`log(C_v) ≅ C_v`**, induced by `log_k : k∼ ≅ \bar{ℚ}_p` (`GaloisModel.isoOf`). -/
def logFrobIso : (logFrob D v).Iso (cvFrob D v) :=
  GaloisModel.isoOf (ℓ := ordLog D v) (hℓ := ordLog_smul D v) (ℓ' := ordPi D v)
    (hℓ' := ordPi_smul D v) (Γ := PAdicGalois.gammaQ)
    (ContinuousMulEquiv.refl (Piv D v).carrier) (logPiMulEquiv D v)
    (fun g m => logPiMulEquiv_smul D v g m) (fun _ => rfl)

/-- **Coricity of `Π_v`** (IUT III, Proposition 1.2 (i)): `log(C_v) ≅ C_v` lies over the identity
of `D_v = B^{(temp)}(Π_v)⁰`. -/
theorem logFrobIso_D :
    (logFrobIso D v).D = OrbitObj.equivOfIso (ContinuousMulEquiv.refl (Piv D v).carrier) :=
  rfl

/-- The `F`-prime-strip constituent `log(C_v)`. -/
def logFComp : FComp D v := ⟨logFrob D v, ⟨logFrobIso D v⟩⟩

end Frob

/-! ### The log-link of `F`-prime-strips -/

section Strip

variable {D : InitialThetaData.{0}}

/-- **The Kummer identification `†F_v ≅ C_v`** of a constituent at `v ∈ V^non` (IUT I,
Definition 5.2 (i)(a): `†F_v` is isomorphic to `C_v`). A constituent records only the existence
of such an isomorphism, so one is chosen. Its base part `†D_v ≌ D_v` is the datum through which
`π₁(†D_v)` acts on the field `k∼` of the codomain of the log-link. -/
def kummerIdNon {v : Vnon D} (X : FComp D v) : X.F.Iso (cvFrob D v) :=
  Classical.choice X.equiv_model

/-- **`log(†F_v)`** at `v ∈ V^non` (IUT III, Definition 1.1 (i)): the Frobenioid of the
`π₁(†D_v)`-field `k∼`, i.e. `log(C_v)` rebuilt over the base `†D_v` of `†F_v` along the base
equivalence of the Kummer identification `kummerIdNon X` (`FrobCat.rebase`). -/
def logFrobOf {v : Vnon D} (X : FComp D v) : FrobCat :=
  FrobCat.rebase (kummerIdNon X).D (constPhi (Dv D v) PAdicGalois.gammaQ)
    (bGal (Piv D v).carrier (ordLog D v) (ordLog_smul D v) PAdicGalois.gammaQ)
    (divGal (Piv D v).carrier (ordLog D v) (ordLog_smul D v) PAdicGalois.gammaQ)

/-- `log(†F_v) ≅ log(C_v)`, over the base equivalence of the Kummer identification of `†F_v`. -/
def logFrobOfIso {v : Vnon D} (X : FComp D v) : (logFrobOf X).Iso (logFrob D v) :=
  FrobCat.rebaseIso (kummerIdNon X).D (constPhi (Dv D v) PAdicGalois.gammaQ)
    (bGal (Piv D v).carrier (ordLog D v) (ordLog_smul D v) PAdicGalois.gammaQ)
    (divGal (Piv D v).carrier (ordLog D v) (ordLog_smul D v) PAdicGalois.gammaQ)

/-- **The base of `log(†F_v)` is the base `†D_v` of `†F_v`** (IUT III, Proposition 1.2 (i)); true
by construction (`rfl`). -/
theorem logFrobOf_D {v : Vnon D} (X : FComp D v) : (logFrobOf X).D = X.F.D := rfl

/-- The constituent `log(†F_v)` of an `F`-prime-strip at `v ∈ V^non`. -/
def logFCompOf {v : Vnon D} (X : FComp D v) : FComp D v :=
  ⟨logFrobOf X, ⟨(logFrobOfIso X).trans (logFrobIso D v)⟩⟩

/-- **The identification `†D_v ≅ E_Λ`** recorded by a constituent at `v ∈ V^arc` (the
Aut-holomorphic part of an isomorphism `†F_v ≅ F_v`; chosen, see `kummerIdNon`). -/
def kummerIdArc (X : FArcComp Λ) : X.X.S.Iso (ellModel Λ) :=
  (Classical.choice X.equiv_model).S

/-- **`†F ↦ log(†F)`** (IUT III, Definition 1.1 (iii)), built over the `D`-prime-strip of `†F`; it
depends on `P` only through that `D`-prime-strip and the chosen Kummer identifications
(`kummerIdNon`, `kummerIdArc`), not through `†C_v`, `†κ_v` beyond their existence:
* at `v ∈ V^non`, `log(†F)_v = logFrobOf (†F_v)`, the Frobenioid of the field `k∼` over the base
  `†D_v` of `†F_v` (Definition 1.1 (i));
* at `v ∈ V^arc`, `log(†F)_v = (C_v, †D_v, κ_log)` (`logArcCompOf`, Definition 1.1 (ii)). -/
def logLink (P : FStrip D) : FStrip D :=
  ⟨⟨fun v => logFCompOf (P.non.comp v)⟩,
    fun v => logArcCompOf (P.arc v).X.S (kummerIdArc (P.arc v))⟩

/-- **A log-link `†F →log ‡F`** (IUT III, Definition 1.1 (iii)): an isomorphism `log(†F) ≅ ‡F`
(the log-link is the full poly-isomorphism, i.e. the collection of all of them). -/
def LogLinkHom (P Q : FStrip D) : Type := (logLink P).Iso Q

/-- **Log-links exist between any two `F`-prime-strips.** -/
theorem nonempty_logLinkHom (P Q : FStrip D) : Nonempty (LogLinkHom P Q) :=
  FStrip.nonempty_iso _ _

/-- The constituent of `log(†F)` at `v ∈ V^non` is `log(†F_v)`. -/
@[simp] theorem logLink_non_comp (P : FStrip D) (v : Vnon D) :
    ((logLink P).non.comp v).F = logFrobOf (P.non.comp v) := rfl

/-- **IUT III, Proposition 1.2 (i): the log-link does not change the `D`-prime-strip**:
`log(†F)` and `†F` have the same associated `D`-prime-strip (the bases `†D_v` at `V^non`, the
Aut-holomorphic spaces at `V^arc`), on the nose: true by construction (`rfl`): the construction
copies the `D`-strip of `P`. -/
theorem logLink_toD (P : FStrip D) : (logLink P).toD = P.toD := rfl

/-- **The `D`-prime-strip isomorphism induced by a log-link** (IUT III, Proposition 1.2 (i)):
a log-link `†F →log ‡F` induces an isomorphism `†D ≅ ‡D` of the associated `D`-prime-strips. -/
def LogLinkHom.toD {P Q : FStrip D} (f : LogLinkHom P Q) : P.toD.Iso Q.toD :=
  FStrip.isoToD (P := logLink P) (Q := Q) f

/-- **The Kummer isomorphism `log(†F)_v ≅ C_v`** at `v ∈ V^non`: `log(†F_v) ≅ log(C_v)` followed
by `log_k`. -/
def logLinkKummerNon (P : FStrip D) (v : Vnon D) :
    ((logLink P).non.comp v).F.Iso (cvFrob D v) :=
  (logFrobOfIso (P.non.comp v)).trans (logFrobIso D v)

/-- **Coricity of `D_v`** (IUT III, Proposition 1.2 (i)): the Kummer isomorphism of `log(†F)_v`
lies over the base part of the Kummer identification of `†F_v` (followed by the identity of
`D_v`, `logFrobIso_D`). True by construction (`rfl`). -/
theorem logLinkKummerNon_D (P : FStrip D) (v : Vnon D) :
    (logLinkKummerNon P v).D = (kummerIdNon (P.non.comp v)).D.trans (logFrobIso D v).D := rfl

/-- **The tautological log-link at `V^non`**: `log(†F)_v ≅ C_v` (`logLinkKummerNon`). -/
def logLinkTautNon (P : FStrip D) : (logLink P).non.Iso (FStripNon.ofThetaData D) :=
  fun v => logLinkKummerNon P v

/-- The Aut-holomorphic space of `log(†F)_v`, `v ∈ V^arc`, is that of `†F_v`; true by
construction (`rfl`). -/
@[simp] theorem logLink_arc_S (P : FStrip D) (v : Varc D) :
    ((logLink P).arc v).X.S = (P.arc v).X.S := rfl

end Strip

/-! ### The field of `log(†F)_v` and IUT III, Proposition 1.2 (vi) for the log-link -/

section LogLinkField

variable {D : InitialThetaData.{0}}

open scoped Iut.Reconstruction.PadicSub

attribute [local instance] finiteDimensional_Lv_rigid

/-- **The field `k∼` of `log(†F)_v`**: the constituent `log(†F)_v` is `log(C_v)` (the model
Frobenioid of the `Π_v`-module `LogPiMul D v = (logLinkField P v)^×`) rebuilt over `†D_v`
(`logLink_non_comp`); `logLinkField P v` is the field `k∼ = ℚ ⊗ O^{×μ}` of IUT III, Definition
1.1 (i), with the field structure transported along `log_k` (`LogField`). It is the same type
for every `P` (see the module docstring: the field is read through the Kummer identification). -/
abbrev logLinkField (_P : FStrip D) (v : Vnon D) : Type := LogField (pv D v)

/-- **The rational functions of `log(†F)_v` are the units of `logLinkField P v`.** Model-level,
true by definition (`rfl`): `P` is a dummy argument, the field is the model's `k∼`. -/
theorem logLink_ratFun (P : FStrip D) (v : Vnon D) :
    LogPiMul D v = Additive (logLinkField P v)ˣ := rfl

/-- **The action of `g ∈ Π_v` on the field of `log(†F)_v`**: `\bar{ℚ}_p` acted on through
`Π_v → G_v`, transported along `log_k`. -/
def logLinkFieldAct (P : FStrip D) (v : Vnon D) (g : (Piv D v).carrier) :
    logLinkField P v ≃+* logLinkField P v :=
  ((logRingEquiv (pv D v)).trans (piToG D v g).toRingEquiv).trans (logRingEquiv (pv D v)).symm

/-- `logLinkFieldAct` is the `Π_v`-action on the rational functions `LogPiMul D v` of `log(†F)_v`
(the action of `logFrob D v`). -/
theorem logLinkFieldAct_ratFun (P : FStrip D) (v : Vnon D) (g : (Piv D v).carrier)
    (u : (logLinkField P v)ˣ) :
    ((Additive.toMul (g • (show LogPiMul D v from Additive.ofMul u)) : (LogField (pv D v))ˣ) :
      LogField (pv D v)) = logLinkFieldAct P v g u :=
  rfl

/-- **The `Π_v`-action on the field of `log(†F)_v` is the action on `k∼`** (through
`Π_v → G_v`). -/
theorem logLinkFieldAct_eq (P : FStrip D) (v : Vnon D) (g : (Piv D v).carrier)
    (z : logLinkField P v) :
    logLinkFieldAct P v g z = galTilde (piToG D v g) z :=
  logRingEquiv_symm_smul (pv D v) (Lv D v) (piToG D v g) z

/-- **The log-link on the units of the domain, with values in the field of `log(†F)_v`**
(IUT III, Definition 1.1 (i)): `a ↦ 1 ⊗ a`, `O^{×μ}_{\bar{ℚ}_p} → logLinkField P v`. -/
def logLinkUnits (P : FStrip D) (v : Vnon D) (x : OxMuBar (pv D v)) : logLinkField P v :=
  logUnits (pv D v) (Additive.ofMul x)

/-- **Read through `log(†F)_v ≅ C_v` (`log_k`), the log-link on units is the `p`-adic
logarithm.** -/
theorem logRingEquiv_logLinkUnits (P : FStrip D) (v : Vnon D) (u : unitsOneBar (pv D v)) :
    logRingEquiv (pv D v) (logLinkUnits P v (QuotientGroup.mk u)) =
      logΩ (pv D v) (MulEquiv.subgroupCongr (unitsOneBar_eq (pv D v)) u) :=
  logEquivMu_logUnits (pv D v) u

/-- **IUT III, Proposition 1.2 (ii), in the field of `log(†F)_v`**: the log-link turns the
multiplication of the units of the domain into the addition of the field of the codomain. -/
theorem logLinkUnits_mul (P : FStrip D) (v : Vnon D) (x y : OxMuBar (pv D v)) :
    logLinkUnits P v (x * y) = logLinkUnits P v x + logLinkUnits P v y := by
  apply (logRingEquiv (pv D v)).injective
  rw [map_add, logRingEquiv_apply, logRingEquiv_apply, logRingEquiv_apply]
  change logEquivMu _ _ (logUnits _ (Additive.ofMul (x * y))) =
    logEquivMu _ _ (logUnits _ (Additive.ofMul x)) + logEquivMu _ _ (logUnits _ (Additive.ofMul y))
  rw [logUnits_mul, map_add]

/-- **The log-link on units is `Π_v`-equivariant** (IUT III, Definition 1.1 (i)): `Π_v` acts on
the domain `O^{×μ}` through `Π_v → G_v` and on the field of `log(†F)_v` by `logLinkFieldAct`. -/
theorem logLinkUnits_smul (P : FStrip D) (v : Vnon D) (g : (Piv D v).carrier)
    (x : OxMuBar (pv D v)) :
    logLinkUnits P v (piToG D v g • x) = logLinkFieldAct P v g (logLinkUnits P v x) := by
  rw [logLinkFieldAct_eq]
  exact logUnits_smul (pv D v) (Lv D v) (piToG D v g) x

/-- **The log-shell `𝓘_{K_v}` in the field of `log(†F)_v`**: `(p*)⁻¹ ⊗ O^×_{K_v}` ([AbsTopIII],
Definition 5.4 (iii)). -/
def logLinkShell (P : FStrip D) (v : Vnon D) : Set (logLinkField P v) :=
  logShellTilde (pv D v) (Lv D v)

/-- **IUT III, Proposition 1.2 (vi), log-shell containment for the log-link**: the units
`O^×_{K_v}` of the domain are mapped by the log-link into the log-shell of the field of
`log(†F)_v`. -/
theorem logLinkUnits_mem_logLinkShell (P : FStrip D) (v : Vnon D) {x : OxMuBar (pv D v)}
    (hx : oxMuEquiv (pv D v) x ∈ lattice (pv D v) (Lv D v)) :
    logLinkUnits P v x ∈ logLinkShell P v :=
  logUnits_mem_logShellTilde (pv D v) (Lv D v) hx

/-- **The log-shell of `log(†F)_v` is the log-shell `𝓘_{K_v}` of `C_v`**: through
`log(†F)_v ≅ C_v` (`logLinkTautNon`, induced by `log_k = logRingEquiv`), `logLinkShell P v` is
`𝓘_{K_v} = (p*)⁻¹ · log(O^×_{K_v}) ⊆ \bar{ℚ}_p` (`Iut.logShell`). -/
theorem logRingEquiv_image_logLinkShell (P : FStrip D) (v : Vnon D) :
    logRingEquiv (pv D v) '' logLinkShell P v =
      (fun y : Lv D v => (y : PadicAlgCl (pv D v))) '' logShell (Lv D v) (pv D v) :=
  image_logShellTilde (Lv D v)

/-- **The log-shell of `log(†F)_v` is fixed by `Π_v`** (its elements are `G_v`-invariant: they
lie over `K_v`). -/
theorem logLinkFieldAct_logLinkShell (P : FStrip D) (v : Vnon D) (g : (Piv D v).carrier)
    {z : logLinkField P v} (hz : z ∈ logLinkShell P v) :
    logLinkFieldAct P v g z = z := by
  obtain ⟨a, ⟨u, hu, rfl⟩, rfl⟩ := hz
  apply (logRingEquiv (pv D v)).injective
  rw [logLinkFieldAct_eq, logRingEquiv_apply, logRingEquiv_apply, logEquivMu_galTilde,
    logEquivMu_pStar, logΩ_eq (Lv D v) u hu, map_mul, map_inv₀, map_natCast]
  have hfix : ∀ y : Lv D v, piToG D v g (y : PadicAlgCl (pv D v)) = y :=
    fun y => (piToG D v g).commutes y
  congr 1
  exact hfix _

/-- **IUT III, Proposition 1.2 (vi), for the log-link**: the image under the log-link of the
units `O^×_{K_v}` of the domain lies in the log-shell of `log(†F)_v`, which is `Π_v`-fixed and
is carried by `log(†F)_v ≅ C_v` onto `𝓘_{K_v}`. -/
theorem logLink_prop12_vi (P : FStrip D) (v : Vnon D) {x : OxMuBar (pv D v)}
    (hx : oxMuEquiv (pv D v) x ∈ lattice (pv D v) (Lv D v)) :
    logLinkUnits P v x ∈ logLinkShell P v ∧
      (∀ g : (Piv D v).carrier, logLinkFieldAct P v g (logLinkUnits P v x) = logLinkUnits P v x) ∧
      logRingEquiv (pv D v) (logLinkUnits P v x) ∈
        (fun y : Lv D v => (y : PadicAlgCl (pv D v))) '' logShell (Lv D v) (pv D v) := by
  have h := logLinkUnits_mem_logLinkShell P v hx
  refine ⟨h, fun g => logLinkFieldAct_logLinkShell P v g h, ?_⟩
  rw [← logRingEquiv_image_logLinkShell P v]
  exact Set.mem_image_of_mem _ h

end LogLinkField

/-! ### Proposition 1.2 (vi): the statements of MR11 at `v`

The following are the MR11 statements (`Iut/Reconstruction/Local/LogShellGalois.lean`,
`MonoLogShell`) specialised to `p = p_v`, `K = K_v`, in `k∼ = logLinkField P v`; they do not
mention `logLink` (its field at `V^non` is `k∼` for every `P`, see `logLinkField`). -/

section Prop12

variable (D : InitialThetaData.{0}) (v : Vnon D)

attribute [local instance] finiteDimensional_Lv_rigid

/-- **IUT III, Proposition 1.2 (vi) (`Ism`-invariance of the log-shells)**: every element `β` of
`Ism` (the `G_v`-isometries of `O^{×μ}_{\bar{ℚ}_p}`; `β` is read on the domain `O^{×μ}` of the
log-link through `oxMuEquiv`) acts on the field `k∼` of the codomain preserving the log-shell
`𝓘_E` for every finite extension `E` of `K_v`. -/
theorem prop12_vi_ism {β : unitsMu (pv D v) (PadicAlgCl (pv D v)) ≃*
      unitsMu (pv D v) (PadicAlgCl (pv D v))}
    (hβ : β ∈ Ism (pv D v) (PadicAlgCl (pv D v)) (Lv D v))
    (E : IntermediateField (Lv D v) (PadicAlgCl (pv D v))) [FiniteDimensional (Lv D v) E] :
    ismTilde β '' logShellTilde (pv D v) (E.restrictScalars ℚ_[pv D v]) =
      logShellTilde (pv D v) (E.restrictScalars ℚ_[pv D v]) :=
  ismTilde_logShellTilde hβ E

/-- **The inversion `−1` of `O^{×μ}` belongs to `Ism`** (the `{±1}`-indeterminacy of Proposition
1.2 (vi)); it acts on the codomain by `y ↦ −y`. -/
theorem prop12_vi_inv :
    invMu ∈ Ism (pv D v) (PadicAlgCl (pv D v)) (Lv D v) ∧
      ∀ y : PadicAlgCl (pv D v),
        ismLogEquiv (invMu (p := pv D v) (Ω := PadicAlgCl (pv D v))) y = -y :=
  ⟨invMu_mem_Ism, ismLogEquiv_inv⟩

/-- **Log-shell containment at `v`** (IUT III, Proposition 1.2 (v)(c), (vi)): the units
`O^×_{K_v}` of the domain (the `G_v`-invariant part of `O^{×μ}`) are mapped by the log-link into
the log-shell `𝓘_{K_v}` of the codomain. -/
theorem prop12_vi_containment {x : OxMuBar (pv D v)}
    (hx : oxMuEquiv (pv D v) x ∈ lattice (pv D v) (Lv D v)) :
    logUnits (pv D v) (Additive.ofMul x) ∈ logShellTilde (pv D v) (Lv D v) :=
  logUnits_mem_logShellTilde (pv D v) (Lv D v) hx

open Iut.Reconstruction.PadicSub in
/-- **IUT III, Proposition 1.2 (vi), mono-analytic log-shells** ([AbsTopIII], Proposition 5.8 (ii);
MR11): the log-shell `𝓘(G_v)` constructed from the topological group `G_v` alone
(`monoLogShell`) is the log-shell `𝓘_{K_v} ⊆ k∼` of the codomain of the log-link. -/
theorem prop12_vi_mono :
    galoisMonoLog (p := pv D v) (ContinuousMulEquiv.refl (Gv D v)) '' monoLogShell (Gv D v) =
      logShellTilde (pv D v)
        (IsScalarTower.toAlgHom ℚ_[pv D v] (Lv D v) (PadicAlgCl (pv D v))).fieldRange :=
  image_galoisMonoLog _

open Iut.Reconstruction.PadicSub in
/-- The mono-analytic log-shell lies in the `G_v`-invariants of `k∼`. -/
theorem mono_invariant (x : unitsQ (Gv D v)) (σ : Gv D v) :
    galTilde σ (galoisMonoLog (p := pv D v) (ContinuousMulEquiv.refl (Gv D v)) x) =
      galoisMonoLog (p := pv D v) (ContinuousMulEquiv.refl (Gv D v)) x :=
  galoisMonoLog_invariant _ x σ

end Prop12

end LogLink

end Multiradial

end Iut
