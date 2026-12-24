/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.PrimeStrip.KummerRigid
import Iut.Multiradial.PrimeStrip.Phase1Switch

/-!
# `TauLift` at `v ∈ V^bad`: exact reduction to the Tate parameter (P-TauLiftBad)

`Plans/MR30Phase1.md` §3.2, row `PFixedLift, TauLift`. IUT I, Example 3.2 (vi)(f) (l.4769–4783 of
`Inter-universal Teichmuller Theory I.txt`): at `v ∈ V^bad`, `F^⊢_v` together with its
`μ_{2l}`-orbit `τ^⊢_v` of splittings is reconstructed from `C_v`. In the formalisation this is
`TauLift D v` (`VdashRes.lean`): every automorphism `σ` of the tempered `Π_v = π₁^{tp}(X̲_v)`
admits a `σ`-equivariant `ord`-preserving automorphism `ψ` of `\bar{ℚ}_p^×` with
`ψ(q̲_v) ∈ μ_{2l}(K_v) · q̲_v` (`tauOrbit`), where `q̲_v` is a chosen `2l`-th root of the Tate
parameter `q_v` of `E_v` (`tauElt`, `qRootExists`).

**What is proved here (no hypotheses beyond those listed per theorem; no new debt).**

* `tauLift_bad_iff_tateParamLift` (`v ∈ V^bad`, `Π_v → G_v` surjective): `TauLift D v` is
  *equivalent* to `TateParamLift D v hv`: every `σ` admits a `σ`-equivariant `ord`-preserving
  `ψ` with `ψ(q_v) = q_v`. The `μ_{2l}`-orbit of `q̲_v` is exactly the set of `G_v`-fixed `x`
  with `x^{2l} = q_v` (`mem_orbitGen_iff_nsmul_eq`); the direction `TauLift → TateParamLift`
  needs no hypothesis (`tateParamLift_of_tauLift`). This is the paper's "`q̲_v` up to `μ_{2l}`"
  rewritten as "`q_v`", and does not depend on the choice of the root `q̲_v`.
* `tauLift_bad_iff_tateParamFixed` (additionally `PFixedLift D v`, i.e. some lift exists): by
  `KummerRigid` ([AbsTopIII] Prop 3.2 (iv), injectivity; `kummerRigid`, proved from the
  surjectivity of `Π_v → G_v`) the lift of `σ` is *unique*, so `TauLift D v` is equivalent to
  `TateParamFixed D v hv`: **every** `σ`-equivariant `ord`-preserving `ψ` fixes `q_v`.
* `tauLift_bad_iff_fieldLiftFixesQ` (additionally `FieldLift D v`): `TauLift D v` is equivalent
  to `FieldLiftFixesQ D v hv`: every continuous field automorphism `τ` of `\bar{ℚ}_p` compatible
  with an automorphism of `Π_v` fixes `ι(q_v)`.
* `tauLift_bad_iff_fieldLiftFixesQ_phase1`: the last equivalence with its inputs supplied by the
  Phase I rows: `AbsTopIIICor110h` (#12), `TempAutExtends` (#8), `PivCountable`, `PivGalSurj`
  (#7).

**What is not proved: `TauLift` itself at `V^bad`.** The remaining content is exactly
`FieldLiftFixesQ` (equivalently `TateParamFixed`): *the field automorphism attached to an
automorphism of `π₁^{tp}(X̲_v)` fixes the Tate parameter `q_v`*. It is **not** a consequence of
the §3.1 rows as they are formalised:

* #12 (the Phase I assumption `AbsTopIIICor110h`) only gives *some* field automorphism of `\bar{ℚ}`
  compatible with `σ` on `G_v`; it says nothing about the curve. A field automorphism normalising
  `G_v` need not fix `q_v` (e.g. a non-trivial `K_v`-automorphism moving `q_v` when `K_v/ℚ_p` is
  Galois and `q_v ∉ ℚ_p`); what excludes it is that such a `τ` does not come from an automorphism
  of `Π_v`, i.e. anabelian geometry of `X̲_v`, not of `G_v`.
* #1 ([LocAn] Thm A, relative), #5, #7, #8, #13 (as formalised: about a given class
  `x`), #14 (not introduced) do not give it either.

Mathematically it holds by either of two published routes, neither of which is formalised:
(i) the absolute `p`-adic Grothendieck conjecture for `X̲_v` (Mochizuki, *Absolute anabelian
cuspidalizations of proper hyperbolic curves*, J. Math. Kyoto Univ. 47 (2007), Cor 2.12; `X̲_v`
is of Belyi type, Remark 2.13.2 loc. cit.), with `TempAutExtends`: `σ` comes from a
`τ`-semilinear automorphism of `X̲_v`, so `τ` fixes `j(E_v)` and hence `q_v`
(`TateParameter.tateJ_injective`); (ii) IUT's own route, Example 3.2 (vi)(f): the Kummer class of
the étale theta function ([EtTh] Thm 1.6, Cor 2.8) determines `q̲_v` up to `μ_{2l}`. Since
`TauLift` is an IUT I claim, it is **not** made a debt; it stays an explicit hypothesis of
`resInputs_of_bad` (`Phase1Switch.lean`), now with the exact equivalent `FieldLiftFixesQ`
documented. **Status of the claim "`TauLift` at `V^bad` is true for the genuine `Π_v`":** expected
true (by (i) or (ii)); not proved here. Nothing here shows it false or ill-posed.
-/

noncomputable section

namespace Iut

namespace Multiradial

namespace PrimeStrip

open NumberField Iut.Frobenioid

/-! ### The `μ_n`-orbit of a fixed element -/

section Generic

variable {G : Type} [Group G] {M : Type} [AddCommGroup M] [DistribMulAction G M]

/-- **The `μ_n`-orbit of a `G`-fixed `π` is the set of `G`-fixed `x` with `n • x = n • π`**
(additively: `x^n = π^n`). -/
theorem mem_orbitGen_iff_nsmul_eq {π x : M} {n : ℕ} (hπ : ∀ g : G, g • π = π) :
    x ∈ GaloisModel.orbitGen G π n ↔ (∀ g : G, g • x = x) ∧ n • x = n • π := by
  constructor
  · rintro ⟨ζ, hζ, hn, rfl⟩
    exact ⟨fun g => by rw [smul_add, hπ, hζ], by rw [nsmul_add, hn, add_zero]⟩
  · rintro ⟨hx, hn⟩
    exact ⟨x - π, fun g => by rw [smul_sub, hx, hπ], by rw [nsmul_sub, hn, sub_self],
      (add_sub_cancel π x).symm⟩

end Generic

section AtV

variable (D : InitialThetaData.{0}) (v : FinitePlace ↥(fieldOfModuli D.F D.E))

/-! ### `q_v` and its root `q̲_v` in `\bar{ℚ}_p^×` -/

/-- `q_v` in `\bar{ℚ}_p^×` (written additively). -/
abbrev qMul (hv : v ∈ D.VBad) : PAdicGalois.Mul (pv D v) := toMul D v (qv D v hv)

/-- `(2l) • q̲_v = q_v` (additively: `q̲_v^{2l} = q_v`; `qRootExists`). -/
lemma nsmul_tauElt (hv : v ∈ D.VBad) : (2 * D.ℓ) • tauElt D v = qMul D v hv := by
  have h : tauElt D v = toMul D v (qRootExists D v hv).choose := by
    simp only [tauElt, dif_pos hv]
  rw [h, ← toMul_pow, (qRootExists D v hv).choose_spec]

lemma nOrb_bad (hv : v ∈ D.VBad) : nOrb D v = 2 * D.ℓ := by
  simp only [nOrb, if_pos hv]

/-- `q̲_v` is `G_v`-fixed (it lies in `ι(K_v)`). -/
lemma tauElt_fixed_bad (hv : v ∈ D.VBad) (g : Gv D v) : g • tauElt D v = tauElt D v := by
  have h : tauElt D v = toMul D v (qRootExists D v hv).choose := by
    simp only [tauElt, dif_pos hv]
  rw [h]
  exact toMul_fixed D v g _

/-- **At `v ∈ V^bad`, `x ∈ τ^⊢_v`-orbit iff `x` is `G_v`-fixed and `x^{2l} = q_v`.** -/
theorem mem_tauOrbit_bad_iff (hv : v ∈ D.VBad) (x : PAdicGalois.Mul (pv D v)) :
    x ∈ tauOrbit D v ↔ (∀ g : Gv D v, g • x = x) ∧ (2 * D.ℓ) • x = qMul D v hv := by
  unfold tauOrbit
  rw [mem_orbitGen_iff_nsmul_eq (tauElt_fixed_bad D v hv), nOrb_bad D v hv,
    nsmul_tauElt D v hv]

/-! ### The reductions -/

/-- **The lifts can be chosen to fix the Tate parameter `q_v`** (`v ∈ V^bad`): every automorphism
`σ` of `Π_v` admits a `σ`-equivariant `ord`-preserving automorphism `ψ` of `\bar{ℚ}_p^×` with
`ψ(q_v) = q_v`. Equivalent to `TauLift D v` (`tauLift_bad_iff_tateParamLift`). A definition; not
assumed anywhere. -/
def TateParamLift (hv : v ∈ D.VBad) : Prop :=
  ∀ σ : (Piv D v).carrier ≃ₜ* (Piv D v).carrier, ∃ ψ : PiMul D v ≃+ PiMul D v,
    (∀ (g : (Piv D v).carrier) (m : PiMul D v), ψ (g • m) = σ g • ψ m) ∧
      (∀ m, ordPi D v (ψ m) = ordPi D v m) ∧ psiMul D v ψ (qMul D v hv) = qMul D v hv

/-- **Every lift fixes `q_v`** (`v ∈ V^bad`): every `σ`-equivariant `ord`-preserving automorphism
`ψ` of `\bar{ℚ}_p^×`, for every automorphism `σ` of `Π_v`, fixes `q_v`. Equivalent to
`TauLift D v` given the surjectivity of `Π_v → G_v` and the existence of lifts
(`tauLift_bad_iff_tateParamFixed`). A definition; not assumed anywhere. -/
def TateParamFixed (hv : v ∈ D.VBad) : Prop :=
  ∀ (σ : (Piv D v).carrier ≃ₜ* (Piv D v).carrier) (ψ : PiMul D v ≃+ PiMul D v),
    (∀ (g : (Piv D v).carrier) (m : PiMul D v), ψ (g • m) = σ g • ψ m) →
      (∀ m, ordPi D v (ψ m) = ordPi D v m) → psiMul D v ψ (qMul D v hv) = qMul D v hv

/-- `TauLift → TateParamLift` (no hypothesis): `ψ(q̲_v) = ζ q̲_v` with `ζ^{2l} = 1` gives
`ψ(q_v) = ψ(q̲_v)^{2l} = q_v`. -/
theorem tateParamLift_of_tauLift (hv : v ∈ D.VBad) (h : TauLift D v) : TateParamLift D v hv := by
  intro σ
  obtain ⟨ψ, hψ, hψℓ, hτ⟩ := h σ
  refine ⟨ψ, hψ, hψℓ, ?_⟩
  rw [← nsmul_tauElt D v hv]
  rw [map_nsmul]
  exact ((mem_tauOrbit_bad_iff D v hv _).1 hτ).2.trans (nsmul_tauElt D v hv).symm

/-- `ψ(x)` is `G_v`-fixed if `x` is, for `σ`-equivariant `ψ` (`Π_v → G_v` surjective). -/
lemma psiMul_fixed (hs : Function.Surjective (piToG D v))
    (σ : (Piv D v).carrier ≃ₜ* (Piv D v).carrier) (ψ : PiMul D v ≃+ PiMul D v)
    (hψ : ∀ (g : (Piv D v).carrier) (m : PiMul D v), ψ (g • m) = σ g • ψ m)
    {x : PAdicGalois.Mul (pv D v)} (hx : ∀ g : Gv D v, g • x = x) (g : Gv D v) :
    g • psiMul D v ψ x = psiMul D v ψ x :=
  by
  obtain ⟨π, rfl⟩ := hs g
  obtain ⟨π', rfl⟩ := σ.surjective π
  have h := hψ π' x
  change psiMul D v ψ (piToG D v π' • x) = piToG D v (σ π') • psiMul D v ψ x at h
  rw [hx] at h
  exact h.symm

/-- `TateParamLift → TauLift`, given the surjectivity of `Π_v → G_v` (`ψ(q̲_v)` is then
`G_v`-fixed, and `ψ(q̲_v)^{2l} = ψ(q_v) = q_v`). -/
theorem tauLift_of_tateParamLift (hv : v ∈ D.VBad) (hs : Function.Surjective (piToG D v))
    (h : TateParamLift D v hv) : TauLift D v := by
  intro σ
  obtain ⟨ψ, hψ, hψℓ, hq⟩ := h σ
  refine ⟨ψ, hψ, hψℓ, (mem_tauOrbit_bad_iff D v hv _).2
    ⟨psiMul_fixed D v hs σ ψ hψ (tauElt_fixed_bad D v hv), ?_⟩⟩
  rw [← hq, ← nsmul_tauElt D v hv]
  exact (map_nsmul (psiMul D v ψ) _ _).symm

/-- **`TauLift` at `v ∈ V^bad` is the statement that the lifts can be chosen to fix `q_v`**
(given the surjectivity of `Π_v → G_v`, e.g. from `PivCountable` and `PivGalSurj`). -/
theorem tauLift_bad_iff_tateParamLift (hv : v ∈ D.VBad) (hs : Function.Surjective (piToG D v)) :
    TauLift D v ↔ TateParamLift D v hv :=
  ⟨tateParamLift_of_tauLift D v hv, tauLift_of_tateParamLift D v hv hs⟩

/-- **The lift is unique** (`KummerRigid`, [AbsTopIII] Prop 3.2 (iv), injectivity): two
`σ`-equivariant `ord`-preserving automorphisms of `\bar{ℚ}_p^×` agree. -/
theorem lift_unique (hs : Function.Surjective (piToG D v))
    (σ : (Piv D v).carrier ≃ₜ* (Piv D v).carrier) (ψ ψ' : PiMul D v ≃+ PiMul D v)
    (hψ : ∀ (g : (Piv D v).carrier) (m : PiMul D v), ψ (g • m) = σ g • ψ m)
    (hψ' : ∀ (g : (Piv D v).carrier) (m : PiMul D v), ψ' (g • m) = σ g • ψ' m)
    (hψℓ : ∀ m, ordPi D v (ψ m) = ordPi D v m) (hψℓ' : ∀ m, ordPi D v (ψ' m) = ordPi D v m) :
    ψ = ψ' := by
  have hsymm : ∀ (g : (Piv D v).carrier) (m : PiMul D v), ψ'.symm (σ g • m) = g • ψ'.symm m :=
    fun g m => by
      apply ψ'.injective
      rw [AddEquiv.apply_symm_apply, hψ', AddEquiv.apply_symm_apply]
  have h := kummerRigid D v hs (ψ.trans ψ'.symm)
    (fun g m => by
      change ψ'.symm (ψ (g • m)) = g • ψ'.symm (ψ m)
      rw [hψ, hsymm])
    1 one_pos (fun m => by
      change ordPi D v (ψ'.symm (ψ m)) = 1 * ordPi D v m
      rw [one_mul, ← hψℓ m, ← hψℓ' (ψ'.symm (ψ m)), AddEquiv.apply_symm_apply])
  ext m
  have hm := congrArg (fun f : PiMul D v ≃+ PiMul D v => ψ' (f m)) h
  simpa using hm

/-- **`TauLift` at `v ∈ V^bad` is the statement that every lift fixes `q_v`** (given the
surjectivity of `Π_v → G_v` and the existence of lifts, `PFixedLift D v`). -/
theorem tauLift_bad_iff_tateParamFixed (hv : v ∈ D.VBad) (hs : Function.Surjective (piToG D v))
    (hp : PFixedLift D v) : TauLift D v ↔ TateParamFixed D v hv := by
  rw [tauLift_bad_iff_tateParamLift D v hv hs]
  constructor
  · intro h σ ψ hψ hψℓ
    obtain ⟨ψ', hψ', hψℓ', hq⟩ := h σ
    rw [lift_unique D v hs σ ψ ψ' hψ hψ' hψℓ hψℓ']
    exact hq
  · intro h σ
    obtain ⟨ψ, hψ, hψℓ, -⟩ := hp σ
    exact ⟨ψ, hψ, hψℓ, h σ ψ hψ hψℓ⟩

/-! ### In terms of field automorphisms -/

/-- **The field automorphisms attached to automorphisms of `Π_v` fix `q_v`** (`v ∈ V^bad`): every
continuous field automorphism `τ` of `\bar{ℚ}_p` compatible with an automorphism `σ` of `Π_v`
(`τ(g · x) = σ(g) · τ(x)`) fixes `ι(q_v)`. With `FieldLift D v` and the surjectivity of
`Π_v → G_v` it is equivalent to `TauLift D v` (`tauLift_bad_iff_fieldLiftFixesQ`). **This is the
remaining content of `TauLift` at `V^bad`** (IUT I, Example 3.2 (vi)(f)); it is not a consequence
of the §3.1 rows as formalised (see the module docstring). A definition; not assumed anywhere. -/
def FieldLiftFixesQ (hv : v ∈ D.VBad) : Prop :=
  ∀ (σ : (Piv D v).carrier ≃ₜ* (Piv D v).carrier) (τ : PadicAlgCl (pv D v) ≃+* PadicAlgCl (pv D v)),
    Continuous τ → (∀ (g : (Piv D v).carrier) (x : PadicAlgCl (pv D v)),
      τ (piToG D v g x) = piToG D v (σ g) (τ x)) →
    τ ((Additive.toMul (qMul D v hv) : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v)) =
      ((Additive.toMul (qMul D v hv) : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v))

/-- `unitsLift τ` on the `Π_v`-module `\bar{ℚ}_p^×`. -/
def unitsLiftPi (τ : PadicAlgCl (pv D v) ≃+* PadicAlgCl (pv D v)) : PiMul D v ≃+ PiMul D v :=
  unitsLift τ

/-- `unitsLift τ` of a compatible `τ` is a `σ`-equivariant lift. -/
lemma unitsLift_equivariant (σ : (Piv D v).carrier ≃ₜ* (Piv D v).carrier)
    (τ : PadicAlgCl (pv D v) ≃+* PadicAlgCl (pv D v))
    (hτ : ∀ (g : (Piv D v).carrier) (x : PadicAlgCl (pv D v)),
      τ (piToG D v g x) = piToG D v (σ g) (τ x)) (g : (Piv D v).carrier) (m : PiMul D v) :
    unitsLiftPi D v τ (g • m) = σ g • unitsLiftPi D v τ m := by
  apply Additive.toMul.injective
  apply Units.ext
  exact hτ g _

/-- **`TauLift` at `v ∈ V^bad` is `FieldLiftFixesQ`** (given `FieldLift D v` and the
surjectivity of `Π_v → G_v`). -/
theorem tauLift_bad_iff_fieldLiftFixesQ (hv : v ∈ D.VBad) (hs : Function.Surjective (piToG D v))
    (hF : FieldLift D v) : TauLift D v ↔ FieldLiftFixesQ D v hv := by
  rw [tauLift_bad_iff_tateParamFixed D v hv hs (pFixedLift_of_fieldLift D v hF)]
  constructor
  · intro h σ τ hτc hτ
    have := h σ (unitsLiftPi D v τ) (unitsLift_equivariant D v σ τ hτ) (fun m => ord_unitsLift τ hτc m)
    exact congrArg (fun m : PAdicGalois.Mul (pv D v) =>
      ((Additive.toMul m : (PadicAlgCl (pv D v))ˣ) : PadicAlgCl (pv D v))) this
  · intro h σ ψ hψ hψℓ
    obtain ⟨τ, hτc, hτ⟩ := hF σ
    rw [lift_unique D v hs σ ψ (unitsLiftPi D v τ) hψ (unitsLift_equivariant D v σ τ hτ) hψℓ
      (fun m => ord_unitsLift τ hτc m)]
    apply Additive.toMul.injective
    apply Units.ext
    exact h σ τ hτc hτ

/-- **`TauLift` at `v ∈ V^bad` is `FieldLiftFixesQ`, Phase I form**: the inputs of
`tauLift_bad_iff_fieldLiftFixesQ` from `AbsTopIIICor110h` (#12), `TempAutExtends` (#8) and
`PivCountable`, `PivGalSurj` (#7). -/
theorem tauLift_bad_iff_fieldLiftFixesQ_phase1 (hv : v ∈ D.VBad) (h : AbsTopIIICor110h D v)
    (hext : TempAutExtends (Xv D v)) (hc : PivCountable D v) (hs : PivGalSurj D v) :
    TauLift D v ↔ FieldLiftFixesQ D v hv :=
  tauLift_bad_iff_fieldLiftFixesQ D v hv (piToGQuotient_of_pivCountable D v hv hc hs).1
    (fieldLift_of_absTopIIICor110h D v (fun _ => hext) h)

end AtV

end PrimeStrip

end Multiradial

end Iut

end
