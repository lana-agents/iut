/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.LogLink.Galois
import Iut.Multiradial.Kummer.Lattice

/-!
# IUT III, Theorem 3.11 (ii) for the raw output and the lattice built from `D` (MR30 WP-ii)

IUT III, Theorem 3.11 (ii) (`references/iut3.txt`, l.9057–9145), "(log-Kummer Correspondence)":
"For `n, m ∈ ℤ`, the Kummer isomorphisms of labeled data `Ψ_cns(n,mF_≻)_t ⥲ Ψ_cns(n,∘D_≻)_t`
[…] `(n,mM^⊛_mod)_j ⥲ M^⊛_mod(n,∘D^⊚)_j` […] induce isomorphisms between the vertically coric
data (a), (b), (c) of (i) […] and the corresponding data arising from each `Θ^{±ell}NF`-Hodge
theater `n,mHT^{Θ±ellNF}`, i.e.:

(a) for `V ∋ v | v_ℚ`, `j ∈ |F_l|`, isomorphisms with local mono-analytic tensor packets and their
`ℚ`-spans […] all of which are compatible with the respective log-volumes [cf. Proposition 3.9,
(ii)];

(b) for `V^bad ∋ v`, isomorphisms of splitting monoids `Ψ^⊥_{F_LGP}(n,mHT^{Θ±ellNF})_v ⥲
Ψ^⊥_LGP(n,∘HT^{D-Θ±ellNF})_v` […];

(c) for `j ∈ F^⋇_l`, isomorphisms of number fields and global non-realified/realified
Frobenioids […].

Moreover, as one varies `m ∈ ℤ`, the various isomorphisms of (b) and of the first line in the
first display of (c) are mutually compatible with one another, relative to the log-links of the
`n`-th column […], in the sense that the only portions of the domains of these isomorphisms that
are possibly related to one another via the log-links consist of roots of unity in the domains of
the log-links […] — cf. Proposition 3.5, (ii), (c); Proposition 3.10, (ii). […] On the other hand,
the isomorphisms of (a) are subject to a certain 'indeterminacy' as follows: (Ind3) as one varies
`m ∈ ℤ`, the isomorphisms of (a) are 'upper semi-compatible', relative to the log-links of the
`n`-th column […], in a sense that involves certain natural inclusions '⊆' at `v_ℚ ∈ V^non_ℚ` and
certain natural surjections '↠' at `v_ℚ ∈ V^arc_ℚ` — cf. Proposition 3.5, (ii), (a), (b), for
more details. Finally, as one varies `m ∈ ℤ`, the isomorphisms of (a) are [precisely!]
compatible, relative to the log-links of the `n`-th column […], with the respective log-volumes
[cf. Proposition 3.9, (iv)]."

The paper's proof: "The various assertions of Theorem 3.11 follow immediately from the
definitions and the references quoted in the statements of these assertions". The references
for (ii) are Prop. 3.5 (ii)(a)–(c) (upper semi-compatibility, `l.5925–6000`), Prop. 3.9 (ii),
(iv) (log-volumes, `l.6668–6758`) and Prop. 3.10 (ii) (non-interference with local integers,
`l.8630–8660`; its proof: "the set of nonzero elements of a number field that are integral at all
of the places of the number field consists of the set of roots of unity contained in the number
field [cf. […] [Lang], p. 144, the proof of Theorem 5]").

## What is proved here, and about which objects

All statements are about the raw output `raw D` of WP-RAW/WP-RAW2 (`Main.lean`, `Raw.lean`) at the
coric procession `Prc(n,∘D⊢_T) = coricProc D n`, and about a column `H : ℤ → HT D` of Hodge
theaters; `Lattice` instances are for WP-Λ's column `m ↦ ht D (n, m)` (`thm311_ii_*` at the end).
No named hypothesis is used.

* **(a), packets: IUT III, Prop. 3.5 (ii)(a), with tensor products, at `v_ℚ = p ∈ V^non_ℚ`**
  (`kumPacket_frobLattice_subset`, `thm311_ii_a_packet`). **Proved.** The `ℤ_p`-span of the
  tensor products `⊗_{t ≤ j} (x_{t,v})_{v ∣ p}` of Frobenius-like elements `x_{t,v} ∈ K_v` whose
  image `ι(x_{t,v})` lies in WP-K's `frobRegion H m t v` (the units `O^×_{K_v}` of the strip
  with label `t` of the vertex `m - m′`, and their images under the `m′`-th iterates of the
  log-links, for all `m′ ≥ 0`: the sets (1) and (2) of Prop. 3.5 (ii)(a)), mapped to the packet
  of the
  coric capsule `j` by the tensor product of the Kummer isomorphisms (`kumPacket`), lies in the
  integral structure `I(Prc(n,∘D⊢_T)_j)_p` of WP-RAW2, i.e. in the datum `Raw.integralRun` of
  the raw output. Inputs: WP-L's `logIterSet_subset_logShell` (Prop. 1.2 (v), (vi)) through
  WP-K's `frobRegion_subset_logShell`, and the definition of `packetIntegral` (WP-RAW2).
* **(a), log-volumes: IUT III, Prop. 3.9 (ii), for the Kummer isomorphism of packets**
  (`packetVol_mk_image`, `packetVol_kumPacket`, `thm311_ii_a_vol`). **Proved.** For every input
  `P` and every family of identifications `e`, the log-volume `packetVol` (WP-A3) of the image of
  a region `S` of the model packet under `[(e, −)]` is the concrete log-volume of the summand
  projection of `S`. Input: WP-A3's `packetVol_eq` (independence of the identifications, a
  proved invariance) and the injectivity of `[(e, −)]` (reconstruction and rigidity of
  `B(G_v)⁰`, WP-A3's `TensorPacket.modelEquiv`).
* **(b), log-links of torsion units: the "roots of unity" clause for (b), Prop. 3.5 (ii)(c)**
  (`logLink_unitOfKv_eq_zero_iff`, `thm311_ii_b_log`). **Proved.** For every `F`-prime-strip `P`
  (in particular those of the vertices `ht D (n, m)`) and every `v ∈ V^non`, a unit
  `u ∈ O^×_{K_v}` is sent to `0` by the log-link of `P` iff `u` is a root of unity. In particular
  the units `μ_{2l}` of the splitting monoids at `v ∈ V^bad` ("the subgroup of units of `Ψ^⊥`
  consists of the `2l`-torsion subgroup", Prop. 3.5 (ii)(c)) are sent to `0` ("addition by
  zero"), and they are the only units that are. Inputs: WP-L's
  `logRingEquiv_logLinkUnits_unitOfKv` (the log-link on `O^×_{K_v}` is `ι ∘ log`) and the
  kernel of the `p`-adic logarithm on units (`LogLink.exists_pow_eq_one_of_logU_eq_zero`,
  local class field theory chain of `LogLink/Galois.lean`).
* **(c), non-interference: IUT III, Prop. 3.10 (ii), first display, for the datum (c) of the raw
  output** (`modRun_inter_integral`, `thm311_ii_c_nonInterference`). **Proved.** The datum
  `M^⊛_MOD(∘D^⊚) ⊆ ∏_{v ∈ V} K_v` of the raw output (c) (`Raw.modRun`), intersected with the
  elements integral at every `v ∈ V` (norm `≤ 1` at `V^non` and `V^arc`), is the set of local
  images of the roots of unity of `F_mod`. Inputs: WP-C2's `MMODk_eq` (the datum is the image of
  `F_mod^×`) and `LogLink.nonInterference` (Kronecker; Mathlib's `NumberField.Embeddings`).
* **(c), log-Kummer correspondence for `M^⊛_MOD`** (`logLink_modRun_integral`,
  `thm311_ii_c_logKummer`). **Proved.** For an element of the datum (c) integral at every place,
  the log-link of every `F`-prime-strip sends its unit component at every `v ∈ V^non` to `0`
  (it is a root of unity, by the non-interference, and then (b) applies).

## By construction / restatements (not proofs of the paper's statements)

* `kumPacket n j p` is WP-A3's `TensorPacket.modelEquiv` at the identity identifications
  `Prc(n,∘D⊢_T)_{j,t,v} = B(G_v)⁰` (the coric strips are `B(G_v)⁰` on the nose). The factor
  `K_v` of WP-A3's packets is `𝓘^ℚ(G_v)` through the Kummer identification `O^×(G_v) ⊗ ℚ ≅ K_v`
  of `Reconstruction` (`kvAct`, `LogLink.gvEquivKv`), so on each factor the "Kummer isomorphism"
  is the identity of `K_v`: **it holds by construction** that `kumPacket` maps a Frobenius-like
  tensor to the class of the same tensor. Its dependency, precisely: it depends on `n` not at all
  (the coric procession does not depend on `n`), on `j`, `p` only through the index sets.
* **The Frobenius-like side is the model's**, as in WP-L and WP-K: `frobRegion H m t v` does not
  depend on `H`, `m` or `t` (WP-K's `frobRegion_eq`, holds by construction: the field `k∼` of the
  log-links is the model's, read through the chosen Kummer identifications). So the `m`-uniformity
  of (Ind3) (the same integral structure contains the regions of **all** vertices `m` of the
  column) is real as a statement but is not tested by different regions for different `m`.
* The comparison of the Kummer identification of the packets (`kvAct`, `Reconstruction`) with
  WP-A1's `kummerTaut'` (used by WP-K's `kumRegion`, on the group-theoretic log-shells of
  `k∼(G_v)`) is **not formalised**; this file uses only the former.
* `thm311_ii_a_logVol` restates WP-L's `logLink_prop12_iii` (Prop. 1.2 (iii) at one place) for the
  strips of the vertices; it is the single-factor ingredient of Prop. 3.9 (iv) and holds for every
  `F`-prime-strip alike.

## Not done (Theorem 3.11 (ii) is not fully stated)

* (a): `V^arc` (Prop. 3.5 (ii)(b), no archimedean packets); Prop. 3.9 (iv) for packets (the
  log-volume compatibility of the log-links on the `ℚ`-spans of the packets); the region of (a)
  as an `F⊢×μ`-prime-strip isomorphism `I(S^±_{j+1}; n,mF_{v_ℚ}) ⥲ I(S^±_{j+1}; n,∘D⊢_{v_ℚ})`
  (the Frobenius-like packets of a vertex are not constructed).
* (b): the splitting monoids `Ψ^⊥_{F_LGP}`, `Ψ^⊥_LGP` and their Kummer isomorphism are **not
  constructed** (no theta values: WP-B0c's class is conditional, WP-B2a's evaluation is not
  transported to the genuine `Π_v`; the Hodge theaters of the lattice carry no Gaussian monoids).
  Only the unit portion (above) and WP-K's `kumSplit` (units modulo `μ`) exist.
* (c): the Frobenioids `F^⊛_MOD`, `F^⊛_mod`, `F^{⊛ℝ}`, the `F⊩`-prime-strips and the
  per-label copies `j ∈ F^⋇_l`; the statement that `M^⊛_mod` is **not** log-link compatible
  (Rem. 3.10.1 (i), a non-existence statement about Frobenioid isomorphisms) is **not
  formalised**. (WP-MOD, `Multiradial/ModFrob/`: `F^⊛_MOD`, `F^⊛_mod` and their realifications
  for the datum (c), one copy per label, their equivalence, degrees, and the "MOD" clause of
  (ii)(c).)
-/

noncomputable section

namespace Iut.Multiradial

open CategoryTheory NumberField Iut.Frobenioid Iut.Reconstruction Iut.Multiradial.Theater
  Iut.Multiradial.PrimeStrip Iut.Multiradial.LogShell Iut.LocalConstruct Iut.HodgeTheater
  PadicLogVolume PadicField
open scoped TensorProduct Valued

namespace Kummer

/-! ### The kernel of the `p`-adic logarithm on units (generic) -/

section Generic

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Valued k (WithZero (Multiplicative ℤ))]
  [Valuation.RankOne (Valued.v : Valuation k (WithZero (Multiplicative ℤ)))]
  [Algebra ℚ_[p] k] [FiniteDimensional ℚ_[p] k] [CompleteSpace k] [CharZero k]
  (hball : ∀ x : k, ‖x‖ ≤ 1 ↔ nrm p k x ≤ 1)

/-- **The kernel of `log` on `O^×_k` is the torsion**: `log u = 0` iff `u` is a root of unity
(`LogLink.exists_pow_eq_one_of_logU_eq_zero` for `→`; `log` is a homomorphism to a
`ℚ`-vector space for `←`). -/
theorem logU_eq_zero_iff (u : unitGroup p k) :
    (logU hball u).toAdd = 0 ↔ ∃ n : ℕ, n ≠ 0 ∧ u ^ n = 1 := by
  refine ⟨LogLink.exists_pow_eq_one_of_logU_eq_zero hball, fun ⟨n, hn, hu⟩ => ?_⟩
  have h : (n : k) * (logU hball u).toAdd = 0 := by
    rw [← nsmul_eq_mul, ← toAdd_pow, ← map_pow, hu, map_one, toAdd_one]
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hn)

end Generic

variable {D : InitialThetaData.{0}}

/-! ### (a) The Frobenius-like tensor packets and the integral structures -/

/-- **The Frobenius-like region read in `K_v`**: the `x ∈ K_v` with `ι(x)` in WP-K's
`frobRegion H m t v` (units of the strip with label `t` of the vertex `m - m′` and their
`m′`-th log-iterates, `m′ ≥ 0`). -/
def frobK (H : ℤ → HT D) (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D) : Set (Kv D v) :=
  LogLink.iotaV v ⁻¹' frobRegion H m t v

/-- **The Frobenius-like region lies in the log-shell `𝓘_{K_v}`** (WP-K's
`frobRegion_subset_logShell`, from WP-L's `logIterSet_subset_logShell`; `ι` is injective). -/
theorem frobK_subset_logShell (H : ℤ → HT D) (m : ℤ) (t : ZMod D.ℓ) (v : Vnon D) :
    frobK H m t v ⊆ Iut.logShell (Kv D v) (pv D v) := fun x hx => by
  obtain ⟨y, hy, hyx⟩ := frobRegion_subset_logShell H m t v hx
  rwa [(LogLink.iotaV v).injective hyx] at hy

/-- An element of `𝓘_{K_v}` gives an element of the log-shell of the factor `K_v` of the
packets at `p` (`v ∣ p`). -/
theorem factorMk_mem_factorShells {p : Nat.Primes} (v : Vp D p) {x : Kv D v.1}
    (hx : x ∈ Iut.logShell (Kv D v.1) (pv D v.1)) :
    factorMk p (placeOf v.1) x ∈ factorShells D p v := by
  have hp : (p : ℕ) = pv D v.1 := v.2.symm
  exact ⟨x, (congrArg (fun q : ℕ => x ∈ Iut.logShell (Kv D v.1) q) hp).mpr hx, rfl⟩

/-- **The Frobenius-like tensor packet of the capsule `j` at `p`, vertex `m` of the column `H`**
(IUT III, Proposition 3.5 (ii)(a), (1) and (2)): the `ℤ_p`-span, in the model packet
`⊗_{ℚ_p, t ≤ j} ⊕_{v ∣ p} K_v`, of the tensors `⊗_t (x_{t,v})_{v ∣ p}` with every
`x_{t,v} ∈ frobK H m t v` (label `t` read in `F_l`). -/
def frobLattice (H : ℤ → HT D) (m : ℤ) (j : ℕ) (p : Nat.Primes) :
    AddSubgroup (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) :=
  AddSubgroup.closure {z | ∃ r ∈ padicIntSet p, ∃ x : Fin (j + 1) → ∀ v : Vp D p, Kv D v.1,
    (∀ (t : Fin (j + 1)) (v : Vp D p), x t v ∈ frobK H m ((t : ℕ) : ZMod D.ℓ) v.1) ∧
      z = r • PiTensorProduct.tprod ℚ_[p] fun t v => factorMk p (placeOf v.1) (x t v)}

/-- **The Frobenius-like tensor packet lies in the integral structure `⊗_t ⊕_v 𝓘_v` of the model
packet.** -/
theorem frobLattice_le_modelLattice (H : ℤ → HT D) (m : ℤ) (j : ℕ) (p : Nat.Primes) :
    frobLattice H m j p ≤ modelLattice D j p := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨r, hr, x, hx, rfl⟩
  exact LinAutFamily.gen_mem_packetLattice hr _ fun t v =>
    factorMk_mem_factorShells v (frobK_subset_logShell H m _ v.1 (hx t v))

/-- **The identity identifications of the coric capsule**: the constituents of
`Prc(n,∘D⊢_T)` are the tautological `∘D⊢_v = B(G_v)⁰` on the nose. -/
def coricFrames (n : ℤ) (j : Fin (lstar D + 1)) (p : Nat.Primes) :
    Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat (coricProc D n) j p) :=
  fun _ _ => CategoryTheory.Equivalence.refl

/-- **The tensor product of the Kummer isomorphisms, at the coric capsule `j`**: the model packet
`⊗_{ℚ_p, t ≤ j} ⊕_{v ∣ p} K_v` (in which the Frobenius-like elements are read) onto the tensor
packet `I^ℚ(Prc(n,∘D⊢_T)_j)_p` of WP-A3, through the identity identifications. On each factor this
is the identity of `K_v`, which *is* `𝓘^ℚ(G_v)` through the Kummer identification of
`Reconstruction` built into WP-A3's packets (holds by construction). -/
def kumPacket (n : ℤ) (j : Fin (lstar D + 1)) (p : Nat.Primes) :
    (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1)) ≃
      TensorPacket (coricProc D n) j p :=
  TensorPacket.modelEquiv (coricProc D n) j p (coricFrames n j p)

/-- **IUT III, Proposition 3.5 (ii)(a), tensor-packet form, at `p ∈ V^non_ℚ`, and the (Ind3)
inclusion of Theorem 3.11 (ii)**: for every vertex `m` of the column `H`, the image of the
Frobenius-like tensor packet under the tensor product of the Kummer isomorphisms lies in the
integral structure `I(Prc(n,∘D⊢_T)_j)_p` of the coric packet, i.e. in the datum (a) of the raw
output (`Raw.integralRun`, WP-RAW2). Proved (`frobLattice_le_modelLattice`,
`mk_mem_packetIntegral_iff`). -/
theorem kumPacket_frobLattice_subset (H : ℤ → HT D) (n m : ℤ) (j : Fin (lstar D + 1))
    (p : Nat.Primes) :
    kumPacket n j p '' (frobLattice H m j p : Set _) ⊆ Raw.integralRun D (coricProc D n) j p := by
  rintro _ ⟨z, hz, rfl⟩
  exact (mk_mem_packetIntegral_iff (coricProc D n) j p (coricFrames n j p) z).2
    (frobLattice_le_modelLattice H m j p hz)

/-! ### (a) Log-volumes -/

/-- **The log-volume of a region read through identifications** (IUT III, Proposition 3.9 (ii),
compatibility of the mono-analytic and holomorphic log-volumes through the identifications): for
every input `P` and every family of identifications `e`, the log-volume of the image of a region
`S` of the model packet under `[(e, −)]` is the concrete log-volume of the projection of `S` to the
summand `⊗_t K_{c t}`. From WP-A3's `packetVol_eq` and the injectivity of `[(e, −)]`. -/
theorem packetVol_mk_image (P : Input D) (j : Fin (lstar D + 1)) (p : Nat.Primes)
    (e : Packet.Frames (G := fun v : Vp D p => Gv D v.1) (capsuleCat P j p))
    (c : Fin (j + 1) → Vp D p)
    (S : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1))) :
    packetVol P j p c (TensorPacket.modelEquiv P j p e '' S) =
      componentVol (.finite p) (fun t => placeOf (c t).1)
        (LinAutFamily.packetProj ℚ_[p] c '' S) := by
  rw [packetVol_eq P j p c _ e]
  congr 2
  ext x
  exact (TensorPacket.modelEquiv P j p e).injective.mem_set_image

/-- **The Kummer isomorphism of packets is compatible with the log-volumes** (IUT III,
Theorem 3.11 (ii)(a), "compatible with the respective log-volumes [cf. Proposition 3.9, (ii)]",
at `p ∈ V^non_ℚ`, summand `c`). -/
theorem packetVol_kumPacket (n : ℤ) (j : Fin (lstar D + 1)) (p : Nat.Primes)
    (c : Fin (j + 1) → Vp D p)
    (S : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1))) :
    packetVol (coricProc D n) j p c (kumPacket n j p '' S) =
      componentVol (.finite p) (fun t => placeOf (c t).1)
        (LinAutFamily.packetProj ℚ_[p] c '' S) :=
  packetVol_mk_image (coricProc D n) j p (coricFrames n j p) c S

/-! ### (b) The log-links on torsion units -/

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv

/-- **The log-link sends exactly the roots of unity to `0`** (IUT III, Proposition 3.5 (ii)(c):
"the only portions of these actions that are possibly related to one another via these log-links
are the indeterminacies with respect to multiplication by roots of unity in the domains of the
log-links, that is to say, indeterminacies at `m` that correspond, via the log-link, to 'addition
by zero'"): for every `F`-prime-strip `P` and `v ∈ V^non`, a unit `u ∈ O^×_{K_v}` is sent to `0`
by the log-link of `P`, read through `log(P)_v ≅ C_v`, iff `u` is a root of unity. Proved, from
WP-L's `logRingEquiv_logLinkUnits_unitOfKv` and `logU_eq_zero_iff`. -/
theorem logLink_unitOfKv_eq_zero_iff (P : FStrip D) (v : Vnon D)
    (u : unitGroup (pv D v) (Kv D v)) :
    LogLink.logRingEquiv (pv D v) (LogLink.logLinkUnits P v (LogLink.unitOfKv v u)) = 0 ↔
      ∃ n : ℕ, n ≠ 0 ∧ u ^ n = 1 := by
  rw [LogLink.logRingEquiv_logLinkUnits_unitOfKv, ← map_zero (LogLink.iotaV v)]
  exact ⟨fun h => (logU_eq_zero_iff hball_auto u).1 ((LogLink.iotaV v).injective h),
    fun h => by rw [(logU_eq_zero_iff hball_auto u).2 h]⟩

/-! ### (c) Non-interference of `M^⊛_MOD` with the local integers -/

/-- The elements of `∏_{v ∈ V^non} K_v × ∏_{v ∈ V^arc} K_v` integral at every place of `V`
(the domains of the log-links at every place, IUT III, Proposition 3.10 (ii):
`∏_{v ∈ V} Ψ_log(F_v)` read in the local fields). -/
def integralAll (D : InitialThetaData.{0}) : Set (Raw.ModAmbient D) :=
  {y | (∀ w, ‖y.1 w‖ ≤ 1) ∧ ∀ w, ‖y.2 w‖ ≤ 1}

theorem locMod_mem_integralAll_iff {x : Fmod D} :
    Global.locMod D x ∈ integralAll D ↔
      (∀ w : FinitePlace (Fmod D), w x ≤ 1) ∧ ∀ w : InfinitePlace (Fmod D), w x ≤ 1 := by
  refine and_congr (forall_congr' fun w => ?_) (forall_congr' fun w => ?_)
  · exact LogLink.norm_embFin_le_one_iff D w x
  · change ‖Global.embArc D w x‖ ≤ 1 ↔ _
    rw [Global.norm_embArc]

/-- **IUT III, Proposition 3.10 (ii), first display, for the datum (c) of the raw output**:
`M^⊛_MOD(∘D^⊚) ∩ ∏_{v ∈ V} Ψ_log = M^⊛μ_MOD`. The datum `Raw.modRun D P` (for every input `P`),
intersected with the elements integral at every `v ∈ V`, is the set of local images of the roots
of unity of `F_mod`. Proved, from WP-C2's `MMODk_eq` and `LogLink.nonInterference` (a nonzero
element of a number field integral at every place is a root of unity, [Lang] p. 144). -/
theorem modRun_inter_integral (P : Input D) :
    integralAll D ∩ Raw.modRun D P =
      {y | ∃ x : (Fmod D)ˣ, (∃ n : ℕ, 0 < n ∧ (x : Fmod D) ^ n = 1) ∧
        y = Global.locMod D (x : Fmod D)} := by
  change _ ∩ Global.MMODk (DCircCat.ofThetaData D) = _
  rw [Global.MMODk_eq]
  ext y
  constructor
  · rintro ⟨hy, ⟨x, rfl⟩⟩
    exact ⟨x, (LogLink.nonInterference x.ne_zero).1 (locMod_mem_integralAll_iff.1 hy), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨locMod_mem_integralAll_iff.2 ((LogLink.nonInterference x.ne_zero).2 hx), ⟨x, rfl⟩⟩

/-- **The log-Kummer correspondence for `M^⊛_MOD`** (IUT III, Theorem 3.11 (ii), "the only
portions of the domains of these isomorphisms that are possibly related to one another via the
log-links consist of roots of unity", for the first line of (c); Proposition 3.10 (ii)): if
`x ∈ F_mod^×` has its local images in the domains of the log-links at every place of `V`, then for
every `F`-prime-strip `P` and every `v ∈ V^non`, the log-link of `P` sends the unit `x_v` to `0`.
Proved (`modRun_inter_integral`, `logLink_unitOfKv_eq_zero_iff`). -/
theorem logLink_modRun_integral (P : FStrip D) {x : (Fmod D)ˣ}
    (hx : Global.locMod D (x : Fmod D) ∈ integralAll D) (v : Vnon D)
    (u : unitGroup (pv D v) (Kv D v)) (hu : ((u : (Kv D v)ˣ) : Kv D v) = LogLink.embFin D v x) :
    LogLink.logRingEquiv (pv D v) (LogLink.logLinkUnits P v (LogLink.unitOfKv v u)) = 0 := by
  obtain ⟨n, hn, hxn⟩ := (LogLink.nonInterference x.ne_zero).1 (locMod_mem_integralAll_iff.1 hx)
  refine (logLink_unitOfKv_eq_zero_iff P v u).2 ⟨n, hn.ne', ?_⟩
  apply Subtype.ext
  apply Units.ext
  change ((u : (Kv D v)ˣ) : Kv D v) ^ n = 1
  rw [hu, LogLink.embFin, ← map_pow, ← map_pow, hxn, map_one, map_one]

end Kummer

/-! ### Instances at WP-Λ's log-theta-lattice -/

variable (D : InitialThetaData.{0})

/-- **Theorem 3.11 (ii)(a), (Ind3), tensor packets at `p ∈ V^non_ℚ`, for the `n`-th column of the
log-theta-lattice built from `D`** (`Kummer.kumPacket_frobLattice_subset` at
`m ↦ ht D (n, m)`): for every `m`, the Kummer image of the Frobenius-like tensor packet of the
vertex `(n, m)` lies in the integral structure of the raw output at `Prc(n,∘D⊢_T)`. -/
theorem thm311_ii_a_packet (n m : ℤ) (j : Fin (lstar D + 1)) (p : Nat.Primes) :
    Kummer.kumPacket n j p '' (Kummer.frobLattice (fun m' => ht D (n, m')) m j p : Set _) ⊆
      Raw.integralRun D (coricProc D n) j p :=
  Kummer.kumPacket_frobLattice_subset (fun m' => ht D (n, m')) n m j p

/-- **Theorem 3.11 (ii)(a), log-volumes** (Prop. 3.9 (ii)): the Kummer isomorphism of packets at
`Prc(n,∘D⊢_T)` preserves the log-volume of every region of every summand
(`Kummer.packetVol_kumPacket`). -/
theorem thm311_ii_a_vol (n : ℤ) (j : Fin (lstar D + 1)) (p : Nat.Primes)
    (c : Fin (j + 1) → Vp D p)
    (S : Set (⨂[ℚ_[p]] _ : Fin (j + 1), ∀ v : Vp D p, Factor D.Kt p (placeOf v.1))) :
    packetVol (coricProc D n) j p c (Kummer.kumPacket n j p '' S) =
      componentVol (.finite p) (fun t => placeOf (c t).1)
        (LinAutFamily.packetProj ℚ_[p] c '' S) :=
  Kummer.packetVol_kumPacket n j p c S

attribute [local instance] padicAlg LogLink.finiteDimensional_Kv

/-- **The single-factor ingredient of Proposition 3.9 (iv)** at the vertex `a` of the lattice,
label `t`, `v ∈ V^non`: WP-L's `logLink_prop12_iii` (Prop. 1.2 (iii)) for the `F`-prime-strip
with label `t` of `ht D a`. A **restatement**: it holds for every `F`-prime-strip alike. -/
theorem thm311_ii_a_logVol (a : ℤ × ℤ) (t : ZMod D.ℓ) (v : Vnon D) {c : Kv D v}
    (hc : ‖c - 1‖ ≤ ‖2 * ((pv D v : ℕ) : Kv D v)‖) {r : ℝ}
    (hr : r ≤ ‖2 * ((pv D v : ℕ) : Kv D v)‖) [MeasurableSpace (Kv D v)] [BorelSpace (Kv D v)]
    (μ : MeasureTheory.Measure (Kv D v)) [μ.IsAddLeftInvariant] :
    (∀ w ∈ Metric.closedBall c r, ∃ hw : ‖w - 1‖ < 1,
        LogLink.logRingEquiv (pv D v)
            (LogLink.logLinkUnits ((ht D a).FT (Kummer.labelAt (ht D a) t)) v
              (LogLink.unitOfKv v (principalToUnitGroup hball_auto hw))) =
          LogLink.iotaV v (padicLog w)) ∧
      padicLog '' Metric.closedBall c r = Metric.closedBall (padicLog c) r ∧
      μ (padicLog '' Metric.closedBall c r) = μ (Metric.closedBall c r) :=
  LogLink.logLink_prop12_iii v _ hc hr μ

/-- **Theorem 3.11 (ii)(b), the roots-of-unity clause on the unit portions**, at the vertex `a`,
label `t`, `v ∈ V^non` (in particular `v ∈ V^bad`, where the units of `Ψ^⊥` are `μ_{2l}`): the
log-link of the strip with label `t` of `ht D a` sends a unit of `O^×_{K_v}` to `0` iff it is a
root of unity (`Kummer.logLink_unitOfKv_eq_zero_iff`). The splitting monoids themselves are not
constructed (module docstring). -/
theorem thm311_ii_b_log (a : ℤ × ℤ) (t : ZMod D.ℓ) (v : Vnon D)
    (u : unitGroup (pv D v) (Kv D v)) :
    LogLink.logRingEquiv (pv D v)
        (LogLink.logLinkUnits ((ht D a).FT (Kummer.labelAt (ht D a) t)) v
          (LogLink.unitOfKv v u)) = 0 ↔
      ∃ n : ℕ, n ≠ 0 ∧ u ^ n = 1 :=
  Kummer.logLink_unitOfKv_eq_zero_iff _ v u

/-- **Theorem 3.11 (ii)(c) / Proposition 3.10 (ii), non-interference**, for the datum (c) of the
raw output at `Prc(n,∘D⊢_T)` (`Kummer.modRun_inter_integral`). -/
theorem thm311_ii_c_nonInterference (n : ℤ) :
    Kummer.integralAll D ∩ Raw.modRun D (coricProc D n) =
      {y | ∃ x : (Fmod D)ˣ, (∃ k : ℕ, 0 < k ∧ (x : Fmod D) ^ k = 1) ∧
        y = Global.locMod D (x : Fmod D)} :=
  Kummer.modRun_inter_integral (coricProc D n)

/-- **Theorem 3.11 (ii)(c), log-Kummer correspondence for `M^⊛_MOD`** at the vertex `a`, label `t`
(`Kummer.logLink_modRun_integral`): an element of `F_mod^×` integral at every place of `V` has
its units sent to `0` by the log-links of the strips of `ht D a`. -/
theorem thm311_ii_c_logKummer (a : ℤ × ℤ) (t : ZMod D.ℓ) {x : (Fmod D)ˣ}
    (hx : Global.locMod D (x : Fmod D) ∈ Kummer.integralAll D) (v : Vnon D)
    (u : unitGroup (pv D v) (Kv D v)) (hu : ((u : (Kv D v)ˣ) : Kv D v) = LogLink.embFin D v x) :
    LogLink.logRingEquiv (pv D v)
        (LogLink.logLinkUnits ((ht D a).FT (Kummer.labelAt (ht D a) t)) v
          (LogLink.unitOfKv v u)) = 0 :=
  Kummer.logLink_modRun_integral _ hx v u hu

end Iut.Multiradial

end
