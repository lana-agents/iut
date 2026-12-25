/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Multiradial.Lattice.LogLinkHT
import Iut.Multiradial.LogLink.Prop12

/-!
# WP-L's vertical line of log-links at the level of Hodge theaters (MR30 Phase I, WP-Λ)

WP-L (`Multiradial/LogLink/Prop12.lean`) builds the tautological vertical line of `F`-prime-strips
`logIter P : ℕ → FStrip D` (`F_{n+1} := log(F_n)`) with the identity log-links `logIterLink`.
Here the same is done for object-level Hodge theaters `A : HT D`:

* **`HT.log A`**: the Hodge theater whose `F`-prime-strips (`†F_>` of the Θ-Hodge theater, the
  constituents of `†F_T`, `†F_J`) are the `log(−)` (WP-L's `logLink`) of those of `A`; everything
  else (the index group, the global part `†F^⊚ ⇢ †F^⊛`, `†D^⊚±`, the bridges, the tempered
  Frobenioids and `†F^⊩_mod`) is that of `A`. This is well defined because `log(†F)` has the
  `D`-prime-strip of `†F` on the nose (`logLink_toD`, `rfl`), so the bridges of `A` are bridges of
  `HT.log A`. The hull classes of `HT.log A` at `V^bad` are those of `A` followed by a **chosen**
  class `†F_v ≅ log(†F_v)` (`logFrobClass`, through the isomorphisms of both with `C_v`).
  **Inputs used:** `A`, the chosen Kummer identifications of WP-L, and that chosen class.
* **`HT.logLinkCan A`**: the log-link `A →log HT.log A` (IUT III, Prop. 1.3 (i)) lying over the
  identity of the associated `D`-data, with the identity classes `log(†F_□) = log(†F_□)`: the
  analogue of WP-L's `logIterLink` (identity of `log(F_n)`). **No hypotheses.** So the full
  log-link `fullLogLink A (HT.log A)` is nonempty unconditionally (`fullLogLink_log_nonempty`),
  whereas between arbitrary Hodge theaters nonemptiness uses IUT I, Cor. 5.3 (ii)
  (`fullLogLink_nonempty`).
* **`HT.logIter A n`**: the vertical line `A, log A, log(log A), …`; `logIter_FJ`: its
  `F`-prime-strips of `†F_J` are WP-L's `logIter` of those of `A` (**by construction**, `rfl` at
  each step; likewise for `†F_T` and `†F_>`, not stated: the index group of `logIter A n` is that of
  `A` only up to unfolding the recursion);
  `logIter_toDHT`: the associated `D-Θ^{±ell}NF`-Hodge theater is that of `A` at every level
  (**by construction**: IUT III, Prop. 1.2 (i), Thm. 1.5 (i) on the nose for this line, not a proof
  of the coricity statements for arbitrary log-links, which is `HTLogLink.toD_bijective`).
-/

noncomputable section

namespace Iut.Multiradial.Theater

open PrimeStrip Iut.Multiradial.LogLink Iut.HodgeTheater

variable {D : InitialThetaData.{0}}

/-- **A chosen class `†F_v ≅ log(†F_v)`** at `v ∈ V^non`: an isomorphism `†F_v ≅ C_v` followed by
the inverse of one `log(†F_v) ≅ C_v` (both exist; chosen). -/
def logFrobClass {v : Vnon D} (X : FComp D v) : FrobCat.IsoClass X.F (logFrobOf X) :=
  FrobCat.IsoClass.mk (FrobCat.Iso.trans X.equiv_model.some (logFCompOf X).equiv_model.some.symm)

/-- **`log` of a Θ-Hodge theater**: `log(†F_>)` with the same tempered Frobenioids and
`†F^⊩_mod`; the hull classes are followed by the chosen `logFrobClass`. -/
def ThetaHT.log {T : TempSlot D} (A : ThetaHT D T) : ThetaHT D T where
  F := logLink A.F
  temp := A.temp
  hullCls v hv := (A.hullCls v hv).trans (logFrobClass (A.F.non.comp v))
  rlf := A.rlf
  link := A.link

namespace HT

/-- **`log` of a Hodge theater** (see the module docstring): the `F`-prime-strips are replaced by
their `log(−)`, everything else is kept. -/
def log (A : HT D) : HT D where
  theta := ThetaHT.log A.theta
  T := A.T
  FT t := logLink (A.FT t)
  FJ j := logLink (A.FJ j)
  nf := A.nf
  DcircPm := A.DcircPm
  phiNF := A.phiNF
  phiEll := A.phiEll
  isNF := A.isNF
  isEll := A.isEll

/-- **`log A` has the associated `D-Θ^{±ell}NF`-Hodge theater of `A`**, on the nose; true by
construction (`rfl`, from `logLink_toD`). -/
theorem log_toDHT (A : HT D) : (log A).toDHT = A.toDHT := rfl

/-- **The canonical log-link `A →log log A`** (IUT III, Prop. 1.3 (i)): it lies over the identity
of the associated `D`-data, and its log-links are the identity classes of the `log(†F_□)`. No
hypotheses. -/
def logLinkCan (A : HT D) : HTLogLink A (log A) where
  Ξ := ((FStrip.isoClassToD (P := logLink A.theta.F) (Q := logLink A.theta.F)
      (FStrip.Iso.cls (FStrip.Iso.refl _)) : A.theta.toD.IsoClass (log A).theta.toD),
    ((DHT.Iso.refl A.toDHT).toClass : DHT.IsoClass A.toDHT (log A).toDHT))
  F := FStrip.Iso.cls (P := logLink A.theta.F) (Q := logLink A.theta.F) (FStrip.Iso.refl _)
  FT t := FStrip.Iso.cls (P := logLink (A.FT t)) (Q := logLink (A.FT t)) (FStrip.Iso.refl _)
  FJ j := FStrip.Iso.cls (P := logLink (A.FJ j)) (Q := logLink (A.FJ j)) (FStrip.Iso.refl _)
  over_F := rfl
  over_FT _ := rfl
  over_FJ _ := rfl

/-- **The full log-link `A →log log A` is nonempty**, with no hypotheses (`logLinkCan`). -/
theorem fullLogLink_log_nonempty (A : HT D) : (fullLogLink A (log A)).Nonempty :=
  ⟨logLinkCan A, Set.mem_univ _⟩

/-- **The vertical line of Hodge theaters** `A, log A, log(log A), …` (the `HT`-level analogue of
WP-L's `logIter`). -/
def logIter (A : HT D) : ℕ → HT D
  | 0 => A
  | n + 1 => log (logIter A n)

/-- The canonical log-links `logIter A n →log logIter A (n + 1)` of the vertical line. -/
def logIterLink (A : HT D) (n : ℕ) : HTLogLink (logIter A n) (logIter A (n + 1)) :=
  logLinkCan (logIter A n)

/-- **The `F`-prime-strips of the capsule `†F_J` along the vertical line are WP-L's
`logIter`** of those of `A`; true by construction. -/
theorem logIter_FJ (A : HT D) (j : JStar D) :
    ∀ n, (logIter A n).FJ j = Iut.Multiradial.LogLink.logIter (A.FJ j) n
  | 0 => rfl
  | n + 1 => congrArg logLink (logIter_FJ A j n)

/-- **The associated `D-Θ^{±ell}NF`-Hodge theater is the same at every level** of the vertical
line, on the nose; true by construction (`log_toDHT`). -/
theorem logIter_toDHT (A : HT D) : ∀ n, (logIter A n).toDHT = A.toDHT
  | 0 => rfl
  | n + 1 => (log_toDHT (logIter A n)).trans (logIter_toDHT A n)

end HT

end Iut.Multiradial.Theater
