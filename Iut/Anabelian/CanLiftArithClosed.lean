/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Anabelian.CoreAscent
import Pi1.Orbicurve.EllipticArith

/-!
# The non-CM arithmetic case of [CanLift], Proposition 2.7, over algebraically closed fields

[CanLift], Proposition 2.7 (`references/canlift.txt` l.572–577) is stated over an
**algebraically closed** field `k` of characteristic `0`: "Let `k` be an algebraically closed
field of characteristic `0`; let `X` be a punctured hemi-elliptic orbicurve over `k`. [...]
Finally, there exist precisely 4 isomorphism classes of `k`-arithmetic `X`, which are described
explicitly in [Take2], Theorem 4.1, (i)."

* `CanLift27ArithNonCMAlgClosed`: the named statement (debts.txt line
  `CanLift27ArithNonCMAlgClosed`) that over an algebraically closed field `k` of characteristic
  `0` (in `Type`), `E ∖ {0}` is `k`-arithmetic (pi1's `AffOrbicurve.IsArithmetic`) when `j(E)` is
  one of the two non-CM exceptional values `AffOrbicurve.excJNonCM = {2¹⁴·31³/5³, 2²·73³/3⁴}`.
  This is the non-CM half of the third assertion of [CanLift], Proposition 2.7, with the four
  arithmetic classes of [Take2], Thm. 4.1 (i) identified by their `j`-invariants. That
  identification is **not** in [CanLift] or [Take2]: it is taken from J. Sijsling,
  *Canonical models of arithmetic (1; ∞)-curves* (arXiv:1707.01158), Table 4, as in pi1's
  docstring of `AffOrbicurve.excJ`; **(verify)**. [CanLift] states it for the punctured
  hemi-elliptic orbicurve `(E ∖ {0})/±1`; its proof uses that `Loc_k` of it and of its double
  cover `E ∖ {0}` coincide ("the terminal object in `Lock(X) = Lock(Y)`"), so the two have the
  same arithmeticity (not formalised). **Not proved.**
* `canLift27ArithNonCMAlgClosed_of_canLift27ArithNonCM`: pi1's `CanLift27ArithNonCM.{0}`
  (all fields of characteristic `0`) implies it (restriction; proved).
* **`j_notMem_excJNonCM_of_isCoreOf`** (proved): over **any** field `K` of characteristic `0` in
  `Type`, if `(E ∖ 0)/±1` is the `K`-core of `E ∖ 0`, then `j(E) ∉ excJNonCM`, given
  `CanLift27ArithNonCMAlgClosed`. Proof: by `CoreAscent.isCoreOf_hemi_baseChange` (proved;
  [CanLift] Prop. 2.3 (i) for this curve and this core) `(E_{K̄} ∖ 0)/±1` is the `K̄`-core of
  `E_{K̄} ∖ 0` for `K̄ = AlgebraicClosure K`, so `E_{K̄} ∖ 0` is not `K̄`-arithmetic, while
  `j(E_{K̄}) = j(E)`.

This replaces the use of pi1's `CanLift27ArithNonCM.{0}` (stated over every field of
characteristic `0`) in the derivation of the `j`-condition of initial Θ-data
(`HodgeTheater.j_notMem_excJ`).
-/

noncomputable section

open AffOrbicurve

namespace Iut.Anabelian

/-- **[CanLift], Proposition 2.7, third assertion, non-CM part, over algebraically closed
fields** (with the [Take2] Thm. 4.1 (i) classes identified by their `j`-invariants, Sijsling
Table 4, **(verify)**): over an algebraically closed field `k` of characteristic `0`, if
`j(E) ∈ {2¹⁴·31³/5³, 2²·73³/3⁴}`, then `E ∖ {0}` is `k`-arithmetic. Named statement, **not
proved** (debts.txt `CanLift27ArithNonCMAlgClosed`). -/
def CanLift27ArithNonCMAlgClosed : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (E : WeierstrassCurve k) [E.IsElliptic],
    (∃ c ∈ excJNonCM, E.j = (c : k)) → IsArithmetic (punctured E)

/-- pi1's `CanLift27ArithNonCM.{0}` (over every field of characteristic `0`) implies the
algebraically closed case. -/
theorem canLift27ArithNonCMAlgClosed_of_canLift27ArithNonCM (h : CanLift27ArithNonCM.{0}) :
    CanLift27ArithNonCMAlgClosed :=
  fun k _ _ _ E _ hE => h k E hE

/-- **The non-CM exceptional `j` are excluded by the core property**, over any field `K` of
characteristic `0`, given `CanLift27ArithNonCMAlgClosed`: if `(E ∖ 0)/±1` is the `K`-core of
`E ∖ 0`, then `j(E) ∉ excJNonCM`. Proved from the ascent `CoreAscent.isCoreOf_hemi_baseChange`
to `AlgebraicClosure K`. -/
theorem j_notMem_excJNonCM_of_isCoreOf (h : CanLift27ArithNonCMAlgClosed) {K : Type} [Field K]
    [CharZero K] (E : WeierstrassCurve K) [E.IsElliptic]
    (hcore : IsCoreOf (punctured E) (hemi E)) : ∀ c ∈ excJNonCM, E.j ≠ (c : K) := by
  intro c hc hjc
  let L := AlgebraicClosure K
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  haveI : (E.baseChange L).IsElliptic := inferInstanceAs (E.map (algebraMap K L)).IsElliptic
  have hL := CoreAscent.isCoreOf_hemi_baseChange (L := L) E hcore
  refine h L (E.baseChange L) ⟨c, hc, ?_⟩ ⟨_, hL⟩
  change (E.map (algebraMap K L)).j = _
  rw [WeierstrassCurve.map_j, hjc, map_ratCast]

end Iut.Anabelian
