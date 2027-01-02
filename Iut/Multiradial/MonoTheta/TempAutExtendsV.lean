/-
Copyright (c) 2027 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Iut.Anabelian.AdicCompletion
import Iut.Anabelian.AndreProfCompletion
import Iut.Anabelian.TempProfCompletion
import Iut.Multiradial.MonoTheta.TempEtaleDense
import Iut.Multiradial.PrimeStrip.FieldLiftNF

/-!
# `TempAutExtends (X̲_v)` from `TempFinIndexOpen` (WP-TAE)

`PrimeStrip.TempAutExtends X` (debt of the same name, used at `v ∈ V^bad`) asks that every
continuous automorphism of `X.temperedPi1` extend along `X.tempToEtale` to `X.genuinePi1`. It
is proved here (no longer an independent input) from:

* the density of `X.tempToEtale` — at `X̲_v` this is `TempEtaleDenseV D v`
  (`Orbicurve.denseRange_tempToEtale_of_galois`, with `Xv_pm`), proved from the existing named debts
  `PivCountable D v`, `PivGalSurj D v` (`tempEtaleDenseV_of_piv`, WP-TED);
* the new named debt `Orbicurve.TempFinIndexOpen (Xv D v)` ([AbsTopI] §4,
  `references/abstop1.txt` l.3228–3241; model caveat, see `Iut/Anabelian/TempProfCompletion.lean`).

Results (proved from those inputs):

* `tempAutExtends_of_tempEtaleDenseV` (any orbicurve-level hypotheses at `X̲_v`);
* **`tempAutExtends_Xv`**: `TempFinIndexOpen (Xv D v) → PivCountable D v → PivGalSurj D v →
  TempAutExtends (Xv D v)`;
* `PrimeStrip.tempAutExtends_of_denseRange` for an arbitrary model orbicurve;
* **`tempAutExtends_Xv_of_andre`** (WP-TFI): the same with `TempFinIndexOpen (Xv D v)` replaced by
  the statement for André's group `Orbicurve.AndreFinIndexOpen` (named debt, [AbsTopI] §4 for
  André's group and André's natural map, `Iut/Anabelian/AndreProfCompletion.lean`), through the
  proved `Orbicurve.tempFinIndexOpen_of_andre`.

The consumers of `TempAutExtends (Xv D v)` (`Phase1Switch`, `TauLiftBad`, `Theater/HT`) are
unchanged: they still take `TempAutExtends (Xv D v)` as a hypothesis, which `tempAutExtends_Xv`
now supplies; the rewiring of the uniform WP-NV statement (its model-curve form)
(WP-NV, `Iut/NonVacuity/`) is left to a later task.
-/

namespace Iut.Multiradial

open NumberField Anabelian PrimeStrip

namespace PrimeStrip

/-- **`TempAutExtends X` from the density of `X.tempToEtale` and `TempFinIndexOpen X`** (proved;
`Orbicurve.tempAutExtends_of_denseRange`), for an arbitrary model orbicurve. -/
theorem tempAutExtends_of_denseRange {k : Type} [Field k] (X : Orbicurve k)
    (hd : DenseRange X.tempToEtale) (hfi : X.TempFinIndexOpen) : TempAutExtends X :=
  X.tempAutExtends_of_denseRange hd hfi

end PrimeStrip

namespace MonoTheta

variable {D : InitialThetaData.{0}} {v : FinitePlace ↥(fieldOfModuli D.F D.E)}

/-- **`TempAutExtends (X̲_v)` from `TempEtaleDenseV` and `TempFinIndexOpen`** (proved): density of
`(Xv D v).tempToEtale` follows from `TempEtaleDenseV D v`
(`Orbicurve.denseRange_tempToEtale_of_galois`, `Xv_pm`). -/
theorem tempAutExtends_of_tempEtaleDenseV (hd : TempEtaleDenseV D v)
    (hfi : (Xv D v).TempFinIndexOpen) : TempAutExtends (Xv D v) :=
  tempAutExtends_of_denseRange _ ((Xv D v).denseRange_tempToEtale_of_galois false (Xv_pm D v)
    (DGv D v) rfl (Vv D v) rfl (Vv_comap D v) hd) hfi

/-- **`TempAutExtends (X̲_v)` from `TempFinIndexOpen (X̲_v)`, `PivCountable`, `PivGalSurj`**
(proved from these named debts; `tempEtaleDenseV_of_piv`, WP-TED). The statement
`TempAutExtends (Xv D v)` is hence no longer an independent input: it is replaced by
`TempFinIndexOpen (Xv D v)` ([AbsTopI] §4, model caveat) next to the existing `PivCountable`,
`PivGalSurj`. -/
theorem tempAutExtends_Xv (hfi : (Xv D v).TempFinIndexOpen) (hc : PivCountable D v)
    (hs : PivGalSurj D v) : TempAutExtends (Xv D v) :=
  tempAutExtends_of_tempEtaleDenseV (tempEtaleDenseV_of_piv hc hs) hfi

/-- **`TempAutExtends (X̲_v)` from the statement for André's group** (WP-TFI; proved from the
named debts `AndreFinIndexOpen (Xv D v)`, `PivCountable D v`, `PivGalSurj D v`):
`TempFinIndexOpen (Xv D v)` is `Orbicurve.tempFinIndexOpen_of_andre`, the hypotheses of Theorem A
at `K_v` are `Iut.Anabelian.AdicCompletion`. -/
theorem tempAutExtends_Xv_of_andre
    (hfi : (Xv D v).AndreFinIndexOpen (AdicCompletion.exists_prime_canonical _))
    (hc : PivCountable D v) (hs : PivGalSurj D v) : TempAutExtends (Xv D v) :=
  tempAutExtends_Xv ((Xv D v).tempFinIndexOpen_of_andre _ hfi) hc hs

end MonoTheta

end Iut.Multiradial
