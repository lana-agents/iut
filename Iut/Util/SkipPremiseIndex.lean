/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import Lean

/-!
# `skip_premise_index`: keep a module's theorems out of Lean's premise-selection indexes

When a module's `.olean` is written, Lean computes two premise-selection indexes over the
statements of the theorems of the module (the persistent environment extensions
`symbolFrequency` and `sineQueNon` of `Lean.LibrarySuggestions`). Both walk every statement with
`Expr.foldRelevantConstants`, which calls `Meta.getFunInfo` on every partial application, and
`getFunInfo` traverses the instantiated parameter types **as trees** (`collectDeps`, no sharing)
as soon as they contain a free variable.

At the genuine `Π_v` this is very slow: the instance arguments of
`ContH1 (piYddTemp hv) (Mu n (OmV D v))` mention `D`, `v` and are small as DAGs but huge as
trees, so a single statement about these groups can take several minutes (measured: 448 s for
`MonoTheta.transV_thetaClassV`, done once per index). The time is reported by the profiler as
".olean serialization". Since this library never queries the indexes, modules with such
statements end with the command `skip_premise_index`. It adds the names of the theorems declared
so far in the current module to `Lean.LibrarySuggestions.nameDenyListExt` (the documented way to
exclude premises; a theorem is excluded if one of its name components is in the list), so the
indexes skip them. Nothing else changes: no declaration, statement or proof is affected.
-/

namespace Iut.Util

open Lean Elab Command

/-- Exclude every theorem declared so far in the current module from Lean's premise-selection
indexes (`symbolFrequency`, `sineQueNon`), by adding the last component of its name to
`Lean.LibrarySuggestions.nameDenyListExt`. Use at the end of a module whose theorem statements
are slow for `Meta.getFunInfo` (see the module docstring). -/
elab "skip_premise_index" : command => do
  let names := (← getEnv).constants.map₂.foldl (init := (∅ : Std.HashSet String))
    fun acc n ci =>
      match ci, n with
      | .thmInfo _, .str _ s => acc.insert s
      | _, _ => acc
  modifyEnv fun env =>
    names.fold (init := env) fun env s => LibrarySuggestions.nameDenyListExt.addEntry env s

end Iut.Util
