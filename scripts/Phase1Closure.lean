/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/

import Iut.Multiradial.Thm311
import Lean.Util.CollectAxioms

/-!
# Closure report for `Iut.Multiradial.thm311` (MR30 Phase I, WP-30b)

Computes the transitive dependency closure of `Iut.Multiradial.thm311` in the environment and
writes a Markdown report (`Plans/Phase1Closure.md`; run through `scripts/phase1_closure.sh`).

Two closures are computed, both by following the declarations used by a declaration:

* the **statement closure**: from the type of `thm311`, following the types of all declarations
  and the bodies of definitions, but **not** the proofs of theorems: the declarations needed to
  *read* the statement;
* the **full closure**: types, bodies and proofs: everything the theorem depends on.

Declarations of the third-party roots (Lean core, Mathlib and its dependencies, the same list as
`scripts/ShellLint.lean`) are recorded but not expanded (they cannot refer back to this project or
to the lana-agents dependencies).

The report lists:

1. the logical foundations of `thm311` (`Lean.collectAxioms`);
2. the size of both closures, by package root;
3. for every identifier of `scripts/debts.txt`: the declarations of the full closure with that
   name (last component), the declarations of the full closure with a hypothesis (binder) of that
   name, and whether it is reached by the statement closure;
4. every definition (not theorem) of the full closure that belongs to the *model layer* or to the
   pre-MR30 layers (`modelPrefixes` below, with the tier and the reason for each prefix);
5. the entries of `scripts/shell_lint_allowlist.txt` (`Prop` fields of structures) whose structure
   is in the full closure, by tag;
6. the other definitions of `Iut` in the full closure whose name contains `model`.

Environment variables: `PHASE1_CLOSURE_OUTPUT` (the report path; without it the report is
logged), `PHASE1_CLOSURE_DEBTS` (default `scripts/debts.txt`) and `PHASE1_CLOSURE_ALLOWLIST`
(default `scripts/shell_lint_allowlist.txt`).
-/

open Lean Meta Elab Command

namespace Phase1Closure

/-- The audited theorem. -/
def target : Name := `Iut.Multiradial.thm311

/-- Module roots that are not expanded (the trusted third-party libraries, as in
`scripts/ShellLint.lean`). -/
def thirdPartyRoots : List Name :=
  [`Init, `Lean, `Std, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
    `LeanSearchClient, `ImportGraph, `Cli]

/-- **The model layer and the pre-MR30 layers**: module prefixes of `Iut` with a tier and the
reason (ROADMAP §3.1, `Plans/MR30Phase1.md` §2). Tier `model`: pre-MR30 models, field-level
stand-ins for IUT objects, or the Corollary 3.12 track; a definition of these modules in the
closure of `thm311` means that the statement or its proof reads an object of that layer in place
of a constructed one, or as a helper. Tier `pre-MR30`: field-level or label-level mathematics of
the earlier layers that MR30 reuses (not a stand-in by itself, but read with that caveat). -/
def modelPrefixes : List (Name × String × String) :=
  [(`Iut.LogLink, "model", "P20 local-field model of IUT III §1-§3 (ROADMAP §3.1 `LogLink/`)"),
   (`Iut.ThetaLink, "model", "P19 concrete splitting / Gaussian monoids over the fields `K_v`"),
   (`Iut.Wall, "model", "Corollary 3.12 track (the wall, regions of the concrete container)"),
   (`Iut.WallEquiv, "model", "Corollary 3.12 track (equivalent formulations of the wall)"),
   (`Iut.EtaleTheta.Wall, "model", "P16 theta values at the wall (`lgpValue = q_v^{j²}`)"),
   (`Iut.Arakelov, "model", "P14 idelic stand-ins for `F^⊛_mod`"),
   (`Iut.Concrete, "pre-MR30",
     "concrete local theory of the Corollary 3.12 variant (fields, tensor packets, log-shells)"),
   (`Iut.Cor312, "pre-MR30", "Corollary 3.12 variant: `InitialThetaData` and its containers"),
   (`Iut.HodgeTheater, "pre-MR30",
     "P18 label layer of the Hodge theaters, global Galois data (`D^⊚`, `F_mod`)")]

/-- The model prefix of a module, if any (the longest matching prefix). -/
def modelPrefixOf (moduleName : Name) : Option Name :=
  (modelPrefixes.map (·.1)).foldl (init := none) fun acc pre =>
    if pre.isPrefixOf moduleName then
      match acc with
      | some old => if old.getNumParts < pre.getNumParts then some pre else acc
      | none => some pre
    else acc

def isThirdParty (moduleName : Name) : Bool :=
  thirdPartyRoots.contains moduleName.getRoot

def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some idx => env.header.moduleNames[idx.toNat]!
  | none => `_current

/-- The declarations used by `ci`: its type, and (if `withValue`) its body or proof; for
inductive types also the constructors. -/
def usedBy (ci : ConstantInfo) (withValue : Bool) : Array Name := Id.run do
  let mut out := ci.type.getUsedConstants
  if withValue then
    if let some v := ci.value? (allowOpaque := true) then
      out := out ++ v.getUsedConstants
  match ci with
  | .inductInfo info => out := out ++ info.ctors.toArray
  | .ctorInfo info => out := out.push info.induct
  | .recInfo info => out := out ++ info.all.toArray
  | _ => pure ()
  return out

/-- The closure of `start`. `followValue ci` decides whether the body of `ci` is followed. -/
def closure (env : Environment) (start : Array Name) (followValue : ConstantInfo → Bool) :
    NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut stack := start
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    if isThirdParty (moduleOf env n) then continue
    for m in usedBy ci (followValue ci) do
      unless seen.contains m do stack := stack.push m
  return seen

def lastString : Name → String
  | .str _ s => s
  | _ => ""

/-- Whether a binder of `e` (∀ or λ, at any depth) is named `id`. -/
def hasBinderNamed (e : Expr) (id : String) : Bool :=
  (e.find? fun
    | .forallE bn .. => bn.toString == id
    | .lam bn .. => bn.toString == id
    | _ => false).isSome

def kindOf : ConstantInfo → String
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "def (sealed)"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"
  | .axiomInfo _ => "postulate"

/-- Definitions in the sense of the report: not theorems, not auxiliary declarations. -/
def isReportedDef (env : Environment) (n : Name) (ci : ConstantInfo) : Bool :=
  !n.isInternalDetail && !isPrivateName n && !isReservedName env n && !isAuxRecursor env n &&
    !isNoConfusion env n &&
    match ci with
    | .defnInfo _ | .inductInfo _ | .opaqueInfo _ => true
    | _ => false

def sortNames (names : Array Name) : Array Name :=
  names.qsort fun a b => a.toString < b.toString

def code (s : String) : String := "`" ++ s ++ "`"

/-- A debt line of `scripts/debts.txt`: identifier, recorded count, removed by, stands for. -/
structure Debt where
  id : String
  max : String
  by_ : String
  standsFor : String

def parseDebts (text : String) : Array Debt := Id.run do
  let mut out := #[]
  for line in text.splitOn "\n" do
    if line.isEmpty || line.startsWith "#" then continue
    let fields := line.splitOn "\t"
    let get (i : Nat) := (fields[i]?).getD ""
    if (get 0).isEmpty then continue
    out := out.push { id := get 0, max := get 1, by_ := get 2, standsFor := get 3 }
  return out

def countByRoot (env : Environment) (s : NameSet) : Array (String × Nat) := Id.run do
  let mut m : Std.HashMap String Nat := {}
  for n in s.toList do
    let r := (moduleOf env n).getRoot.toString
    m := m.insert r (m.getD r 0 + 1)
  return m.toArray.qsort fun a b => a.1 < b.1

def report : CommandElabM String := do
  let env ← getEnv
  let some _ := env.find? target | throwError "{target} not found"
  let debtsPath := (← IO.getEnv "PHASE1_CLOSURE_DEBTS").getD "scripts/debts.txt"
  let debts := parseDebts (← IO.FS.readFile debtsPath)
  let stmt := closure env (env.find? target).get!.type.getUsedConstants fun ci =>
    match ci with
    | .thmInfo _ => false
    | _ => true
  let full := closure env #[target] fun _ => true
  let foundations ← liftCoreM (collectAxioms target)
  let projectNames := sortNames (full.toList.toArray.filter fun n => !isThirdParty (moduleOf env n))
  let mut out : Array String := #[]
  out := out.push "# Closure report for `Iut.Multiradial.thm311` (MR30 Phase I)"
  out := out.push ""
  out := out.push ("*Generated by `scripts/phase1_closure.sh` (`scripts/Phase1Closure.lean`); do not " ++
    "edit by hand. Re-run the script after changing `thm311` or its dependencies. The " ++
    "interpretation of this report is in `Plans/Phase1Status.md` §6.*")
  out := out.push ""
  out := out.push "## 1. Logical foundations"
  out := out.push ""
  out := out.push ("`Lean.collectAxioms Iut.Multiradial.thm311` (the same as `#print axioms`): " ++
    String.intercalate ", " ((sortNames foundations).toList.map fun n => code n.toString) ++ ".")
  out := out.push ""
  out := out.push "## 2. Size of the closures"
  out := out.push ""
  out := out.push ("Statement closure (types and bodies of definitions, no proofs): " ++
    toString stmt.size ++ " declarations. Full closure (with proofs): " ++ toString full.size ++
    " declarations. Third-party declarations (Lean core, Mathlib, …) are counted but not expanded.")
  out := out.push ""
  out := out.push "| package root | statement closure | full closure |"
  out := out.push "|---|---|---|"
  let stmtCounts := countByRoot env stmt
  for (r, k) in countByRoot env full do
    let ks := (stmtCounts.find? (·.1 == r)).map (·.2) |>.getD 0
    out := out.push s!"| {code r} | {ks} | {k} |"
  out := out.push ""
  out := out.push "## 3. Named debts (`scripts/debts.txt`)"
  out := out.push ""
  out := out.push ("For each identifier of `scripts/debts.txt` (in file order): the declarations of the " ++
    "full closure whose name ends in it, the number of declarations of the full closure with a " ++
    "hypothesis (binder of a type) of that name, and whether a declaration of that name is in " ++
    "the statement closure. Identifiers with no hit are listed in §3.2.")
  out := out.push ""
  out := out.push "### 3.1 Debts reached by `thm311`"
  out := out.push ""
  out := out.push "| debts.txt line | removed by | declarations in the full closure | binders in the full closure | in the statement |"
  out := out.push "|---|---|---|---|---|"
  let mut unused : Array Debt := #[]
  for d in debts do
    let decls := projectNames.filter fun n => lastString n == d.id
    let binders := projectNames.filter fun n =>
      match env.find? n with
      | some ci => !n.isInternalDetail && hasBinderNamed ci.type d.id
      | none => false
    if decls.isEmpty && binders.isEmpty then
      unused := unused.push d
      continue
    let inStmt := decls.any stmt.contains
    let declStr := if decls.isEmpty then "—" else
      String.intercalate ", " (decls.toList.map fun n => code n.toString)
    let binderStr := if binders.isEmpty then "—" else
      toString binders.size ++ " (e.g. " ++ String.intercalate ", "
        ((binders.toList.take 3).map fun n => code n.toString) ++ ")"
    out := out.push s!"| {code d.id} (max {d.max}) | {d.by_} | {declStr} | {binderStr} | {if inStmt then "yes" else "no"} |"
  out := out.push ""
  out := out.push "### 3.2 Debts not reached by `thm311`"
  out := out.push ""
  out := out.push (String.intercalate ", " (unused.toList.map fun d => code d.id) ++ ".")
  out := out.push ""
  out := out.push "## 4. Definitions of the model layer (and of the pre-MR30 layers) in the full closure"
  out := out.push ""
  out := out.push ("Module prefixes of the model layer and of the pre-MR30 layers (`modelPrefixes` " ++
    "in the script), with tier and reason, and the " ++
    "definitions (not theorems; auxiliary declarations omitted) of the full closure declared " ++
    "there. A definition marked **S** is also in the statement closure.")
  out := out.push ""
  for (pre, tier, why) in modelPrefixes do
    let defs := projectNames.filter fun n =>
      match env.find? n with
      | some ci => isReportedDef env n ci && modelPrefixOf (moduleOf env n) == some pre
      | none => false
    out := out.push s!"### {code pre.toString}: tier {tier} ({defs.size} definitions)"
    out := out.push ""
    out := out.push s!"Reason: {why}."
    out := out.push ""
    let mut lastModule : Name := .anonymous
    let byModule := defs.qsort fun a b =>
      let ma := (moduleOf env a).toString
      let mb := (moduleOf env b).toString
      ma < mb || (ma == mb && a.toString < b.toString)
    for n in byModule do
      let m := moduleOf env n
      if m != lastModule then
        out := out.push s!"- {code m.toString}:"
        lastModule := m
      let k := kindOf (env.find? n).get!
      let s := if stmt.contains n then " **S**" else ""
      out := out.push s!"  - {code n.toString} ({k}){s}"
    out := out.push ""
  let allowPath := (← IO.getEnv "PHASE1_CLOSURE_ALLOWLIST").getD "scripts/shell_lint_allowlist.txt"
  let allow := parseDebts (← IO.FS.readFile allowPath)
  out := out.push "## 5. Shell lint of the closure (`scripts/shell_lint_allowlist.txt`)"
  out := out.push ""
  out := out.push ("The `Prop` fields of structures recorded in the shell-lint allowlist (tag `def`: a " ++
    "defining condition; `shell`, `statement`, `baseline`: to be removed or classified) whose " ++
    "structure is in the full closure of `thm311`. *read* means that the projection of the field " ++
    "is itself in the full closure; otherwise only the structure is. Entries tagged `def` are " ++
    "counted only.")
  out := out.push ""
  out := out.push "| tag | entries in the allowlist | structure in the closure | field read |"
  out := out.push "|---|---|---|---|"
  let mut listed : Array String := #[]
  for tag in ["def", "shell", "statement", "baseline", "new"] do
    let es := allow.filter (·.max == tag)
    let mut inStruct := 0
    let mut read := 0
    for e in es do
      let field := e.id.toName
      if full.contains field.getPrefix then
        inStruct := inStruct + 1
        let isRead := full.contains field
        if isRead then read := read + 1
        if tag != "def" then
          listed := listed.push s!"- {code e.id} ({tag}){if isRead then ", read" else ""}"
    out := out.push s!"| {code tag} | {es.size} | {inStruct} | {read} |"
  out := out.push ""
  if listed.isEmpty then
    out := out.push "No entry tagged `shell`, `statement`, `baseline` or `new` has its structure in the closure."
  else
    out := out.push "Entries not tagged `def` with their structure in the closure:"
    out := out.push ""
    out := out ++ listed
  out := out.push ""
  out := out.push "## 6. Model layer by name"
  out := out.push ""
  let named := projectNames.filter fun n =>
    match env.find? n with
    | some ci => isReportedDef env n ci && modelPrefixOf (moduleOf env n) == none &&
        (moduleOf env n).getRoot == `Iut &&
        ((n.toString.toLower.splitOn "model").length > 1)
    | none => false
  out := out.push s!"Definitions of `Iut` outside the prefixes of §4 with `model` in the name ({named.size})."
  out := out.push ""
  out := out.push ("Listed for review only: most of them are the mathematical notion of a model " ++
    "(the model Frobenioids of [FrdI] §5, Galois-model Frobenioids, the record model of " ++
    "orbicurves), not the model layer.")
  out := out.push ""
  for n in named do
    let s := if stmt.contains n then " **S**" else ""
    out := out.push s!"- {code n.toString} ({code (moduleOf env n).toString}){s}"
  out := out.push ""
  return String.intercalate "\n" out.toList

end Phase1Closure

run_cmd do
  let text ← Phase1Closure.report
  match ← IO.getEnv "PHASE1_CLOSURE_OUTPUT" with
  | some path => IO.FS.writeFile path text
  | none => logInfo text
