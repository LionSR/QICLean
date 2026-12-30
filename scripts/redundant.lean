import Lean

/-!
# Redundant declarations of a built library

Compares the compiled declarations of a library, so names, notation and layout do not matter.
Run it after a build, here or in a library that depends on QICLean:

```
lake env lean --run scripts/redundant.lean QICLean
lake env lean --run .lake/packages/qiclean/scripts/redundant.lean TNLean
```

The argument is the root module of the library, and all other modules that it imports count as
dependencies. Each line of the output is one finding:

* `same`: theorems with the same statement;
* `definition`: definitions with the same type and the same value;
* `known`: theorems whose statement is already proved in a dependency, with that proof at the
  end. If its name contains `_private`, make it public there instead of proving it again;
* `unused`: a private theorem or definition that no other declaration uses. `dsimp` uses a lemma
  that holds by `rfl` without a trace, so look for the name in the file before deleting it.

Two expressions count as the same if they differ only in the names of bound variables and of
universes, or in which arguments are implicit. A lemma stated with another order of its hypotheses
is not found, and neither are definitions by recursion or `match`, which refer to auxiliary
declarations of their own. Declarations that Lean generates are left out by their names.
-/

open Lean

/-- `e` with the universe parameters of `c` named by their position. -/
def normalized (c : ConstantInfo) (e : Expr) : Expr :=
  e.instantiateLevelParams c.levelParams
    (c.levelParams.zipIdx.map fun (_, i) ↦ .param (.num `u i))

/-- Is the declaration written by hand? Judged by its name, equation lemmas, instances without a
name of their own and the like are not. Notation and macros do not count either. -/
def isWritten (c : ConstantInfo) : Bool :=
  let generated := ["casesOn", "recOn", "ctorIdx", "eq_def", "ext_iff", "inj", "injEq",
    "sizeOf_spec", "noConfusion", "congr_simp", "induct", "induct_unfolding", "fun_induction",
    "fun_cases", "fun_cases_unfolding", "brecOn", "eq_unfold"]
  let prefixes := ["match_", "proof_", "congr_eq_", "hcongr_", "eq_1"]
  let name := privateToUserName c.name
  let isSyntax := c.type.getUsedConstants.any (`Lean).isPrefixOf
  !name.isInternalDetail && !isSyntax && name.components.all fun part ↦
    let s := part.toString
    let isInstance := s.startsWith "inst" && s.toList[4]?.any Char.isUpper
    !isInstance && !generated.contains s && !prefixes.any fun start ↦ s.startsWith start

/-- The place of a declaration, as `Module:name`. -/
def place (module : Name) (c : ConstantInfo) : String :=
  s!"{module}:{privateToUserName c.name}"

/-- Print the groups with more than one member, those with the deepest expression first. -/
def report (kind : String) (groups : Array (Nat × Array String)) : IO Unit := do
  for (_, group) in (groups.filter (·.2.size > 1)).qsort fun a b ↦ b.1 < a.1 do
    IO.println s!"{kind}\t{"; ".intercalate group.toList}"

def main (args : List String) : IO UInt32 := do
  let [library] := args | IO.eprintln "usage: redundant.lean LIBRARY"; return 1
  let library := library.toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := library, importAll := true }] {} (loadExts := false)
  let mut own : Array (Name × ConstantInfo) := #[]
  let mut others : Array (Name × ConstantInfo) := #[]
  for module in env.header.moduleNames, data in env.header.moduleData do
    for c in data.constants do
      if library.isPrefixOf module then own := own.push (module, c)
      else if c matches .thmInfo _ then others := others.push (module, c)
  let written := own.filter (isWritten ·.2)
  let theorems := written.filter (·.2 matches .thmInfo _)
  IO.eprintln s!"{theorems.size} theorems and {written.size - theorems.size} other declarations"

  let mut statements : Std.HashMap Expr (Array String) := {}
  for (module, c) in theorems do
    statements := statements.alter (normalized c c.type) fun group ↦
      (group.getD #[]).push (place module c)
  report "same" (statements.toArray.map fun (e, group) ↦ (e.approxDepth.toNat, group))

  let mut definitions : Std.HashMap (Expr × Expr) (Array String) := {}
  for (module, c) in written do
    if let .defnInfo d := c then
      definitions := definitions.alter (normalized c d.type, normalized c d.value) fun group ↦
        (group.getD #[]).push (place module c)
  report "definition" (definitions.toArray.map fun ((_, e), group) ↦ (e.approxDepth.toNat, group))

  for (module, c) in others do
    if let some group := statements[normalized c c.type]? then
      if isWritten c then
        IO.println s!"known\t{"; ".intercalate group.toList}; {module}:{c.name}"

  let mut used : NameSet := {}
  for (_, c) in own do
    for name in c.getUsedConstantsAsSet do
      -- A declaration does not use itself, and its generated lemmas do not count either.
      unless name.isPrefixOf c.name && (name == c.name || !isWritten c) do
        used := used.insert name
  for (module, c) in written do
    if isPrivateName c.name && !used.contains c.name && (c matches .thmInfo _ | .defnInfo _) then
      IO.println s!"unused\t{place module c}"
  return 0
