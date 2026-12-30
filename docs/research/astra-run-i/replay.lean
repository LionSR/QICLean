import Lean.Replay
open Lean
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let ours : Array Name := #[`QICLean.Kraus.Wielandt.ExactLength.Balanced, `QICLean.Kraus.Wielandt.ExactLength.Commutator, `QICLean.Kraus.Wielandt.ExactLength.Compression, `QICLean.Kraus.Wielandt.ExactLength.Cycle, `QICLean.Kraus.Wielandt.ExactLength.Cyclic, `QICLean.Kraus.Wielandt.ExactLength.Heads, `QICLean.Kraus.Wielandt.ExactLength.Intertwiners, `QICLean.Kraus.Wielandt.ExactLength.Kraus, `QICLean.Kraus.Wielandt.ExactLength.Matrix, `QICLean.Kraus.Wielandt.ExactLength.Normalizer, `QICLean.Kraus.Wielandt.ExactLength.PencilTraces, `QICLean.Kraus.Wielandt.ExactLength.Populations, `QICLean.Kraus.Wielandt.ExactLength.ProjectivePowers, `QICLean.Kraus.Wielandt.ExactLength.RankOne, `QICLean.Kraus.Wielandt.ExactLength.Restriction, `QICLean.Kraus.Wielandt.ExactLength.Return, `QICLean.Kraus.Wielandt.ExactLength.Rotation, `QICLean.Kraus.Wielandt.ExactLength.Sharp, `QICLean.Kraus.Wielandt.ExactLength.ShiftReset, `QICLean.Kraus.Wielandt.ExactLength.Singular, `QICLean.Kraus.Wielandt.ExactLength.StrictPositivity, `QICLean.Kraus.Wielandt.ExactLength.Support, `QICLean.Algebra.Module.PencilKernel, `QICLean.Algebra.Module.CommutatorRank]
  let mut other : Array Import := #[]
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for m in ours do
    let f ← findOLean m
    let parts ← readModuleDataParts #[f, OLeanLevel.server.adjustFileName f, OLeanLevel.private.adjustFileName f]
    let some (data, _) := parts.back? | throw (IO.userError "empty module")
    for imp in data.imports do
      unless ours.contains imp.module || other.any (·.module == imp.module) do
        other := other.push {module := imp.module}
    IO.println s!"{m} {data.constants.size}"
    for ci in data.constants do
      decls := decls.insert ci.name ci
  IO.println s!"{other.size} direct independent dependencies"
  let base ← importModules other {} 0
  for m in ours do
    if base.header.moduleNames.contains m then
      throw <| IO.userError s!"unexpected circular import: {m}"
  let todo := decls.filter fun n _ => !(base.contains n)
  let safe := todo.filter fun _ ci => !ci.isUnsafe && !ci.isPartial
  IO.println s!"{decls.size} declarations, {todo.size} new, {safe.size} safe total"
  let checked ← base.toKernelEnv.replay todo
  for (n, c) in safe.toList do
    if (checked.find? n).isNone then throw <| IO.userError s!"missing {n}"
    if c matches .axiomInfo _ then throw <| IO.userError s!"new axiom {n}"
  IO.println s!"PASS {ours.size} modules / {safe.size} declarations / zero new axioms"
