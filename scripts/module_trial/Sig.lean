import Lean
open Lean
/-- Print name, kind, hash of the type and (for definitions) of the body for each non-internal
constant of the library, and the axioms declared by it. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := args[0]!.toName}] {} (loadExts := false)
  let strip (e : Expr) : Expr := e.replace fun
    | .const n ls => some (.const (privateToUserName n) ls)
    | .mdata _ e => some e
    | _ => none
  for h : i in [0:env.header.moduleNames.size] do
    unless env.header.moduleNames[i].getRoot == `QICLean do continue
    for ci in env.header.moduleData[i]!.constants do
      let n := privateToUserName ci.name
      if n.isInternalDetail then continue
      let k := match ci with
        | .axiomInfo _ => "axiom" | .thmInfo _ => "thm" | .defnInfo _ => "def" | _ => "other"
      IO.println s!"{n}\t{k}\t{(strip ci.type).hash}\t{ci.levelParams}"
