import Lean
open Lean
/-- private defs / types occurring in the type of a public constant or the body of a public def -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := (← IO.FS.lines args[0]!).filter (· ≠ "") |>.map (·.toName)
  let env ← importModules (mods.map ({module := ·})) {} (loadExts := false)
  for m in mods do
    let some i := env.getModuleIdx? m | continue
    let mut out : Std.HashSet Name := {}
    let mut todo : List Name := []
    let mut seen : Std.HashSet Name := {}
    for ci in env.header.moduleData[i.toNat]!.constants do
      if isPrivateName ci.name || ci.name.isInternalDetail then continue
      todo := ci.name :: todo
    repeat
      let some n := todo.head? | break
      todo := todo.tail
      let some ci := env.find? n | continue
      let mut u := ci.type.getUsedConstantsAsSet
      if let .defnInfo d := ci then u := u.merge d.value.getUsedConstantsAsSet
      for c in u do
        if isPrivateName c && !seen.contains c then
          seen := seen.insert c
          let isThm := match env.find? c with | some (.thmInfo _) => true | _ => false
          todo := c :: todo
          let c' := privateToUserName c
          let k := match env.find? c with | some (.thmInfo _) => "thm" | some (.defnInfo _) => "def" | some (.inductInfo _) => "ind" | _ => "other"
          let _ := isThm
          if !c'.isInternalDetail then out := out.insert (Name.mkStr c' k)
    unless out.isEmpty do IO.println s!"{m} {" ".intercalate (out.toList.map toString)}"
