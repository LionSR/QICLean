import Lean
open Lean
/-- For each module on stdin: modules defining constants it uses that are not reachable through
exported imports (of already-module Mathlib files) / any imports (of the library's own files). -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot) 
  let mods := (← IO.FS.lines args[0]!).filter (· ≠ "") |>.map (·.toName)
  let env ← importModules (mods.map ({module := ·})) {} (loadExts := false)
  let names := env.header.moduleNames
  let idx := Std.HashMap.ofList (names.toList.zip (List.range names.size))
  let data := env.header.moduleData
  let isLib (n : Name) := n.getRoot == `QICLean
  -- public closure
  let mut cl : Array (Std.HashSet Nat) := #[]
  for i in [0:names.size] do
    let mut s : Std.HashSet Nat := {i}
    let lib := isLib names[i]!
    for im in data[i]!.imports do
      if im.isExported || lib then
        if let some j := idx[im.module]? then
          if let some c := cl[j]? then
            if s.size < c.size then s := s.fold (·.insert ·) c else s := c.fold (·.insert ·) s
    cl := cl.push s
  for m in mods do
    let some i := idx[m]? | continue
    let mut miss : Std.HashMap Nat Name := {}
    for c in data[i]!.constNames, ci in data[i]!.constants do
      let used := ci.getUsedConstantsAsSet
      for u in used do
        if let some j := env.getModuleIdxFor? u then
          if !cl[i]!.contains j.toNat && names[j.toNat]!.getRoot != `Init && names[j.toNat]!.getRoot != `Std && !isPrivateName u then
            miss := miss.insertIfNew j.toNat u
      let _ := c
    -- minimize: drop modules reachable from others
    let ks := miss.toList.map (·.1)
    let ks' := ks.filter fun a => !ks.any fun b => b != a && cl[b]!.contains a
    unless ks'.isEmpty do
      IO.println s!"{m} {" ".intercalate (ks'.map fun k => s!"{names[k]!}|{miss[k]!}")}"
