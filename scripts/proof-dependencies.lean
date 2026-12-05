import Lean

open Lean

/-- Only modules which import a catalog solution, or contain one, can lead to a
catalog theorem. Module imports prune the search; actual term references create edges. -/
def relevantModules (env : Environment) (roots : NameSet) : NameSet := Id.run do
  let mut relevant := roots
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if data.imports.any (fun dep => relevant.contains dep.module) then
      relevant := relevant.insert mod
  return relevant

def directUses (env : Environment) (relevant targets : NameSet) (root : Name) :
    IO (Array String) := do
  let some (.thmInfo theoremInfo) := env.find? root
    | throw <| IO.userError s!"missing proof body: {root}"
  let mut todo := theoremInfo.value.getUsedConstants
  let mut seen : NameSet := {}
  let mut found : Array String := #[]
  while let some name := todo.back? do
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    if targets.contains name then
      found := found.push name.toString
      continue
    let some idx := env.getModuleIdxFor? name | continue
    unless relevant.contains env.header.moduleNames[idx.toNat]! do continue
    if let some decl := env.find? name then
      todo := todo ++ decl.getUsedConstantsAsSet.toArray
  return found.qsort (· < ·)

/-- Arguments are fully qualified, audited proof or disproof names. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let targets := args.map String.toName
  let targetSet := NameSet.ofList targets
  let modules := NameSet.ofList (targets.map Name.getPrefix)
  let imports := modules.toArray.map fun mod => ({module := mod} : Import)
  let env ← importModules imports {} (level := .private)
  let relevant := relevantModules env modules
  let mut rows := #[]
  for target in targets do
    rows := rows.push (target.toString, toJson (← directUses env relevant targetSet target))
  IO.println (Json.mkObj rows.toList).compress
