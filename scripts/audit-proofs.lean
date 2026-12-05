-- verify-proofs.py prepends imports for the convex batch of proof modules to audit.
-- Each imported project module is checked and replayed against its non-batch imports,
-- enabling both parallel multi-core kernel replay and selective PR verification.
import Lean
import Lean.Replay

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut declarations : Std.HashMap Name ConstantInfo := {}
  let mut dependencies : Array Import := #[]
  let libraries := [`Init, `Lean, `Lean.Replay]
  let projectModules := (env.header.imports.map (·.module)).filter (!libraries.contains ·)
  if projectModules.isEmpty then
    throwError "no modules selected for kernel replay audit"
  for mod in projectModules do
    let some idx := env.getModuleIdx? mod
      | throwError "could not load {mod}"
    if (Name.isPrefixOf `Problems mod && mod != `Problems) ||
       (Name.isPrefixOf `MathlibProblems mod && mod != `MathlibProblems) then
      let stmt := mod ++ `statement
      unless env.getModuleIdxFor? stmt == some idx && (env.find? stmt).any (·.type == mkSort .zero) do
        throwError "{mod} must define {stmt} : Prop"
    if (Name.isPrefixOf `Solutions mod && mod != `Solutions) ||
       (Name.isPrefixOf `MathlibSolutions mod && mod != `MathlibSolutions) then
      let candidate := mod.replacePrefix `MathlibSolutions `MathlibProblems
      let problem := if Name.isPrefixOf `MathlibSolutions mod then
        if (env.getModuleIdx? candidate).isSome then candidate
        else mod.replacePrefix `MathlibSolutions `Problems
      else mod.replacePrefix `Solutions `Problems
      let stmt := problem ++ `statement
      unless (env.getModuleIdx? problem).isSome do
        throwError "{mod} needs a matching problem module {problem}"
      let proof := mod ++ `proof
      let disproof := mod ++ `disproof
      if let some decl := env.find? proof then
        unless env.getModuleIdxFor? proof == some idx && decl.isTheorem && decl.type == mkConst stmt do
          throwError "{proof} must be a theorem of type {stmt}"
      else if let some decl := env.find? disproof then
        unless env.getModuleIdxFor? disproof == some idx && decl.isTheorem && decl.type == mkNot (mkConst stmt) do
          throwError "{disproof} must be a theorem of type ¬ {stmt}"
      else
        throwError "{mod} must supply {proof} or {disproof}"
    let data := env.header.moduleData[idx.toNat]!
    for dep in data.imports do
      if !projectModules.contains dep.module && !dependencies.contains dep then
        dependencies := dependencies.push dep
    for decl in data.constants do
      let name := decl.name
      let axioms ← collectAxioms name
      let forbidden := axioms.filter (!allowed.contains ·)
      unless forbidden.isEmpty do
        throwError "{mod}: {name} depends on forbidden axioms {forbidden}"
      declarations := declarations.insert name decl
  -- Start with external imports alone so that every audited theorem is checked
  -- against its actual proof term, including proofs produced by metaprograms.
  let base ← importModules dependencies {}
  let _ ← base.toKernelEnv.replay declarations
  logInfo m!"Kernel replay and axiom audit passed for {declarations.size} declarations across {projectModules.size} module(s)."
