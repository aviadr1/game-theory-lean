/-
# Solution audit: `#audit_solution`

Every solved problem in the catalog is checked by a line in `Verify.lean`
(generated from `catalog/**.toml` by `scripts/catalog.py`):

    #audit_solution Solutions.SubtractionGame.Mod4.proof proves Problems.SubtractionGame.Mod4.statement

A refutation is audited the same way, with `disproves` (the solution must have
type exactly `¬ statement`):

    #audit_solution Solutions.Foo.Bar.disproof disproves Problems.Foo.Bar.statement

The command fails the build unless **all** of the following hold:

1. The solution's type is *literally* the frozen statement constant (or its negation) (no restating,
   no weakening, no extra hypotheses).
2. The solution depends only on Lean's three standard axioms
   `propext`, `Classical.choice`, `Quot.sound`. This rules out `sorry`
   (`sorryAx`), `native_decide` (`Lean.ofReduceBool`) and any custom `axiom`.
3. The statement itself depends only on those axioms (no `sorry` hiding inside
   the definitions the problem is stated with).

Open (formalized, unsolved) statements are checked with `#audit_statement`.
-/

import Lean

namespace GameTheory.Audit

open Lean Elab Command

/-- The only axioms a statement or solution may depend on. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

private def checkAxioms (what : String) (n : Name) : CommandElabM Unit := do
  let axs ← liftCoreM <| Lean.collectAxioms n
  let bad := axs.filter (fun a => !allowedAxioms.contains a)
  unless bad.isEmpty do
    throwError "audit failed: {what} `{n}` depends on disallowed axioms {bad.toList}"

private def audit (sol stmt : Ident) (negated : Bool) : CommandElabM Unit := do
  let solName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo sol
  let stmtName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stmt
  let env ← getEnv
  let some solInfo := env.find? solName
    | throwError "audit failed: unknown solution `{solName}`"
  let expected := if negated then mkNot (mkConst stmtName) else mkConst stmtName
  unless solInfo.type == expected do
    throwError "audit failed: `{solName}` has type{indentExpr solInfo.type}\n\
      but must have exactly the type{indentExpr expected}"
  checkAxioms "statement" stmtName
  checkAxioms "solution" solName
  logInfo m!"✔ {solName} {if negated then "disproves" else "proves"} {stmtName}"

/-- `#audit_solution sol proves Stmt` — see the module docstring. -/
elab "#audit_solution " sol:ident " proves " stmt:ident : command => audit sol stmt false

/-- `#audit_solution sol disproves Stmt` — see the module docstring. -/
elab "#audit_solution " sol:ident " disproves " stmt:ident : command => audit sol stmt true

/-- `#audit_statement Stmt` — a formalized-but-open statement must be a `Prop`
built without `sorry` or extra axioms. -/
elab "#audit_statement " stmt:ident : command => do
  let stmtName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stmt
  let some info := (← getEnv).find? stmtName
    | throwError "audit failed: unknown statement `{stmtName}`"
  unless info.type == mkSort Level.zero do
    throwError "audit failed: `{stmtName}` must be a `Prop`, but has type{indentExpr info.type}"
  checkAxioms "statement" stmtName

end GameTheory.Audit
