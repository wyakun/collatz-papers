module

import Histories
import Lean.Util.CollectAxioms

/-!
# Axiom closure of the article and the companion modules

Check every visible declaration in every project module, including
generated declarations. A new module cannot silently drop out of the
audit. Audit/Contracts.lean checks the mathematical statements separately.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut article : Nat := 0
  let mut total : Nat := 0
  let mut decls : Nat := 0
  let mut localDecls : Nat := 0
  let mut used : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let here := (`Histories).isPrefixOf mod
    if here || (`Records).isPrefixOf mod || (`Collatz).isPrefixOf mod then
      total := total + 1
      if here then article := article + 1
      for info in data.constants do
        let name := info.name
        if (env.find? name).isSome then
          decls := decls + 1
          if here then localDecls := localDecls + 1
          for axName in ← collectAxioms name do
            if !allowed.contains axName then
              throwError "Unexpected axiom {axName} in {name} from {mod}"
            if !used.contains axName then
              used := used.push axName
  if article != 87 || total != 96 || localDecls < 981 then
    throwError "Unexpected module/declaration count {article}, {total}, {localDecls}"
  logInfo m!"Checked {decls} visible declarations from {total} project modules."
  logInfo m!"Of these, {localDecls} declarations from {article} modules belong to Histories."
  logInfo m!"Axioms used: {used}"
