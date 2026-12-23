module

import Collatz
import Lean.Util.CollectAxioms

/-!
# Project-wide axiom check

Check the declarations visible through each imported article module, including
generated declarations. This is a separate consistency check. The printed
types in Main and Statements are needed to check the actual propositions.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut used : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Collatz).isPrefixOf mod then
      modules := modules + 1
      for info in data.constants do
        let name := info.name
        if (env.find? name).isSome then
          decls := decls + 1
          for axName in ← collectAxioms name do
            if !allowed.contains axName then
              throwError "Unexpected axiom {axName} in {name} from {mod}"
            if !used.contains axName then
              used := used.push axName
  if decls == 0 then
    throwError "No article declarations found."
  logInfo m!"Checked {decls} visible declarations from {modules} modules."
  logInfo m!"Axioms used: {used}"
