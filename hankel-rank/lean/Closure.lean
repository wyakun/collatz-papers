module
import CollatzRank
import Lean.Util.CollectAxioms

/-! Audit every visible declaration of the article modules, including
the definitions used to express the results. BLS is a proposition.
Its single occurrence as an input is checked independently of the
kernel axiom reports. This file is not imported by the proofs. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut used : Array Name := #[]
  let mut external : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`CollatzRank).isPrefixOf mod then
      modules := modules + 1
      for info in data.constants do
        if (env.find? info.name).isSome then
          declarations := declarations + 1
          if info.type.getUsedConstants.contains ``CollatzRank.BLS then
            external := external.push info.name
          for ax in ← collectAxioms info.name do
            unless allowed.contains ax do
              throwError "Unexpected axiom {ax} in {info.name} from {mod}"
            unless used.contains ax do
              used := used.push ax
  unless modules > 1 && declarations > 0 do
    throwError "No article modules or declarations found"
  unless external == #[``CollatzRank.weighted_polynomial] do
    throwError "Unexpected types referring to BLS {external}"
  logInfo m!"Checked {declarations} visible declarations from {modules} modules."
  logInfo m!"Axioms used = {used}"
  logInfo m!"Types mentioning BLS = {external}"
