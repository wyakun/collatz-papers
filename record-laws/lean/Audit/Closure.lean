module

import Weights
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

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
  let mut names : NameSet := {}
  let mut back : NameMap (Array Name) := {}
  let mut articleTypes : Array (Name × Array Name) := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    let here := (`Weights).isPrefixOf mod
    if here || (`Histories).isPrefixOf mod || (`Records).isPrefixOf mod || (`Collatz).isPrefixOf mod then
      total := total + 1
      if here then article := article + 1
      for info in data.constants do
        let name := info.name
        if names.contains name then continue
        if let some ci := env.find? name then
          names := names.insert name
          decls := decls + 1
          let direct := ci.type.getUsedConstants
          let expanded := match ci with
            | .defnInfo v => direct ++ v.value.getUsedConstants
            | .inductInfo v => direct ++ v.ctors.toArray
            | _ => direct
          for dep in expanded do
            back := back.insert dep ((back.getD dep #[]).push name)
          if here then
            localDecls := localDecls + 1
            articleTypes := articleTypes.push (name,direct)
          for axName in ← collectAxioms name do
            if !allowed.contains axName then
              throwError "Unexpected axiom {axName} in {name} from {mod}"
            if !used.contains axName then
              used := used.push axName
  -- Follow type references through definitions and inductive constructors.
  -- Fail if these references reveal an input absent from the direct test.
  let inputs : Array (String × Name) := #[
    ("I", `Collatz.Weights.Grid.Certificate),
    ("S", `Collatz.Subspace.External.Schlickewei23),
    ("L", `Collatz.Separation.External.BLS)]
  for (code, key) in inputs do
    if !names.contains key then throwError "The input {key} is absent"
    let mut marked : NameSet := {}
    marked := marked.insert key
    let mut todo := #[key]
    for _ in [:decls+1] do
      if todo.isEmpty then break
      let v := todo.back!
      todo := todo.pop
      for user in back.getD v #[] do
        if !marked.contains user then
          marked := marked.insert user
          todo := todo.push user
    if !todo.isEmpty then throwError "Dependency work list did not empty"
    for (name, direct) in articleTypes do
      if direct.contains key then logInfo m!"Explicit {code} {name}"
      if name != key && marked.contains name && !direct.contains key then
        throwError "Input {code} hidden by a definition or type reference at {name}"
    logInfo m!"Checked the expanded types for {code}."
  if article != 130 || total != 782 || localDecls < 1458 then
    throwError "Unexpected module/declaration count {article}, {total}, {localDecls}"
  logInfo m!"Checked {decls} visible declarations from {total} project modules."
  logInfo m!"Of these, {localDecls} declarations from {article} modules belong to Weights."
  logInfo m!"Axioms used: {used}"
