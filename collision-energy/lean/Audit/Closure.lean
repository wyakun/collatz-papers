import Energy
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts

/-! Inspect the actual imported environment. Count generated declarations as well
as named ones. Only the visible constants of the imported project modules are
enumerated. collectAxioms follows dependencies outside those modules too. -/

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : NameSet := {}
  let mut seen : NameSet := {}
  let mut back : NameMap (Array Name) := {}
  let mut results : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Energy).isPrefixOf mod || (`TaoCollatz).isPrefixOf mod then
      let mut count : Nat := 0
      for info in data.constants do
        let name := info.name
        if seen.contains name then continue
        if let some ci := env.find? name then
          seen := seen.insert name
          count := count + 1
          if (`Energy.Results).isPrefixOf name && !name.isInternal then
            results := results.push name
          let direct := ci.type.getUsedConstants
          let expanded := match ci with
            | .defnInfo v => direct ++ v.value.getUsedConstants
            | .inductInfo v => direct ++ v.ctors.toArray
            | _ => direct
          for dep in expanded do
            back := back.insert dep ((back.getD dep #[]).push name)
          for ax in ← collectAxioms name do
            unless allowed.contains ax do
              throwError "Unexpected axiom {ax} in {name} from {mod}"
            used := used.insert ax
      logInfo m!"Module {mod} {count}"
  -- Follow the expanded statement types, distinguishing the proved moment
  -- property and the three explicit density implications from hypotheses
  -- that must disappear. A missing expected occurrence also fails.
  let checks : Array (Name × Array Name) := #[
    (`Energy.Mixing, #[]),
    (`Energy.PairMoment, #[`Energy.Results.moments]),
    (`Energy.CriticalTail, #[]),
    (`Energy.Entropy.Regular, #[]),
    (`Energy.Entropy.HasDensity, #[`Energy.Results.entropy_lower,
      `Energy.Results.entropy_limits, `Energy.Results.density_example]),
    (`Energy.Entropy.FromBelow, #[`Energy.Results.entropy_limits])]
  for (input, expected) in checks do
    unless seen.contains input do throwError "Missing intermediate proposition {input}"
    let mut marked : NameSet := {}
    marked := marked.insert input
    let mut todo := #[input]
    while !todo.isEmpty do
      let v := todo.back!
      todo := todo.pop
      for user in back.getD v #[] do
        if !marked.contains user then
          marked := marked.insert user
          todo := todo.push user
    for name in expected do
      unless results.contains name do throwError "Missing expected result {name}"
    for name in results do
      if marked.contains name != expected.contains name then
        throwError "Inspect the occurrence of {input} in the expanded type of {name}"
    logInfo m!"Checked expanded result types for {input}"
  for ax in used do logInfo m!"Permitted axiom {ax}"
  logInfo m!"Checked {results.size} result types"
