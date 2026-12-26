module

import Records
import Lean.Util.CollectAxioms

/-!
# Project-wide axiom check

Check the declarations visible through each imported article module, including
generated declarations. This is a separate consistency check. The printed
types in Main and Definitions are needed to check the actual propositions.
-/

/-! Check the exact height, strict inequalities, power divisors and
line conclusion in the two input definitions by definitional equality.
This checks statements only. Neither example proves the input. -/

example : Collatz.Separation.External.BLS =
    (∃ H₀ : ℕ, ∀ a b c : ℤ, H₀ < max a.natAbs b.natAbs →
      ((max a.natAbs b.natAbs : ℕ) : ℝ)^(-(4.116201:ℝ)) <
      |a*Real.log 2 + b*Real.log 3 + c|) := rfl

example : Collatz.Subspace.External.Schlickewei23 =
    (∀ r : ℕ, 0 < r → ∃ lines : Finset (ℤ × ℤ), ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → x ≠ y →
     ∀ i j k l : ℕ, (2:ℤ)^i ∣ x → (3:ℤ)^j ∣ x → (2:ℤ)^k ∣ y → (3:ℤ)^l ∣ y →
      (|x| * |x-y|)^r * max |x| |y| ≤ ((2:ℤ)^i * 3^j * 2^k * 3^l)^r →
      ∃ w ∈ lines, w.1 ≠ 0 ∧ w.2 ≠ 0 ∧ w.1*x = w.2*y) := rfl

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
    let here := (`Records).isPrefixOf mod
    if here || (`Collatz).isPrefixOf mod then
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
  if article == 0 || localDecls == 0 then
    throwError "No article declarations found."
  logInfo m!"Checked {decls} visible declarations from {total} modules."
  logInfo m!"Of these, {localDecls} declarations from {article} modules belong to Records."
  logInfo m!"Axioms used: {used}"

/-!
Each row prescribes the number of copies of each external input and the
counts of positive parameters, upper bounds by one on such parameters and
nonnegative parameters. Check every assumption before the leading existential.
This structural test complements reading the full types and their definitions.
-/

open Lean Meta Elab Command in
run_cmd do
  let endpoints : Array (Name × Nat × Nat × Nat × Nat) := #[
    (``Collatz.B2.Band.band_digits, 1, 0, 0, 0),
    (``Collatz.B2.Band.band_mass, 0, 0, 0, 0),
    (``Collatz.B2.Band.critical_lower, 0, 0, 0, 0),
    (``Collatz.B2.Band.observed_Aplus, 1, 2, 1, 0),
    (``Collatz.B2.choose_fibres, 1, 2, 0, 0),
    (``Collatz.B2.competition_law, 1, 1, 0, 0),
    (``Collatz.B2.competition_linear, 1, 2, 0, 0),
    (``Collatz.B2.count_Aplus, 1, 2, 1, 0),
    (``Collatz.B2.critical_linear, 1, 3, 0, 0),
    (``Collatz.B2.deep_survival, 0, 1, 0, 0),
    (``Collatz.B2.Energy.energy, 1, 0, 0, 0),
    (``Collatz.B2.Energy.energy_law, 1, 0, 0, 0),
    (``Collatz.B2.Energy.table_gain, 1, 0, 0, 0),
    (``Collatz.B2.displacement_linear, 1, 2, 0, 0),
    (``Collatz.B2.false_price, 1, 2, 0, 0),
    (``Collatz.B2.finite_V, 1, 3, 0, 0),
    (``Collatz.B2.free_at_large, 1, 1, 0, 0),
    (``Collatz.B2.Gaps.common_survival, 0, 1, 0, 0),
    (``Collatz.B2.Gaps.geometric_records, 0, 0, 0, 1),
    (``Collatz.B2.Gaps.geometric_survival, 0, 1, 0, 0),
    (``Collatz.B2.grouped_linear, 1, 3, 0, 0),
    (``Collatz.B2.Groups.conditional_groups, 1, 3, 0, 0),
    (``Collatz.B2.local_linear, 1, 2, 0, 0),
    (``Collatz.B2.missed_linear, 1, 2, 0, 0),
    (``Collatz.B2.orbit_linear, 1, 3, 0, 0),
    (``Collatz.B2.records, 1, 0, 0, 0),
    (``Collatz.B2.reduction_V, 1, 3, 0, 0),
    (``Collatz.B2.replacement_law, 1, 1, 0, 0),
    (``Collatz.B2.residual_linear, 1, 2, 0, 0),
    (``Collatz.B2.residual_windows, 1, 2, 0, 0),
    (``Collatz.B2.selection_linear, 1, 2, 0, 0),
    (``Collatz.B2.selection_V, 1, 2, 1, 0),
    (``Collatz.B2.settle, 1, 2, 0, 0),
    (``Collatz.B2.signed_peel, 1, 2, 0, 0),
    (``Collatz.B2.shortening_linear, 1, 2, 0, 0),
    (``Collatz.B2.Starts.actual_orbits, 1, 0, 0, 0),
    (``Collatz.B2.Starts.integer_law, 1, 0, 0, 0),
    (``Collatz.B2.Starts.laws, 1, 1, 1, 0),
    (``Collatz.B2.Starts.prepare, 1, 0, 0, 0),
    (``Collatz.B2.Starts.short_law, 1, 0, 0, 0),
    (``Collatz.B2.Starts.transfer, 1, 1, 1, 0),
    (``Collatz.B2.Starts.translated, 1, 0, 0, 0),
    (``Collatz.B2.strong_drift, 0, 2, 1, 0),
    (``Collatz.B2.Tails.interval_law, 1, 2, 0, 0),
    (``Collatz.B2.Tails.intercept_tail, 1, 2, 1, 0),
    (``Collatz.B2.Tails.large_range, 1, 2, 1, 0),
    (``Collatz.B2.Tails.moderate_range, 1, 2, 1, 0),
    (``Collatz.B2.Tails.tail_probability, 1, 2, 1, 0),
    (``Collatz.B2.weak_endpoint, 0, 1, 0, 0),
    (``Collatz.B2.weak_survival, 0, 1, 0, 0),
    (``Collatz.B2.weak_window, 0, 1, 0, 0)]
  liftTermElabM do
    let zero ← Lean.Elab.Term.elabTerm (← `((0 : ℝ))) none
    let one ← Lean.Elab.Term.elabTerm (← `((1 : ℝ))) none
    for (name, ext, pos, upp, nn) in endpoints do
      let info ← getConstInfo name
      forallTelescope info.type fun xs target => do
        let mut s23 := 0
        let mut bls := 0
        let mut scalars := #[]
        let mut positive := #[]
        let mut capped := #[]
        let mut nonneg := #[]
        for x in xs do
          let t ← inferType x
          if t.isConstOf ``Collatz.Subspace.External.Schlickewei23 then
            s23 := s23 + 1
          else if t.isConstOf ``Collatz.Separation.External.BLS then
            bls := bls + 1
          else if t.isConstOf ``Real then
            scalars := scalars.push x
          else if t.isAppOfArity ``LT.lt 4 then
            let args := t.getAppArgs
            unless ← isDefEq args[2]! zero do
              throwError "Unexpected lower bound for {name} in {t}"
            positive := positive.push args[3]!
          else if t.isAppOfArity ``LE.le 4 then
            let args := t.getAppArgs
            if ← isDefEq args[2]! zero then
              nonneg := nonneg.push args[3]!
            else if ← isDefEq args[3]! one then
              capped := capped.push args[2]!
            else
              throwError "Unexpected weak inequality for {name} in {t}"
          else
            throwError "Unexpected premise of {name} with type {t}"
        unless s23 == ext && bls == ext && scalars.size == pos+nn &&
            positive.size == pos && capped.size == upp && nonneg.size == nn &&
            scalars.all (positive ++ nonneg).contains && capped.all positive.contains do
          throwError "Unexpected scalar or input profile for {name}"
        unless target.isAppOf ``Exists do
          throwError "Expected an existential conclusion for {name}"
    logInfo m!"Verified the outer premises of {endpoints.size} analytic endpoints."
