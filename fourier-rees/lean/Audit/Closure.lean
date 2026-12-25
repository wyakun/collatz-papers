module

import Collatz
import Lean.Util.CollectAxioms

/-!
# Project-wide axiom check

Check the declarations visible through each imported article module, including
generated declarations. This is a separate consistency check. The printed
types in Main and Statements are needed to check the actual propositions.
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

/-!
An axiom list does not detect extra hypotheses. Inspect the binders of
the public analytic endpoints before their first existential quantifier.
Each scalar must have exactly one assumption 0 < x. The two Diophantine
inputs must occur once each. This structural check complements a reading
of the full types, particularly the conclusions and defined predicates.
-/

open Lean Meta Elab Command in
run_cmd do
  let endpoints : Array (Name × Nat) := #[
    (``Collatz.Continuation.rees_decrease, 1),
    (``Collatz.Continuation.starting_class, 2),
    (``Collatz.Continuation.window, 2),
    (``Collatz.Exchange.BlockLaw.conditional_coordinates, 3),
    (``Collatz.Exchange.BlockLaw.conditional_windows, 3),
    (``Collatz.Exchange.FreeWord.conditional_free, 3),
    (``Collatz.Exchange.LargeShifts.uniform, 4),
    (``Collatz.IntegerWindow.all_starts, 2),
    (``Collatz.IntegerWindow.fixed_words, 2),
    (``Collatz.IntegerWindow.free_fixed_words, 2),
    (``Collatz.IntegerWindow.translated, 2),
    (``Collatz.Precision.Conclusions.conditional_law, 2),
    (``Collatz.Precision.Conclusions.intervals, 2),
    (``Collatz.Precision.Conclusions.joint_predictions, 2),
    (``Collatz.Precision.Conclusions.joint_residues, 2),
    (``Collatz.Precision.Conclusions.joint_windows, 2),
    (``Collatz.Precision.Conclusions.odd, 2),
    (``Collatz.Precision.Conclusions.pairs, 2),
    (``Collatz.Precision.Conclusions.rees_criterion, 2),
    (``Collatz.Precision.Conclusions.rees_four_one, 2),
    (``Collatz.Precision.Conclusions.rees_one, 1),
    (``Collatz.Precision.Conclusions.unreduced, 2),
    (``Collatz.Precision.Geometric.push_forwards, 2),
    (``Collatz.Precision.JointWindow.actual_window, 2),
    (``Collatz.Precision.JointWindow.future_word, 2),
    (``Collatz.Precision.JointWindow.joint_window, 2),
    (``Collatz.SparseMoment.band, 0),
    (``Collatz.SparseMoment.rees, 2)]
  liftTermElabM do
    let zero ← Lean.Elab.Term.elabTerm (← `((0 : ℝ))) none
    for (name, arity) in endpoints do
      let info ← getConstInfo name
      forallTelescope info.type fun xs target => do
        let mut s23 := 0
        let mut bls := 0
        let mut scalars := #[]
        let mut positive := #[]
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
          else
            throwError "Unexpected premise of {name} with type {t}"
        unless s23 == 1 && bls == 1 && scalars.size == arity &&
            positive.size == arity && scalars.all positive.contains do
          throwError "Unexpected scalar or input profile for {name}"
        if name == ``Collatz.SparseMoment.band then
          unless target.isConstOf ``Collatz.Precision.Exchange do
            throwError "Expected the positive exchange estimate"
        else
          unless target.isAppOf ``Exists do
            throwError "Expected an existential conclusion for {name}"
    logInfo m!"Verified the outer premises of {endpoints.size} analytic endpoints."
