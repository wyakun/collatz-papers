module
import Crossings
import Lean.Util.CollectAxioms

/-!
An audit of the imported article. No part of this file is imported by
the proof modules. The two equalities below compare statements. Neither
constructs a proof of the external assertion.
-/

open Crossings External

/-! Bilu, Theorem 2.3, restricted to rational forms. The conclusion uses
rational normals of hyperplanes containing the exceptional subspaces. -/
example (z : ℚ) : localAbs none z = |(z : ℝ)| := rfl
example (p : Nat.Primes) (z : ℚ) :
    localAbs (some p) z = (padicNorm p.val z : ℝ) := rfl

example : Schlickewei =
    (∀ n : ℕ, 2 ≤ n → ∀ S : Finset (Option Nat.Primes), none ∈ S →
      ∀ L : Option Nat.Primes → Fin n → Fin n → ℚ,
      (∀ v ∈ S, LinearIndependent ℚ (L v)) →
      ∀ δ : ℝ, 0 < δ → ∃ A : Finset (Fin n → ℚ), ∀ x : Fin n → ℤ,
        0 < ((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ) →
        (∏ v ∈ S, ∏ j,
          localAbs v (∑ i, L v j i * (x i : ℚ))) <
          ((Finset.univ.sup (fun i => (x i).natAbs) : ℕ) : ℝ) ^ (-δ) →
        ∃ a ∈ A, a ≠ 0 ∧ (∑ i, a i * (x i : ℚ)) = 0) := rfl

/-! Mannaa and Coquand, Theorem 1.9, with the positive degree restriction.
The fraction field is the field of Laurent series up to canonical isomorphism. -/
example (K : Type) [Field K] [CharZero K] [IsAlgClosed K] :
    NewtonPuiseux K =
    (∀ f : Polynomial (PowerSeries K), f.Monic → 0 < f.natDegree →
       (f.map (algebraMap (PowerSeries K) (FractionRing (PowerSeries K)))).Separable →
       ∃ m : ℕ, ∃ hm : m ≠ 0,
         (f.map (PowerSeries.expand m hm).toRingHom).Splits) := rfl

open Lean in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut used : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Crossings).isPrefixOf mod then
      modules := modules + 1
      for info in data.constants do
        let name := info.name
        if (env.find? name).isSome then
          decls := decls + 1
          for axName in ← collectAxioms name do
            unless allowed.contains axName do
              throwError "Unexpected axiom {axName} in {name} from {mod}"
            unless used.contains axName do
              used := used.push axName
  unless modules > 1 && decls > 0 do
    throwError "No article modules or declarations found"
  logInfo m!"Checked {decls} visible declarations from {modules} modules."
  logInfo m!"Axioms used = {used}"

/-! Each row lists a paper declaration, the expected numbers of copies
of the two external statements and the type heads of the remaining
outer binders, in order. A plus marks a proposition. This guard detects
changes to the interface. Full types and the bodies of the mathematical
predicates are printed separately by Statements.lean. -/
open Lean Meta Elab Command in
run_cmd do
  let entries : Array (Name × Nat × Nat × String) := #[
    (``Crossings.Finite.finite_trajectories_endpoint, 1, 1, "Nat Real +LT.lt Crossings.Finite.Format Nat Real +LT.lt"),
    (``Crossings.Finite.finite_trajectories, 1, 1, "Nat Real +LT.lt Crossings.Finite.Format Nat Real +LT.lt"),
    (``Crossings.Finite.bounded_power, 1, 1, "Nat Nat Real +LT.lt Crossings.Finite.Format Nat +LT.lt +LT.lt +Odd Real"),
    (``Crossings.Finite.shifted_power, 1, 1, "Nat Nat Real Real +LT.lt Crossings.Finite.Format Nat +LT.lt +LT.lt +Odd +LT.lt Finset Real Nat"),
    (``Crossings.Finite.power_examples, 1, 1, "Nat Real +LT.lt Crossings.Finite.Format Nat +LT.lt forall +Membership.mem"),
    (``Crossings.Arithmetic.Scale.transport, 1, 0, "Ultrafilter Crossings.Arithmetic.Scale Sort Fintype +Nonempty Finset +Membership.mem forall +LinearIndependent forall +forall +forall"),
    (``Crossings.Arithmetic.Scale.monomials, 1, 0, "Ultrafilter Crossings.Arithmetic.Scale Sort forall Finset +Membership.mem +forall +forall +forall"),
    (``Crossings.Arithmetic.Scale.monomial_value, 1, 0, "Ultrafilter Crossings.Arithmetic.Scale Sort forall Finset Fintype +Nonempty +Membership.mem +forall +forall +forall forall +forall Crossings.External.Place"),
    (``Crossings.Arithmetic.Scale.arbitrary_products, 1, 0, "Ultrafilter Crossings.Arithmetic.Scale Sort forall +forall +forall"),
    (``Crossings.Arithmetic.Scale.algebraic_wide, 1, 0, "Ultrafilter Crossings.Arithmetic.Scale Finset Subtype"),
    (``Crossings.Arithmetic.Scale.unrestricted, 1, 0, "Ultrafilter Crossings.Arithmetic.Scale Finset Subtype"),
    (``Crossings.Arithmetic.Scale.ai_wideAll, 1, 0, "Ultrafilter Crossings.Arithmetic.Scale Sort forall"),
    (``Crossings.Arithmetic.Scale.integral_combination, 1, 0, "Ultrafilter Crossings.Arithmetic.Scale Subtype"),
    (``Crossings.Arithmetic.Scale.integral_minpoly, 1, 0, "Ultrafilter Crossings.Arithmetic.Scale Subtype +IsAlgebraic +Membership.mem Nat"),
    (``Crossings.Arithmetic.Scale.integral_conjugate_weight, 1, 0, "Ultrafilter Crossings.Arithmetic.Scale Sort Field Algebra Crossings.External.Place forall +forall +forall +forall Subtype +IsAlgebraic +Ne variable +Eq"),
    (``Crossings.Arithmetic.Scale.gap, 1, 1, "Ultrafilter Crossings.Arithmetic.Scale IntermediateField +FiniteDimensional"),
    (``Crossings.Arithmetic.Scale.gap_height, 1, 1, "Ultrafilter Crossings.Arithmetic.Scale IntermediateField +FiniteDimensional"),
    (``Crossings.Arithmetic.Scale.small_integral_bases, 1, 1, "Ultrafilter Crossings.Arithmetic.Scale IntermediateField +FiniteDimensional +forall"),
    (``Crossings.Geometry.Window.last_crossing_sequences, 1, 1, "Ultrafilter forall forall forall +Filter.Tendsto +Filter.Eventually +Exists +Exists"),
    (``Crossings.Geometry.Window.pair_maximal, 0, 0, "Ultrafilter forall forall forall Crossings.Geometry.Window Set Set +LE.le +MeasurableSet"),
    (``Crossings.Geometry.Window.measured_levels, 1, 0, "Ultrafilter forall forall forall Crossings.Geometry.Window"),
    (``Crossings.Geometry.Window.last_crossings_result, 1, 1, "Ultrafilter forall forall forall Crossings.Geometry.Window Set +Set.Countable"),
    (``Crossings.Geometry.Window.last_either, 1, 1, "Ultrafilter forall forall forall Crossings.Geometry.Window Set +Set.Countable"),
    (``Crossings.Geometry.Window.odd_crossings, 1, 0, "Ultrafilter forall forall forall Crossings.Geometry.Window +LT.lt Subtype +Membership.mem +Crossings.Geometry.Window.Saving +Membership.mem forall +Eq +Filter.Eventually"),
    (``Crossings.Geometry.Window.exists_iff, 0, 0, "Ultrafilter forall forall Crossings.Arithmetic.Scale"),
    (``Crossings.Geometry.Window.time_class_lemma, 1, 1, "Ultrafilter forall forall forall Crossings.Geometry.Window Set +Set.Countable"),
    (``Crossings.Geometry.Window.exceptional_slopes, 0, 0, "Ultrafilter forall forall forall Crossings.Geometry.Window Set +Set.Countable"),
    (``Crossings.Geometry.Window.exceptional_intercepts, 1, 1, "Ultrafilter forall forall forall Crossings.Geometry.Window Set +Set.Countable"),
    (``Crossings.Geometry.Window.full_packing, 1, 0, "Ultrafilter forall forall forall Crossings.Geometry.Window +LT.lt Crossings.Geometry.Family +Crossings.Geometry.Packed"),
    (``Crossings.Geometry.Window.packing, 1, 0, "Ultrafilter forall forall forall Crossings.Geometry.Window forall forall Real Real +Crossings.Geometry.Window.Within +Crossings.Geometry.Window.Within +Crossings.Geometry.Lim +Crossings.Geometry.Lim +LT.lt Crossings.Geometry.Family +Crossings.Geometry.Packed"),
    (``Crossings.Geometry.Window.packing_finset, 1, 0, "Ultrafilter forall forall forall Crossings.Geometry.Window forall forall Real Real +Crossings.Geometry.Window.Within +Crossings.Geometry.Window.Within +Crossings.Geometry.Lim +Crossings.Geometry.Lim +LE.le +LT.lt Finset +forall +Crossings.Geometry.DisjointInteriors"),
    (``Crossings.Geometry.Window.prime_discount, 1, 0, "Ultrafilter forall forall forall Crossings.Geometry.Window forall forall Real Real +Crossings.Geometry.Window.Within +Crossings.Geometry.Window.Within +Crossings.Geometry.Lim +Crossings.Geometry.Lim +LT.lt Crossings.Geometry.Family +Crossings.Geometry.Packed Subtype +Membership.mem +Crossings.Geometry.Window.Saving"),
    (``Crossings.Geometry.Window.independent_times_endpoint, 1, 1, "Ultrafilter forall forall +Filter.Tendsto +Filter.Eventually Real +LT.lt +Filter.Eventually"),
    (``Crossings.Geometry.Window.independent_times, 1, 1, "Ultrafilter forall forall +Filter.Tendsto +Filter.Eventually Real +LT.lt +Filter.Eventually"),
    (``Crossings.Geometry.Window.time_result, 1, 1, "Ultrafilter forall forall Crossings.Geometry.Window Real +LT.lt +Filter.Eventually Set +Set.Countable"),
    (``Crossings.Geometry.Boundary.zero_slack, 0, 0, "forall Ultrafilter +LE.le +Filter.Tendsto"),
    (``Crossings.Specified.specified_dates, 1, 0, "Nat Real Real Real Nat Nat Nat Finset +LT.lt +Odd +LT.lt +LT.lt +LT.lt"),
    (``Crossings.Finite.moving_scales, 1, 1, "Nat forall forall forall +Crossings.Finite.DistinctWindows +Filter.Tendsto +Filter.Eventually +LT.lt Nat Crossings.Finite.Format"),
    (``Crossings.Finite.sample_between, 1, 1, "Nat forall forall forall +Crossings.Finite.DistinctWindows +Filter.Tendsto +Filter.Eventually +LT.lt Nat Crossings.Finite.Format forall +Filter.Eventually"),
    (``Crossings.Finite.primitive_cycles, 1, 1, "Nat forall forall forall +Filter.Tendsto +Filter.Eventually +Filter.Tendsto +Filter.Eventually +LT.lt Nat Crossings.Finite.Format"),
    (``Crossings.Finite.few_described, 1, 1, "Real Nat Crossings.Finite.Format +LT.lt"),
    (``Crossings.Finite.cycle_criterion, 1, 1, ""),
    (``Crossings.Arithmetic.cycle_gap, 1, 0, ""),
    (``Crossings.Geometry.Window.pointLaw, 1, 1, ""),
    (``Crossings.Finite.all_records, 1, 1, "Nat Real +LT.lt Nat Crossings.Finite.Format +LT.lt"),
    (``Crossings.Finite.enlarged_records, 1, 1, "Nat Real +LT.lt Nat Crossings.Finite.Format +LT.lt"),
    (``Crossings.Finite.open_criterion, 0, 0, "Nat +LT.lt"),
    (``Crossings.Finite.three_clocks, 1, 1, "Nat forall forall forall Real +Crossings.Finite.DistinctWindows +Filter.Tendsto +Filter.Eventually +LT.lt Nat Crossings.Finite.Format +LT.lt"),
    (``Crossings.Finite.terminal_clocks, 1, 1, "Nat forall forall forall +Crossings.Finite.DistinctWindows +Filter.Tendsto +Filter.Eventually +LT.lt Nat Crossings.Finite.Format +Filter.Tendsto"),
    (``Crossings.Finite.optimal_windows, 1, 1, "Ultrafilter forall forall +Filter.Tendsto +Filter.Eventually Real +Filter.Eventually forall forall Real Real +Filter.Eventually +Filter.Tendsto +Filter.Tendsto +LT.lt"),
    (``Crossings.Finite.optimal_count, 1, 1, "Ultrafilter Nat forall forall Crossings.Geometry.Window forall forall Real Real Crossings.Finite.Format Crossings.Finite.Mode +LT.lt +Crossings.Finite.FullFormat +Filter.Eventually +Crossings.Finite.Ends +Crossings.Finite.Ends +LT.lt"),
    (``Crossings.Finite.component_bounds, 1, 1, "Ultrafilter forall forall forall forall Real Real Nat Nat Nat Crossings.Finite.Format Crossings.Geometry.Window Crossings.Finite.Mode +LT.lt +Crossings.Finite.FullFormat +Filter.Eventually +Crossings.Finite.Ends +Crossings.Finite.Ends +LT.lt +LE.le forall +forall +forall +LE.le"),
    (``Crossings.Finite.component_exact, 1, 1, "Ultrafilter forall forall forall forall Real Real Nat Nat Nat Crossings.Finite.Format Crossings.Geometry.Window Crossings.Finite.Mode +LT.lt +Crossings.Finite.FullFormat +Filter.Eventually +Crossings.Finite.Ends +Crossings.Finite.Ends +LT.lt +LE.le forall +forall +forall +Eq"),
    (``Crossings.Finite.arity_limit, 1, 1, "Ultrafilter forall forall forall forall Real Real Crossings.Finite.Format Crossings.Finite.Mode Crossings.Geometry.Window +Filter.Eventually +Crossings.Finite.Ends +Crossings.Finite.Ends +Crossings.Finite.FullFormat +LE.le +LT.lt forall"),
    (``Crossings.Finite.Mode.component_upper, 0, 0, "Ultrafilter forall forall forall forall Real Real Nat Nat Crossings.Finite.Format Crossings.Finite.Mode Crossings.Geometry.Window Nat +Crossings.Finite.FullFormat +Filter.Eventually +Crossings.Finite.Ends +Crossings.Finite.Ends +LE.le forall +forall +forall +LE.le"),
    (``Crossings.Finite.Mode.centre_min, 0, 0, "Nat Nat Nat Crossings.Finite.Format Real Crossings.Finite.Mode +LT.lt +Crossings.Finite.FullFormat Nat Nat Real Real +Crossings.Finite.Band +LE.le +LE.le +LE.le"),
    (``Crossings.Finite.Mode.budget_zero, 0, 0, "Nat Nat Crossings.Finite.Format Real Crossings.Finite.Mode +LT.lt +Crossings.Finite.FullFormat Nat Nat Real Real +Crossings.Finite.Band +LT.lt +LE.le"),
    (``Crossings.Finite.Mode.reverse_limits, 0, 0, "Nat Crossings.Finite.Format Ultrafilter forall forall forall forall Crossings.Finite.Mode +LT.lt +Crossings.Finite.FullFormat Crossings.Geometry.Window +Filter.Eventually"),
    (``Crossings.Finite.Mode.arity_zero, 0, 0, "Crossings.Finite.Format Nat Nat Real Crossings.Finite.Mode +Crossings.Finite.FullFormat +LE.le Nat Nat Real Real +Crossings.Finite.Band +LT.lt +LE.le +LT.lt Finset"),
    (``Crossings.Finite.Mode.reverse_arity, 0, 0, "Ultrafilter forall forall forall forall Crossings.Finite.Format Crossings.Finite.Mode Crossings.Geometry.Window +Filter.Eventually +Crossings.Finite.FullFormat +LE.le forall Real +LT.lt"),
    (``Crossings.Finite.parity_bound, 1, 1, "Nat Real Real Real +LT.lt Crossings.Finite.Format Nat Real +LT.lt +LE.le +LT.lt"),
    (``Crossings.Finite.parity_bounded, 1, 1, "Nat Nat Real Real Real +LT.lt Crossings.Finite.Format Nat +LT.lt +LE.le +LT.lt +LT.lt +Odd Real"),
    (``Crossings.Finite.parity_shifted, 1, 1, "Nat Nat Real Real Real Real +LT.lt Crossings.Finite.Format Nat +LT.lt +LE.le +LT.lt +LT.lt +Odd +LT.lt Finset Real Nat"),
    (``Crossings.Finite.parity_endpoint, 1, 1, "Nat Real +LT.lt Crossings.Finite.Format Nat Real +LT.lt"),
    (``Crossings.Finite.checkWord_iff, 0, 0, "Nat Crossings.Bits Real"),
    (``Crossings.Finite.word_examples, 0, 0, ""),
    (``Crossings.Finite.random_prefixes, 1, 1, "Sort MeasurableSpace MeasureTheory.Measure +MeasureTheory.IsProbabilityMeasure forall Real +Crossings.Finite.Bernoulli +LT.lt +LT.lt"),
    (``Crossings.Finite.representative_unique, 0, 0, "Sort forall variable Nat"),
    (``Crossings.PrescriptionBridge.theorem_6_4, 0, 0, "Nat Nat +LT.lt +LT.lt +LT.lt Set +LE.le +IsClosed"),
    (``Crossings.PrescriptionBridge.construction, 0, 0, "Nat Nat +LT.lt +LT.lt +LT.lt Set +LE.le +IsClosed"),
    (``Crossings.PrescriptionBridge.initial_segment, 0, 0, "Nat Nat Real +LT.lt +LT.lt +LT.lt +Membership.mem"),
    (``Crossings.Tail.initial_segment_limit, 1, 1, "Nat Nat Real +LT.lt +LT.lt +LT.lt +Membership.mem"),
    (``Crossings.Tail.fraction_limit, 1, 1, "forall Nat Nat Nat Real Crossings.Finite.Format forall +Crossings.PrescriptionBridge.Initial Crossings.Finite.Mode +LT.lt +Crossings.Finite.FullFormat +Filter.Tendsto +Or"),
    (``Crossings.Tail.all_odd_sharpness, 0, 0, "Nat Crossings.Finite.Format Real Crossings.Finite.Mode +Crossings.Finite.FullFormat +LT.lt +LT.lt"),
    (``Crossings.Tail.three_phases, 0, 0, ""),
    (``Crossings.Tail.three_primes_minimal, 0, 0, "Crossings.Finite.Format +Crossings.Finite.FullFormat +Crossings.Tail.PhaseSupport"),
    (``Crossings.Tail.three_limit, 1, 1, "Real +Membership.mem"),
    (``Crossings.PrescriptionBridge.Realized.block_test, 0, 0, "forall Nat Nat Set Real Real +Crossings.PrescriptionBridge.Realized +LE.le +LT.lt +LE.le +LE.le"),
    (``Crossings.PrescriptionBridge.Realized.block_test_iff, 0, 0, "forall Nat Nat Set Ultrafilter Real Real +Crossings.PrescriptionBridge.Realized +LE.le +LT.lt +LE.le +LE.le +LE.le"),
    (``Crossings.PrescriptionBridge.three_blocks, 0, 0, ""),
    (``Crossings.Finite.Mode.arity_zero_three, 0, 0, "Crossings.Finite.Format Nat Nat Real Crossings.Finite.Mode +LT.lt +LE.le Nat Real Real +Crossings.Finite.Band +LT.lt +LE.le Finset"),
    (``Crossings.Finite.Mode.arity_F_zero_three, 0, 0, "Crossings.Finite.Format Nat Real Crossings.Finite.Mode +LT.lt +LE.le Ultrafilter forall forall forall forall +Filter.Eventually +LT.lt +LE.le Nat"),
    (``Crossings.Finite.Mode.reverse_arity_three, 0, 0, "Crossings.Finite.Format Crossings.Finite.Mode +LT.lt +LE.le Ultrafilter forall forall forall forall +Filter.Eventually forall Real +LT.lt"),
    (``Crossings.Finite.Mode.reverse_arity_limits_three, 0, 0, "Crossings.Finite.Format Crossings.Finite.Mode +LT.lt +LE.le Ultrafilter forall forall forall forall +Filter.Eventually forall"),
    (``Crossings.Sharp.three_term_counterexample, 1, 0, "Finset +LE.le"),
    (``Crossings.Sharp.three_term_count, 1, 0, "Ultrafilter Crossings.Arithmetic.Pr +LE.le +LE.le Crossings.Finite.Format +LE.le +LE.le +Not Crossings.Finite.Mode Nat +LT.lt"),
    (``Crossings.Sharp.state_pass, 1, 0, "Ultrafilter Nat Nat Nat Crossings.Arithmetic.Scale Finset Crossings.Arithmetic.Pr forall +LE.le +Not +Crossings.Arithmetic.Scale.Rate forall forall forall +forall +forall +forall +LinearIndependent +forall"),
    (``Crossings.Sharp.necessary, 1, 0, "Ultrafilter +LE.le Crossings.Finite.Mode Crossings.Finite.Format +LE.le +Crossings.Sharp.Recovers"),
    (``Crossings.Sharp.one_parameter_finite, 0, 0, "Nat Nat Nat +LE.le +LT.lt +LT.lt Crossings.Finite.Mode Crossings.Finite.Format +Crossings.Finite.FullFormat Real +LE.le +LE.le"),
    (``Crossings.Sharp.one_parameter_zero, 0, 0, "Ultrafilter Crossings.Arithmetic.Pr +LE.le +LE.le Crossings.Finite.Mode Crossings.Finite.Format +Crossings.Finite.FullFormat Nat +LT.lt"),
    (``Crossings.Sharp.recovery_iff, 1, 1, "Ultrafilter +LE.le Crossings.Finite.Mode Crossings.Finite.Format +LT.lt +LE.le"),
    (``Crossings.Sharp.pair_pass, 0, 0, "Ultrafilter Crossings.Arithmetic.Scale Nat Nat Nat +LE.le forall +Crossings.Arithmetic.Scale.Rate forall Subtype forall forall +forall +AlgebraicIndependent +forall"),
    (``Crossings.Sharp.no_survivors, 0, 0, "Ultrafilter Crossings.Arithmetic.Pr Crossings.Geometry.Window +LE.le"),
    (``Crossings.Sharp.generic_weights, 0, 0, "Set forall +MeasurableSet +Measurable +Set.InjOn Real +Ne Nat"),
    (``Crossings.Sharp.suffix_formula, 0, 0, "Nat Nat Nat +LE.le +LT.lt +LE.le"),
    (``Crossings.Sharp.inner_eq_width, 0, 0, "Nat Ultrafilter forall forall forall forall Real Real Crossings.Finite.Mode Crossings.Geometry.Window +Filter.Eventually +Crossings.Finite.Ends +Crossings.Finite.Ends +LT.lt +LT.lt Crossings.Finite.Format +forall")]
  liftTermElabM do
    let np ← Lean.Elab.Term.elabTerm (← `(∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
      Crossings.External.NewtonPuiseux k)) none
    for (name, expectedST, expectedNP, profile) in entries do
      let info ← getConstInfo name
      forallTelescope info.type fun xs target => do
        let mut st : Nat := 0
        let mut puiseux : Nat := 0
        let mut kinds : Array String := #[]
        for x in xs do
          let t ← inferType x
          if t.isConstOf ``Crossings.External.Schlickewei then
            st := st + 1
          else if t.isForall && (← isDefEq t np) then
            puiseux := puiseux + 1
          else
            let key := match t.getAppFn with
              | .const n _ => n.toString
              | .forallE .. => "forall"
              | .sort .. => "Sort"
              | .fvar .. => "variable"
              | _ => "other"
            kinds := kinds.push (if ← isProp t then "+" ++ key else key)
        let sig := String.intercalate " " kinds.toList
        unless st == expectedST && puiseux == expectedNP && sig == profile do
          throwError "Premises changed in {name}, ST {st}, NP {puiseux}, shape {sig}"
        unless ← isProp target do
          throwError "Expected a proposition at the end of {name}"
    logInfo m!"Verified the premise profiles of {entries.size} declarations."
