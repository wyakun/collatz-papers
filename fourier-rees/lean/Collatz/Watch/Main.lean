module

public import Collatz.Watch.Compact
public import Collatz.Exchange.Finish

/-!
# The frequency sum and both residue tests
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

theorem band (ext : Collatz.Subspace.External.Schlickewei23)
    (hw : Observation) (hs : Sparse) : Precision.Exchange :=
  Exchange.exchange ext (compact hw) hs

open Fourier GapLaw Precision Rees

/-- Intermediate reduction. The observation and sparse estimates are
discharged in the proof of Collatz.SparseMoment.rees. -/
theorem rees (ext : Collatz.Subspace.External.Schlickewei23)
    (hw : Observation) (hsparse : Sparse) {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ (s : ℕ) (hs : 0 < s) (d : Law), d.Valid ε s →
      ∀ p : ℕ, (p:ℝ) ≤ w*s →
        (∀ Y ⊆ range (N p), prob hs d (target s p Y) ≤ 4*Y.card/N p) ∧
        (∀ b, |prob hs d (DigitTest s p b) - 1/(N p:ℝ)| ≤ c/(N p:ℝ)) :=
  Exchange.rees ext (compact hw) hsparse he hc

end

end Collatz.Watch
