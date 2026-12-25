module

public import Collatz.RealDecay.Exponential

/-!
# A single sparse input for both push-forward tests
-/

@[expose] public section

namespace Collatz.RealDecay

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealWindow RealGrid
open Watch
open Exchange (grid)
open Precision (δ)

noncomputable section

open Exchange (Sparse)

theorem band (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (hs : Sparse) : Precision.Exchange :=
  Exchange.exchange lines (records logs) hs

open Fourier GapLaw Precision Rees

/-- One common width for both tests. The internal remaining hypothesis
is the discounted single-frequency estimate at sparse biases. -/
theorem rees (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (hsparse : Sparse)
    {ε c : ℝ} (he : 0 < ε) (hc : 0 < c) :
    ∃ w : ℝ, 0 < w ∧ ∀ (s : ℕ) (hs : 0 < s) (d : Law), d.Valid ε s →
      ∀ p : ℕ, (p:ℝ) ≤ w*s →
        (∀ Y ⊆ range (N p), prob hs d (target s p Y) ≤ 4*Y.card/N p) ∧
        (∀ b, |prob hs d (DigitTest s p b) - 1/(N p:ℝ)| ≤ c/(N p:ℝ)) :=
  Exchange.rees lines (records logs) hsparse he hc

end

end Collatz.RealDecay
