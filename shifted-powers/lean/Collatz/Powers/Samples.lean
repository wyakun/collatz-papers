module

public import Collatz.Powers.Counts

@[expose] public section

namespace Collatz.Powers

/-- The ordered summands of `compute`, with the all-odd tail in the last entry. -/
def contributions (g : Test) (d r t : ℕ) : List ℕ :=
  ((List.range (cutoff d t)).map fun k =>
    2^(t-k-1-(t-(d*k+r))) * branchCount g (d*k) r t) ++ [2^(t-cutoff d t)]

theorem contributions_sum (g : Test) (d r t : ℕ) :
    (contributions g d r t).sum = compute g d r t := by
  simp [contributions,compute]
  generalize cutoff d t = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- Proposition 2.13, in increasing order of the parameter valuation. -/
theorem square_contributions :
    contributions (checkHigh 14) 2 3 14 = [268,368,464,512,448,256,128,128] ∧
    contributions checkSafe 2 3 14 = [0,0,0,256,384,256,128,128] := by
  decide +kernel

end Collatz.Powers
