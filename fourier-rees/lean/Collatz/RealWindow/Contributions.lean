module

public import Collatz.RealWindow.Sum

/-!
# The next observations on the original word
-/

@[expose] public section

namespace Collatz.RealWindow

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks
open Barrier (position drift)
open Precision (δ)

noncomputable section

variable {N n t j : ℕ}

lemma future_eq (x : Bits N) (h : 2*t+2*depth n ≤ N) (hj : j ≤ depth n) :
    position A B x (t+j) =
      value (t,ones x (2*t)) + walk (future n t x) j := by
  rw [value,walk,future,position,position,Nat.mul_add,
    Opportunities.crop_ones x h (show 2*j ≤ 2*depth n by omega)]
  push_cast
  ring

lemma test_ok {z : ℝ} {P : Point} {y : Future n}
    (h : Fast y → 20*whites (multiplier y) (12*n) (amp z P) ≤ n) : test z P y = 1 := by
  rw [test]
  split
  · rename_i hy
    exact ite_eq_left (h hy)
  rfl

end

end Collatz.RealWindow
