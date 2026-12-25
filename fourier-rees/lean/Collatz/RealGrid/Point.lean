module

public import Collatz.RealWindow.Contributions

/-!
# Real amplification on the right-hand grid
-/

@[expose] public section

namespace Collatz.RealGrid

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealMarks RealWindow
open Barrier (position drift)
open Collatz.Subspace RunCost Watch
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {u e N j : ℕ} {k : ℤ}

def initialValue (u e : ℕ) (k : ℤ) : ℝ := (numerator (3^u) (2^e) k:ℝ) / 3^u

def raw (u e : ℕ) (k : ℤ) (x : Bits N) (j : ℕ) :=
  initialValue u e k * exp (position A B x j)

lemma phase_zero (u e : ℕ) (k : ℤ) (x : Bits N) :
    phase (grid u e x) k 0 = initialValue u e k := by
  rw [phase,BinaryExit.origin,initialValue]
  simp [grid,Grid.ofPowers,Exchange.height]

lemma amplify (x : Bits N) (j : ℕ) :
    exp (position A B x j) = (3:ℝ)^ones x (2*j)/4^j := by
  rw [position,A,B,exp_add,neg_mul,exp_neg,mul_comm (log 4),
    mul_comm (log 3),exp_nat_mul,exp_nat_mul,exp_log (by norm_num),exp_log (by norm_num)]
  rw [div_eq_mul_inv,mul_comm]

lemma raw_eq (x : Bits N) (j : ℕ) :
    raw u e k x j =
      ((grid u e x).num k 0:ℝ) / 3^u * ((3:ℝ)^ones x (2*j)/4^j) := by
  rw [raw,amplify,BinaryExit.origin]
  rfl

end

end Collatz.RealGrid
