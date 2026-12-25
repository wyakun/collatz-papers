module

public import Collatz.MarkSpacing.Parameters

/-!
# The candidates for a real crossing
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

open Barrier (position drift)
abbrev Point := ℕ × ℕ

def value (P : Point) := A*P.1+B*P.2

def amp (z : ℝ) (P : Point) := δ * exp (value P-z)

lemma step_bound {N j : ℕ} (w : Bits N) (hj : 2*(j+1) ≤ N) :
    position A B w (j+1) ≤ position A B w j + (A+2*B) := by
  have hl : (ones w (2*(j+1)) : ℝ) ≤ ones w (2*j) + 2 := by
    have h := BinaryExit.letters_bound w (s:=2*j) (by omega) hj
    exact_mod_cast (show ones w (2*(j+1)) ≤ ones w (2*j) + 2 by omega)
  unfold position
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hl B_pos.le]

lemma sum_increment {l N j : ℕ} (x : Bits (2*l)) (w : Bits N) (hj : 2*j ≤ N) :
    position A B (Fin.append x w) (l+j) = value (l,count x) + position A B w j := by
  simp only [position,value,mul_add 2 l,ones_append_right x w hj,Nat.cast_add]
  ring

structure Good (p z : ℝ) (n : ℕ) (P : Point) : Prop where
  lo : base n ≤ P.1
  hi : P.1 ≤ cap*base n
  typical : |(P.2:ℝ)-2*p*P.1| ≤ width n
  above : z < value P
  over : value P ≤ z+B

end

end Collatz.MarkSpacing
