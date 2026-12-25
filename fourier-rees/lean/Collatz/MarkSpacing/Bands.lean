module

public import Collatz.MarkSpacing.Candidates

/-!
# Time and count differences inside the strip
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

variable {p z : ℝ} {n : ℕ} {P R : Point}

lemma Good.count_diff (h : Good p z n P) (h' : Good p z n R) :
    |(P.2:ℝ)-R.2| ≤ 1+2*|(P.1:ℝ)-R.1| := by
  have hv : |value P-value R| ≤ B := by
    rw [abs_le]
    constructor <;> linarith only [h.above,h.over,h'.above,h'.over]
  have he : B*((P.2:ℝ)-R.2) = (value P-value R) - A*((P.1:ℝ)-R.1) := by
    unfold value; ring
  apply le_of_mul_le_mul_left _ B_pos
  rw [← abs_of_pos B_pos,← abs_mul,he,abs_of_pos B_pos]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  linarith only [hv, mul_le_mul_of_nonneg_right (A_small.trans log4_le)
    (abs_nonneg ((P.1:ℝ)-R.1))]

lemma Good.drift_diff (h : Good p z n P) (h' : Good p z n R) :
    |Barrier.drift A B p| * |(P.1:ℝ)-R.1| ≤ B+2*B*width n := by
  rw [← abs_mul,abs_le]
  constructor <;> linarith only [h.strip.1,h.strip.2,h'.strip.1,h'.strip.2]

lemma Good.time_diff (h : Good p z n P) (h' : Good p z n R) :
    |(P.1:ℝ)-R.1| ≤ (cap:ℝ)*base n := by
  have a : (P.1:ℝ) ≤ (cap:ℝ)*base n := by exact_mod_cast h.hi
  have b : (R.1:ℝ) ≤ (cap:ℝ)*base n := by exact_mod_cast h'.hi
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) P.1,Nat.cast_nonneg (α:=ℝ) R.1]

end

end Collatz.MarkSpacing
