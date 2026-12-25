module

public import Collatz.MarkSpacing.Drift

/-!
# The two integer exponents of a candidate difference
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

variable {C p z : ℝ} {n : ℕ} {P R : Point}

def coeffA (P R : Point) : ℤ := -2 * ((P.1:ℤ)-R.1)
def coeffB (P R : Point) : ℤ := (P.2:ℤ)-R.2

lemma form (P R : Point) :
    value P-value R = (coeffA P R:ℝ)*log 2 + (coeffB P R:ℝ)*log 3 := by
  rw [value,value,A_form,B,coeffA,coeffB]
  push_cast
  ring

lemma nonzero (h : P ≠ R) : 0 < size (coeffA P R) (coeffB P R) := by
  by_contra! he
  unfold size coeffA coeffB at he
  exact h (Prod.ext (by omega) (by omega))

lemma Good.size_le (h : Good p z n P) (h' : Good p z n R)
    (ht : |(P.1:ℝ)-R.1| < (v n:ℝ)^4) :
    (size (coeffA P R) (coeffB P R):ℝ) ≤ 3*(v n:ℝ)^4 := by
  have he (r : ℤ) : (r.natAbs:ℝ) = |(r:ℝ)| := by
    have h := congrArg (fun x : ℤ => (x:ℝ)) (Int.natCast_natAbs r)
    simpa only [Int.cast_natCast,Int.cast_abs] using h
  rw [size,Nat.cast_max,max_le_iff,he,he,coeffA,coeffB]
  push_cast
  have hv := one_le_pow₀ (v_real n) (n:=4)
  rw [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> linarith only [h.count_diff h',ht,hv]

end

end Collatz.MarkSpacing
