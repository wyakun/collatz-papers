module

public import Collatz.RealMarks.Encoding

/-!
# Recovering the last rounded multiple
-/

@[expose] public section

namespace Collatz.RealMarks

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)

noncomputable section

variable {x y : ℝ} {a : ℕ → ℝ} {l j : ℕ}

lemma start_round (hx : |x| ≤ 3*δ) : round x = 0 := by
  have h : |(round x:ℝ)| < 1 := by
    rw [Precision.δ,abs_le] at hx
    have hh := abs_le.mp (abs_sub_round x)
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have h' : |round x| < 1 := by exact_mod_cast h
  rw [abs_lt] at h'
  omega

theorem Schedule.recover (s : Schedule a l) (hx : |x| ≤ 3*δ) (hy : |y| ≤ 3*δ)
    (h : code a l x = code a l y) (hj : j ≤ l) :
    round (a j*x) = round (a j*y) := by
  induction j with
  | zero => rw [s.zero,one_mul,one_mul,start_round hx,start_round hy]
  | succ j ih =>
    have he := read_letter (s.valid hj x) (s.valid hj y) (congrFun h ⟨j,hj⟩)
    rw [slip,slip,ih (by omega)] at he
    omega

theorem Schedule.close (s : Schedule a l) (hx : |x| ≤ 3*δ) (hy : |y| ≤ 3*δ)
    (h : code a l x = code a l y) :
    (4:ℝ)^l * |x-y| ≤ 1 := by
  apply le_trans (mul_le_mul_of_nonneg_right s.last (abs_nonneg (x-y)))
  have h' := abs_le.mp (abs_sub_round (a l*x))
  rw [s.recover hx hy h le_rfl] at h'
  rw [← abs_of_pos (s.pos _ le_rfl),← abs_mul,mul_sub,abs_le]
  have h'' := abs_le.mp (abs_sub_round (a l*y))
  constructor <;> linarith only [h',h'']

end

end Collatz.RealMarks
