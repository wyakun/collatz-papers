module

public import Collatz.RealMarks.Cheap

/-!
# The fixed logarithmic separation used at real exits
-/

@[expose] public section

namespace Collatz.MarkSpacing

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)
open Separation.External RealMarks

noncomputable section

/-- A homogeneous separation condition with a fixed integral exponent. -/
def Bound (C : ℝ) :=
  ∀ a b : ℤ, 0 < size a b →
    1 ≤ C*|a*log 2+b*log 3| * (size a b:ℝ)^5

lemma scale_size (a b : ℤ) (k : ℕ) :
    size (k*a) (k*b) = k * size a b := by
  simp only [size,Int.natAbs_mul,Int.natAbs_natCast]
  exact (mul_max_of_nonneg _ _ (Nat.zero_le k)).symm

lemma weaken {t x : ℝ} (ht : 1 ≤ t) (h : t ^ (-(4.116201:ℝ)) < x) :
    1 ≤ x*t^5 := by
  have ht' : 0 < t := one_pos.trans_le ht
  have hx : t ^ (-(5:ℝ)) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le ht (by norm_num : -(5:ℝ) ≤ -4.116201)).trans h.le
  rw [Real.rpow_neg ht'.le,show (5:ℝ) = ((5:ℕ):ℝ) by norm_num,
      Real.rpow_natCast,← one_div] at hx
  exact (div_le_iff₀ (by positivity)).mp hx

end

end Collatz.MarkSpacing
