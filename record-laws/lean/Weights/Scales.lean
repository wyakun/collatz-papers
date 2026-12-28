module

public import Weights.Minima

/-! Geometric blocks for the path estimates. The real square root of a block length is exactly a power of two. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates

def spanAt (k : ℕ) : ℕ := 4^k
def unitAt (k : ℕ) : ℝ := 2^k
def tol (k : ℕ) : ℝ := 1 / (k+1:ℝ)^2
def lowerAt (k : ℕ) := unitAt k * tol k

lemma unit_pos (k : ℕ) : 0 < unitAt k := by unfold unitAt; positivity
lemma unit_ge (k : ℕ) : 1 ≤ unitAt k := one_le_pow₀ (by norm_num)
lemma tol_pos (k : ℕ) : 0 < tol k := by unfold tol; positivity
lemma lowerAt_pos (k : ℕ) : 0 < lowerAt k := mul_pos (unit_pos _) (tol_pos _)
lemma span_pos (k : ℕ) : 0 < spanAt k := by unfold spanAt; positivity
lemma span_succ (k : ℕ) : spanAt (k+1) = 4*spanAt k := pow_succ' _ _
lemma unit_succ (k : ℕ) : unitAt (k+1) = 2*unitAt k := pow_succ' _ _
lemma span_sq (k : ℕ) : (spanAt k:ℝ) = unitAt k ^ 2 := by
  rw [spanAt,unitAt,Nat.cast_pow,Nat.cast_ofNat,← pow_mul,mul_comm, pow_mul]
  norm_num

lemma rt_span (k : ℕ) : unitAt k ≤ rt (spanAt k) := by
  have he := rt_sq (spanAt k)
  rw [span_sq] at he
  nlinarith [rt_pos (spanAt k)]

lemma tol_sum : Summable tol := by
  have he : Summable (fun k : ℕ => 1/(k:ℝ)^2) := Real.summable_one_div_nat_pow.mpr (by decide)
  unfold tol
  simpa only [Nat.cast_add,Nat.cast_one] using (summable_nat_add_iff 1).mpr he

lemma unit_sum (a : ℕ) : Summable (fun k : ℕ => (k:ℝ)^a / unitAt k) := by
  simpa only [div_eq_mul_inv,inv_pow,unitAt] using
    summable_pow_mul_geometric_of_norm_lt_one a (by norm_num : ‖(2:ℝ)⁻¹‖ < 1)

lemma span_log (k : ℕ) : 1 + log (1+spanAt (k+1)) ≤ 5*((k:ℝ)+1) := by
  have he : (1:ℝ)+spanAt (k+1) ≤ (4:ℝ)^(k+2) := by
    have hh : (1:ℝ) ≤ 4^(k+1) := one_le_pow₀ (by norm_num)
    unfold spanAt
    push_cast
    rw [pow_succ _ (k+1)]
    linarith
  have hl := log_le_log (by positivity) he
  rw [log_pow] at hl
  push_cast at hl
  have h₄ : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num,log_mul (by norm_num) (by norm_num)]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  nlinarith

lemma small_offset (A : ℝ) : ∀ᶠ k in atTop, 5*((k:ℕ):ℝ)+A ≤ lowerAt k := by
  have h (a : ℕ) := (unit_sum a).tendsto_atTop_zero
  have ht : Tendsto (fun k : ℕ => (5*k+A)*((k:ℝ)+1)^2/unitAt k) atTop (𝓝 0) := by
    have he := (((h 3).const_mul 5).add ((h 2).const_mul (10+A))).add
      (((h 1).const_mul (5+2*A)).add ((h 0).const_mul A))
    simp only [mul_zero,add_zero] at he
    exact he.congr' (Eventually.of_forall fun k => by ring)
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with k hk
  rw [lowerAt,tol,← div_eq_mul_one_div,le_div_iff₀ (by positivity)]
  exact (div_lt_one (unit_pos k) |>.mp hk).le

end
end Collatz.Weights
