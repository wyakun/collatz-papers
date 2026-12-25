module

public import Collatz.RealMarks.Cost

/-!
# Counting inexpensive codes by a product estimate
-/

@[expose] public section

namespace Collatz.RealMarks

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)

noncomputable section

lemma price_sum : ∑ c : Fin 16, price c ≤ 1 + 16/1024 := by
  have h (c : Fin 16) : price c ≤ (if c = letter 0 then (1:ℝ) else 0) + 1/1024 := by
    rw [price,fine]
    split <;> norm_num
  refine le_trans (sum_le_sum (fun i _ => h i)) ?_
  simp [sum_add_distrib]
  norm_num

theorem mass (n : ℕ) : ∑ c : Code (12*n), weight c ≤ (2:ℝ)^n := by
  unfold weight Code
  rw [← Fintype.prod_sum (κ:=fun _ : Fin (12*n) => Fin 16) (fun _ j => price j),
    prod_const,card_univ,Fintype.card_fin,pow_mul]
  have h : 0 ≤ ∑ c : Fin 16, price c := sum_nonneg (fun _ _ => by unfold price; positivity)
  refine pow_le_pow_left₀ (pow_nonneg h _) ?_ n
  refine le_trans (pow_le_pow_left₀ h price_sum 12) ?_
  norm_num

def short (n : ℕ) := univ.filter (fun c : Code (12*n) => 10*cost c ≤ n)

theorem short_bound (n : ℕ) : ((short n).card:ℝ) ≤ (2^n:ℝ)^2 := by
  have h (c : Code (12*n)) (hc : c ∈ short n) : (1/2:ℝ)^n ≤ weight c := by
    rw [formula]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (mem_filter.mp hc).2
  have he := (sum_le_sum h).trans ((sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun _ _ _ => weight_nn _)).trans (mass n))
  rw [sum_const,nsmul_eq_mul,div_pow,one_pow,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity),← sq] at he
  exact he

end

end Collatz.RealMarks
