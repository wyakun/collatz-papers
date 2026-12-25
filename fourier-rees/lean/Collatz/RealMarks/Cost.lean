module

public import Collatz.RealMarks.Reading

/-!
# Charging nonzero letters to white marks
-/

@[expose] public section

namespace Collatz.RealMarks

open Finset Classical Filter Topology Real Rates Powers
open Precision (δ)

noncomputable section

variable {l n : ℕ} {a : ℕ → ℝ}

def whites (a : ℕ → ℝ) (l : ℕ) (x : ℝ) :=
  ∑ j ∈ range (l+1), white (a j*x)

def cost (c : Code l) := ∑ j : Fin l, fine (c j)

theorem Schedule.cost_le (s : Schedule a l) (x : ℝ) :
    cost (code a l x) ≤ 2 * whites a l x := by
  refine le_trans (sum_le_sum (fun j _ => s.paid j x)) ?_
  rw [sum_add_distrib,two_mul]
  refine add_le_add ?_ ?_
  · rw [Fin.sum_univ_eq_sum_range (fun j => white (a j*x)) l]
    exact sum_le_sum_of_subset (range_mono (Nat.le_succ _))
  · rw [Fin.sum_univ_eq_sum_range (fun j => white (a (j+1)*x)) l]
    rw [whites,sum_range_succ']
    exact Nat.le_add_right _ _

def price (c : Fin 16) := (1/1024:ℝ)^fine c

def weight (c : Code l) := ∏ j : Fin l, price (c j)

lemma weight_nn (c : Code l) : 0 ≤ weight c :=
  prod_nonneg (fun _ _ => by unfold price; positivity)

lemma formula (c : Code l) : weight c = (1/2:ℝ)^(10*cost c) := by
  rw [cost,pow_mul]
  rw [weight]
  simp only [price,Finset.prod_pow_eq_pow_sum]
  norm_num

end

end Collatz.RealMarks
