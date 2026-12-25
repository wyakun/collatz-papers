module

public import Collatz.Opportunities.Spaced

/-!
# Charging all starts by convexity of the exponential
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

variable {p : ℝ} {d n : ℕ} {f : Score d}

lemma exp_tangent (x y : ℝ) : exp x * (y-x+1) ≤ exp y := by
  calc
    _ ≤ exp x * exp (y-x) := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
    _ = _ := by rw [← Real.exp_add,show x+(y-x) = y by ring]

lemma exp_mean (hd : 0 < d) (a : ℕ → ℝ) :
    (d:ℝ) * exp ((∑ r ∈ range d, a r) / d) ≤ ∑ r ∈ range d, exp (a r) := by
  set x := (∑ r ∈ range d, a r) / (d:ℝ)
  have hx : ∑ r ∈ range d, a r = (d:ℝ)*x :=
    (mul_div_cancel₀ _ (by positivity : (d:ℝ) ≠ 0)).symm
  have hh := sum_le_sum (s := range d) (fun r _ => exp_tangent x (a r))
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,
    card_range,nsmul_eq_mul,nsmul_eq_mul,hx,sub_self,zero_add,mul_one,mul_comm] at hh
  exact hh

/-- Every window is charged, including the starts outside any one
matching. Conditioning is postponed until after this estimate. -/
theorem Local.windows (hf : Local p f) (hp : Bias p) (hd : 0 < d)
    (s : ℕ) (T : Finset ℕ) (hT : ∀ t ∈ T, t+d ≤ n) :
    pair p (fun w z : Bits n => exp ((∑ t ∈ T, look f s t w z) / d)) ≤ 1 := by
  let C (r : ℕ) := T.filter (fun t => t%d = r)
  let b (r : ℕ) (w z : Bits n) := exp (∑ t ∈ C r, look f s t w z)
  have h (w z : Bits n) :
      (d:ℝ) * exp ((∑ t ∈ T, look f s t w z) / d) ≤ ∑ r ∈ range d, b r w z := by
    have he := exp_mean hd (fun r => ∑ t ∈ C r, look f s t w z)
    have hh := sum_fiberwise_of_maps_to (s := T) (t := range d) (g := fun t => t%d)
      (fun t _ => mem_range.mpr (Nat.mod_lt _ hd)) (fun t => look f s t w z)
    unfold C at he
    rw [hh] at he
    exact he
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℝ) by positivity)
  rw [← pair_mul]
  apply (pair_mono hp h).trans
  rw [pair_sum]
  have hu (r : ℕ) : pair p (b r) ≤ 1 :=
    hf.class_bound hp s r (C r) (fun t ht =>
      ⟨hT t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩)
  exact (sum_le_sum (s := range d) fun r _ => hu r).trans_eq (by simp)

end

end Collatz.Opportunities
