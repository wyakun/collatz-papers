module

public import Collatz.ShiftComparison.Limits

/-!
# Conditional survival for every degree above two
-/

@[expose] public section

namespace Collatz.ShiftComparison

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition FixedPrefix Real
open Rates hiding gap
open HigherProfile hiding rescale
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {d : ℕ}

lemma positive_transfer {f g G : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (he : Tendsto (fun t => f t / g t) atTop (𝓝 c)) (hg : SameOrder g G) :
    SameOrder f G := by
  obtain ⟨a,b,ha,hb,h⟩ := hg
  refine ⟨c/2*a,2*c*b,by positivity,by positivity,?_⟩
  filter_upwards [h,he.eventually (Ioo_mem_nhds (half_lt_self hc)
    (show c < 2*c by linarith))] with t ht hu
  obtain ⟨hp,hl,hr⟩ := ht
  have h₀ := (mul_pos ha hp).trans_le hl
  obtain ⟨hl',hr'⟩ := hu
  rw [mul_assoc (c/2),mul_assoc (2*c)]
  exact ⟨hp,(mul_le_mul_of_nonneg_left hl (by positivity)).trans ((le_div_iff₀ h₀).mp hl'.le),
    ((div_le_iff₀ h₀).mp hr'.le).trans (mul_le_mul_of_nonneg_left hr (by positivity))⟩

theorem survival_order (hd : 2 ≤ d) :
    SameOrder (surviveTwo d) (fun t => exp (-(t:ℝ)*rate 2) / ((t:ℝ)*√(t:ℝ))) :=
  positive_transfer (div_pos (survivor_pos d) (mul_pos D₂_pos A₂_pos))
    (survival_ratio hd) square_survival

theorem endpoint_order (hd : 3 ≤ d) :
    SameOrder (endTwo d) (fun t => exp (-(t:ℝ)*rate d)) :=
  positive_transfer (pow_pos (tilt_qd hd).odds.1 _) (higher_ratio hd) (higher_endpoint hd)

theorem conditional_order (hd : 3 ≤ d) :
    SameOrder (fun t => surviveTwo d t / endTwo d t)
      (fun t => exp (-(t:ℝ)*(rate 2-rate d)) / ((t:ℝ)*√(t:ℝ))) := by
  apply ((survival_order (by omega : 2 ≤ d)).div (endpoint_order hd)).congr
  filter_upwards with t
  rw [mul_sub,exp_sub]
  ring

end

end Collatz.ShiftComparison
