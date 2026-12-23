module

public import Collatz.HigherProfile.Marginal

/-!
# Concentration of the conditional run length divided by time
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {d t k : ℕ} {q ε : ℝ}

lemma tail_iff (hq : Bias q) (hd : 0 < d) (ht : 0 < t) :
    outside q d (fun i => ε*√i/spread q) t k ↔
      ε < |((d*k:ℕ):ℝ)/t-center q| := by
  have hs := spread_pos hq
  have hp : 0 < (t:ℝ) := by positivity
  rw [outside,standard hd,node,abs_div,abs_of_pos (by positivity : 0 < spread q*√t),
    div_lt_div_iff₀ hs (by positivity),
    div_sub' hp.ne',abs_div,abs_of_pos hp,lt_div_iff₀ hp]
  rw [show ε*√t*(spread q*√t) = ε*t*spread q by
    rw [show ε*√t*(spread q*√t) = ε*(√t)^2*spread q by ring,
      sq_sqrt hp.le],mul_lt_mul_iff_left₀ hs,mul_comm (t:ℝ) (center q)]

/-- The conditional proportion of exceptional parameters tends to zero. -/
theorem concentration (hd : 3 ≤ d) (c : Condition) (he : 0 < ε) :
    Tendsto (fun t : ℕ => ∑' k : ℕ, if ε < |((d*k:ℕ):ℝ)/t-center (qd d)|
      then first (law d c t) k else 0) atTop (𝓝 0) := by
  have hq := (tilt_qd hd).bias
  have hd' : 0 < d := by omega
  let r := fun t : ℕ => ε*√t/spread (qd d)
  have hr : Tendsto r atTop atTop :=
    (sqrt_grows.const_mul_atTop he).atTop_div_const (spread_pos hq)
  have ht := tail_transfer (Eventually.of_forall (fun t => first_sum (law_sum d c t)))
    (grid_active hd) ((eventually_gt_atTop 0).mono fun _ h => first_nn d c h)
    (Eventually.of_forall fun t => grid_nn hq d t) (valuation_grid hd c)
    (outside (qd d) d r) (grid_tail hq (qd_lt_slope hd) hd' hr)
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t hp
  apply tsum_congr
  intro k
  simp only [r,tail_iff hq hd' hp]

end

end Collatz.HigherProfile
