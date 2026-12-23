module

public import Collatz.ShiftComparison.Tails

/-!
# Both terms in the square endpoint coefficient
-/

@[expose] public section

namespace Collatz.ShiftComparison

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition FixedPrefix Real
open Rates hiding gap
open HigherProfile hiding rescale
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

open Fluctuations

theorem even_square :
    Tendsto (fun t : ℕ =>
      Real.sqrt t * (time t * region 0 (raw 2 high t)) -
        D₂ * (rho 2 slope / (1-rho 2 slope)) * (Z slope ^ phase t / (1-Z slope)))
      atTop (𝓝 0) := by
  apply small_of_abs (joint_limit high)
  filter_upwards with t
  have he : region 0 (observed high t) = Real.sqrt t * (time t * region 0 (raw 2 high t)) := by
    change region 0 (fun z => Real.sqrt t ^ power high * (time t * raw 2 high t z)) = _
    rw [scaled_region,scaled_region,power,pow_one]
  rw [← he,← square_region]
  exact regional_gap (observed_sum _ _) (prediction_sum _ _) _

theorem second_square :
    Tendsto (fun t : ℕ => Real.sqrt t * (time t * endTwo 2 t) -
      (D' 2 + D₂ * (rho 2 slope / (1-rho 2 slope))) * (Z slope ^ phase t / (1-Z slope)))
      atTop (𝓝 0) := by
  have hh := (odd_endpoint (by decide : 0 < 2)).add even_square
  rw [add_zero] at hh
  apply hh.congr'
  filter_upwards [remains (zeros 2+1)] with t ht
  rw [exact_endpoint le_rfl (by omega : bar t+zeros 2+1 ≤ t),show 2%2=0 from rfl]
  ring

end

end Collatz.ShiftComparison
