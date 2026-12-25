module

public import Collatz.Watch.Price

/-!
# A first-piece moment from a power tail
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

def price (b C : ℝ) := C*exp (b/2) * (1/(1-exp (-(b/2))))

variable {p β b C : ℝ}

lemma price_pos (hb : 0 < b) (hC : 0 < C) : 0 < price b C := by
  have h : 0 < 1-exp (-(b/2)) := sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))
  unfold price
  positivity

theorem Decay.moment (h : Decay p β b C) (hp : Bias p) (hb : 0 < b) (hC : 0 < C) :
    InitialBound p β (b/4) (price b C) := by
  intro H D ht n hn u e k
  apply (E_mono hp (fun x => scale_sum hb β H k (grid u e x))).trans
  rw [E_sum]
  have hg := geometric (exp_pos _).le
    (exp_lt_one_iff.mpr (show -(b/2) < 0 by linarith)) (2*H+1)
  apply le_trans _ (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ C*exp (b/2)))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [E_mul,← charge_price]
  exact mul_le_mul_of_nonneg_left (h H n (by omega) u e k i) (exp_pos _).le

end

end Collatz.Watch
