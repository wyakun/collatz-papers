module

public import Collatz.BinaryExit.Future

/-!
# A uniform envelope for the real term
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {u e t i n : ℕ} {X k : ℤ}

def Limited (X : ℤ) (u i q : ℕ) : Prop :=
  |X| * 3^q ≤ 3^u * 3^(2*(i+1))

lemma origin (u e : ℕ) (k : ℤ) (x : Bits n) :
    (grid u e x).num k 0 = numerator (3^u) (2^e) k := by
  simp [grid,Grid.num,Grid.ofPowers,Exchange.height,depth]

lemma initial_size (hx : numerator (3^u) (2^e) k = 4^t*X) : |X| ≤ 3^u := by
  have hb := centered_bounds (by positivity : (0:ℤ) < 3^u) (k * Int.gcdB (3^u) (2^e))
  change -(3:ℤ)^u < 2*numerator (3^u) (2^e) k ∧ 2*numerator (3^u) (2^e) k ≤ 3^u at hb
  rw [hx] at hb
  have h : |4^t*X| ≤ 3^u := abs_le.mpr ⟨by omega,by omega⟩
  rw [abs_mul,abs_of_pos (by positivity : (0:ℤ) < 4^t)] at h
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans h

theorem limited (x : Bits n) (ht : 2*(t+1) ≤ n)
    (hi : Nat.log 2 (t+2) = i) (hv : ∀ j ≤ t, Visible (grid u e x) k j)
    (hx : (grid u e x).num k 0 = 4^t*X) (hx' : X ≠ 0) :
    Limited X u i (ones x (2*(t+1))) := by
  have hi' : 1 ≤ i := by
    rw [← hi]
    exact Nat.le_log_of_pow_le (by decide) (by simp)
  unfold Limited
  by_cases hit : i ≤ t
  · obtain ⟨j,hj,he,hs,hh⟩ := earlier x hi hi' hv hx hx' hit
    have he' : ones x (2*(t+1)) ≤ ones x (2*j) + 2*(i+1) := by
      have := letters_bound x (s:=2*j) (by omega) ht
      omega
    calc
      _ ≤ 3^(u-ones x (2*j)) * 3^(ones x (2*j)+2*(i+1)) :=
        mul_le_mul hh (pow_le_pow_right₀ (by norm_num) he') (by positivity) (by positivity)
      _ = _ := by rw [← pow_add,← pow_add,← Nat.add_assoc,Nat.sub_add_cancel hs.le]
  rw [origin] at hx
  exact mul_le_mul (initial_size hx)
    (pow_le_pow_right₀ (by norm_num) ((ones_le x ht).trans (by omega)))
    (by positivity) (by positivity)

end

end Collatz.BinaryExit
