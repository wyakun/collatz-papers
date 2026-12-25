module

public import Collatz.BinaryExit.Phase

/-!
# Counting hits at a common future word
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {n u e t K z : ℕ} {X k : ℤ}

def after (y : Bits n) (j : ℕ) := ones y (2*j)

lemma after_le (y : Bits n) {j : ℕ} (hj : j ≤ K) : after y j ≤ 2*K := by
  by_cases h : 2*j ≤ n
  · exact (ones_le y h).trans (by omega)
  rw [after,ones_last _ (by omega)]
  exact (count_le _).trans (by omega)

lemma after_modulus (x : Bits (2*(t+1))) (y : Bits n) (j : ℕ) :
    (grid u e (Fin.append x y)).A (t+1+j) = 3^(u-(count x+after y j)) := by
  simp only [grid,Grid.ofPowers,Exchange.height,mul_add 2 (t+1) j,ones_after,after]

lemma hit_count {g : Grid} {f : ℕ → Prop} [DecidablePred f] {r : ℕ}
    (h : ∀ j ≤ K, f j → White g k (r+j)) :
    (∑ j ∈ range (K+1), if f j then 1 else 0) ≤ seen g k (r+(K+1)) := by
  unfold seen
  conv_rhs => rw [sum_range_add]
  apply le_trans _ (Nat.le_add_left _ _)
  apply sum_le_sum
  intro j hj
  split
  · rename_i hj'
    rw [show RunCost.whiteAt g δ k (r+j) = true from
      h j (Nat.le_of_lt_succ (mem_range.mp hj)) hj']
    exact le_rfl
  exact Nat.zero_le _

theorem hits_bound {x : Bits (2*(t+1))} (y : Bits n)
    (hx : (grid u e (Fin.append x y)).num k 0 = 4^t * X) (hx' : X ≠ 0)
    (hz : (4:ℤ)^(K+1) ∣ X + 3^u*(z:ℤ))
    (h : Tiny X u K (count x)) :
    Digits.hits δ z (after y) (K+1) (count x) ≤
      seen (grid u e (Fin.append x y)) k (t+1+(K+1)) := by
  apply hit_count
  intro j hj
  exact white_of_hit (fun _ => gain _ _ _ _) hx hx' hz hj
    (after_modulus x y j) (after_le y hj) h

end

end Collatz.BinaryExit
