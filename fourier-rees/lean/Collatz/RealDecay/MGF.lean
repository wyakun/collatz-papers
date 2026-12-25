module

public import Collatz.RealDecay.Error

/-!
# All possible atypical times on one shell
-/

@[expose] public section

namespace Collatz.RealDecay

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealWindow RealGrid
open Watch
open Exchange (grid)
open Precision (δ)

noncomputable section

variable {N t H n : ℕ} {p : ℝ}

def deviations (p : ℝ) (n H : ℕ) (x : Bits N) :=
  ∑ t ∈ range (cap*base n+1), shock p n (min t H) x

lemma deviations_nn (p : ℝ) (n H : ℕ) (x : Bits N) :
    0 ≤ deviations p n H x := sum_nonneg (fun _ _ => shock_nn _ _ _ _)

lemma large_error (x : Bits N) (ht : t ≤ cap*base n) (ht' : t < H)
    (h : ¬ |(ones x (2*t):ℝ)-2*p*t| ≤ width n) :
    1 ≤ deviations p n H x := by
  have he := single_le_sum (f:=fun j => shock p n (min j H) x) (fun _ _ => shock_nn _ _ _ _)
    (mem_range.mpr (Nat.lt_succ_of_le ht))
  rw [min_eq_left ht'.le] at he
  exact (shock_bad h).trans he

lemma deviations_mean (hp : Bias p) (hm : 2 ≤ base n) (hN : 6*H ≤ N) :
    E p (fun x : Bits N => deviations p n H x) ≤
      ((cap:ℝ)*base n+1)*(2*exp (4*cap - (v n:ℝ))) := by
  have hh (t : ℕ) (ht : t ∈ range (cap*base n+1)) :=
    shock_mean hp hm ((min_le_left t H).trans (Nat.le_of_lt_succ (mem_range.mp ht)))
      (by omega : 2*min t H ≤ N)
  unfold deviations
  rw [E_sum p _ (fun t x => shock p n (min t H) x)]
  have hs := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ,Nat.cast_mul] at hs
  exact hs

end

end Collatz.RealDecay
