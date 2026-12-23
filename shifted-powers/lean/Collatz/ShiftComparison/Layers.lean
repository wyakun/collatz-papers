module

public import Collatz.ShiftComparison.Prefix

/-!
# Pairing every valuation, including the left endpoint of the block
-/

@[expose] public section

namespace Collatz.ShiftComparison

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition FixedPrefix Real
open Rates hiding gap
open HigherProfile hiding rescale
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {d k t : ℕ}

def firstBlock (d t j k : ℕ) := layer t k (fun m => hitAt t j (wordAt d t m))

def secondBlock (d t k : ℕ) := layer t k (fun m => hitAt t 0 (Second.wordAt d t m))

lemma tail_size (t : ℕ) : count (Second.tail t) = t-1 := by
  suffices ∀ i, i ≤ t → ones (Second.tail t) i = i-1 from this t le_rfl
  intro i hi
  induction i with
  | zero => simp
  | succ i ih =>
    rw [ones_succ _ hi,ih (by omega)]
    by_cases hp : 0 < i
    · simp only [Second.tail,decide_eq_true hp,Bool.toNat_true]
      omega
    simp [Second.tail,show i=0 by omega]

theorem layer_equal (hd : 0 < d) (ht : bar t + zeros d + 1 ≤ t) (hk : 0 < k) :
    secondBlock d t k = firstBlock d t (d%2) k := by
  rcases lt_trichotomy k t with h|h|h
  · rw [secondBlock,firstBlock,layer_exact h,layer_exact h,
      Second.shell_sum hd h (hitAt t 0),shell_sum hd h (hitAt t (d%2))]
    simp only [Second.contribution,contribution,same_test hd ht hk]
  · subst k
    have hc : t ≤ d*t := Nat.le_mul_of_pos_left _ hd
    have hs : Second.wordAt d t (2^t) = Second.tail t := by
      simpa only [mul_zero,add_zero] using Second.pure_word hd le_rfl hc 0
    have hf : wordAt d t (2^t) = allOdd t := by
      simpa only [mul_zero,add_zero] using pure_word le_rfl hc 0
    simp only [secondBlock,firstBlock,layer_formula,lt_self_iff_false,ite_false,ite_true,hs,hf,
      hitAt,tail_size,show count (allOdd t) = t from ones_allOdd le_rfl]
    split_ifs <;> omega
  simp [secondBlock,firstBlock,layer_formula,not_lt.mpr h.le,h.ne]

lemma odd_block (hd : 0 < d) (ht : 0 < t) :
    secondBlock d t 0 = tally high d t := by
  rw [secondBlock,layer_exact ht,Second.shell_sum hd ht (hitAt t 0),tally]
  apply congrArg (Second.contribution d 0 t)
  funext w
  simp only [hitAt,event,high_iff,Nat.add_zero]

lemma end_count (hd : 2 ≤ d) (ht : 0 < t) :
    endTwo d t = ((∑ k ∈ range (t+1), secondBlock d t k : ℕ):ℝ) / 2^t := by
  simp only [secondBlock,layer_total,endTwo,card_filter]
  congr 2
  apply sum_congr rfl
  intro m hm
  simp only [Second.actual_endpoint hd ht (mem_Ico.mp hm).1,high_iff,hitAt,Nat.add_zero]

end

end Collatz.ShiftComparison
