module

public import Collatz.ShiftComparison.Layers

/-!
# The exact endpoint identity for the second shift
-/

@[expose] public section

namespace Collatz.ShiftComparison

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition FixedPrefix Real
open Rates hiding gap
open HigherProfile hiding rescale
open Collatz.Bridge (small_of_abs mul_bounded)

noncomputable section

variable {t d k : ℕ}

def region (j : ℕ) (f : ℕ × ℕ → ℝ) :=
  ∑' z : ℕ × ℕ, if 0 < z.1 ∧ j ≤ z.2 then f z else 0

lemma threshold_total (j : ℕ) (w : Bits t) :
    ∑ h ∈ range (t+1), (if j ≤ h then test (event high) h w else 0) = hitAt t j w := by
  have he (h : ℕ) : (if j ≤ h then test (event high) h w else 0) =
      test (fun u => bar t+j ≤ count u) h w := by
    simp only [test,event,high_iff]
    split_ifs <;> omega
  simp only [he]
  rw [test_total (P := fun u => bar t+j ≤ count u)
    (fun u hu => (high_iff _).mpr (by omega)) w,hitAt]
  split_ifs <;> rfl

theorem threshold_layer (d t k j : ℕ) :
    (∑ h ∈ range (t+1), if j ≤ h then raw d high t (k,h) else 0) =
      (firstBlock d t j k:ℝ)/2^t := by
  have he (h : ℕ) :
      (if j ≤ h then raw d high t (k,h) else 0) =
      (layer t k (fun m =>
        if j ≤ h then test (event high) h (wordAt d t m) else 0):ℝ) / 2^t := by
    by_cases hj : j ≤ h <;> simp [raw,layer,hj]
  simp only [he,← Finset.sum_div,← Nat.cast_sum,firstBlock,layer]
  rw [sum_comm]
  simp only [← Finset.ite_sum_zero,threshold_total]

lemma region_raw (d t j : ℕ) :
    region j (raw d high t) =
      ((∑ k ∈ range (t+1), if 0 < k then firstBlock d t j k else 0 : ℕ):ℝ) / 2^t := by
  rw [region,tsum_eq_sum (s := range (t+1) ×ˢ range (t+1)),sum_product,
    Nat.cast_sum,Finset.sum_div]
  · apply sum_congr rfl
    intro k _
    by_cases hk : 0 < k
    · simpa only [hk,true_and,ite_true] using threshold_layer d t k j
    simp [hk]
  intro z hz
  simp [raw_support d high t z hz]

/-- No valuation cutoff or asymptotic error is needed, including at the
singleton with parameter 2^t. The identity couples layers, not individual
parameters. -/
theorem exact_endpoint (hd : 2 ≤ d) (ht : bar t + zeros d + 1 ≤ t) :
    endTwo d t = oddMass high d t + region (d%2) (raw d high t) := by
  have hd' : 0 < d := by omega
  have ht' : 0 < t := by omega
  have he : ∑ k ∈ range (t+1), secondBlock d t k =
      tally high d t + ∑ k ∈ range (t+1), if 0 < k then firstBlock d t (d%2) k else 0 := by
    rw [sum_range_succ',sum_range_succ',odd_block hd' ht']
    simp only [Nat.succ_pos,ite_true,lt_self_iff_false,ite_false,add_zero]
    rw [add_comm]
    exact congrArg (tally high d t + ·)
      (sum_congr rfl fun k _ => layer_equal hd' ht (Nat.succ_pos k))
  rw [end_count hd ht',he,Nat.cast_add,add_div,oddMass,region_raw]

end

end Collatz.ShiftComparison
