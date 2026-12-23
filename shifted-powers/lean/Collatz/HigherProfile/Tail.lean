module

public import Collatz.HigherProfile.Scale

/-!
# The kept cells and a uniform sum at every endpoint excess
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap

noncomputable section

variable {d t k : ℕ}

theorem flat_cell (hd : 3 ≤ d) (c : Condition) (ht : bar t+zeros d ≤ t)
    (hk : k < stop d t) (h : ℕ) :
    raw d c t (k,h) = scale (qd d) t * cost d (qd d) * Z (qd d) ^ h *
      mass (qd d) d k t h (event c) := by
  have hd' : 0 < d := by omega
  have hf := (fitted hd' ht hk).1
  have hb : bar t ≤ t := by omega
  have hq := tilt_qd hd
  rw [raw_part hd' c h (hk.trans_le (stop_le hd' hb)),part_sum,mass,prob_sum,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [count_pattern hf]
  by_cases hc : d*k+count w = bar t+h
  · simp only [hc,and_true,Slice,true_and,tilted_word hq hf w hc,flat_higher hd,
      one_pow,mul_one,mul_ite,mul_zero]
  simp [hc,Slice]

def multiplier (d t h : ℕ) := cost d (qd d) * Z (qd d) ^ h * cyclic (qd d) t

lemma multiplier_bounds (hd : 3 ≤ d) (t h : ℕ) :
    0 ≤ multiplier d t h ∧ multiplier d t h ≤ cost d (qd d) * Z (qd d) ^ h := by
  have hq := tilt_qd hd
  have hp := mul_pos (cost_pos hq d) (pow_pos hq.odds.1 h)
  have hc := cyclic_bounds hq t
  exact ⟨(mul_pos hp (hq.odds.1.trans_le hc.1)).le,mul_le_of_le_one_right hp.le hc.2⟩

theorem working_cell (hd : 3 ≤ d) (c : Condition) (ht : bar t+zeros d ≤ t)
    (k h : ℕ) :
    working d c t (k,h) = multiplier d t h * Reversal.slice (qd d) c d t h k := by
  simp only [working,kept,Reversal.slice]
  split
  · rename_i hk
    rw [flat_cell hd _ ht hk,multiplier,← exact_scale (tilt_qd hd) (J_higher hd)]
    ring
  simp

lemma slice_sum (q : ℝ) (c : Condition) (d t h : ℕ) :
    Summable (Reversal.slice q c d t h) := by
  apply summable_of_ne_finset_zero (s := range (stop d t))
  intro k hk
  simp [Reversal.slice,mt mem_range.mpr hk]

lemma slice_nn (hd : 3 ≤ d) (c : Condition) (t h k : ℕ) :
    0 ≤ Reversal.slice (qd d) c d t h k := by
  unfold Reversal.slice
  split
  · exact mass_nonneg (tilt_qd hd) _ _ _ _ _
  exact le_rfl

theorem slice_total (hd : 3 ≤ d) (c : Condition) (ht : bar t+zeros d ≤ t) (h : ℕ) :
    ∑' k, Reversal.slice (qd d) c d t h k ≤ 1/(1-qd d) := by
  rw [tsum_eq_sum (s := range (stop d t))
    (fun k hk => by simp [Reversal.slice,mt mem_range.mpr hk])]
  apply le_trans _ (layers_hit (tilt_qd hd) (by omega) ht (event c) h)
  exact le_of_eq (sum_congr rfl fun k hk => by simp [Reversal.slice,mem_range.mp hk])

end

end Collatz.HigherProfile
