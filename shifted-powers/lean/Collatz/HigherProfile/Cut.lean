module

public import Collatz.HigherProfile.Input

/-!
# Removing all omitted valuations including the last singleton
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers Rates SquareProfile SquareProfile.Condition Fluctuations Real

noncomputable section

variable {t k d : ℕ}

lemma one_layer (hd : 0 < d) (c : Condition) (ht : 0 < t) (hk : k < cutoff d t) :
    (∑ h ∈ range (t+1), raw d c t (k,h)) = part d k t (event c) := by
  simp only [raw_part hd c _ hk,part_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  let y := pattern d k t w
  by_cases he : event c y
  · have hn := count_le y
    have hh := (high_iff _).mp (event_high c ht y he)
    have hf := show event c (pattern d k t w) from he
    rw [sum_eq_single_of_mem (count y-bar t) (mem_range.mpr (by omega))]
    · simp [hf,y,Nat.add_sub_of_le hh]
    intro h _ hh'
    have hi : count y ≠ bar t+h := by omega
    simp [show count (pattern d k t w) ≠ bar t+h from hi]
  simp [show ¬event c (pattern d k t w) from he]

theorem kept_total (hd : 0 < d) (c : Condition) (ht : 0 < t) (hb : bar t ≤ t) :
    total (kept d c t) = ∑ k ∈ range (stop d t), part d k t (event c) := by
  have fr (z : ℕ × ℕ) (hz : z ∉ range (stop d t) ×ˢ range (t+1)) :
      kept d c t z = 0 := by
    simp only [mem_product,mem_range] at hz
    unfold kept
    split
    · apply raw_support
      simp only [mem_product,mem_range]
      omega
    rfl
  rw [total,tsum_eq_sum fr,sum_product]
  refine sum_congr rfl (fun k hk => ?_)
  have h := mem_range.mp hk
  simp only [kept,h,ite_true]
  exact one_layer hd c ht (h.trans_le (stop_le hd hb))

theorem truncation (hd : 0 < d) (c : Condition) (ht : 0 < t) (hb : bar t ≤ t) :
    gap (raw d c t) (kept d c t) ≤ 1/2^stop d t := by
  rw [SquareProfile.gap]
  simp only [abs_of_nonneg (sub_nonneg.mpr (kept_bounds _ _ _ _).2)]
  rw [(raw_sum d c t).tsum_sub (kept_sum d c t)]
  change total _ - total _ ≤ _
  rw [raw_total _ _ ht,kept_total hd c ht hb,sub_le_iff_le_add']
  exact (truncated hd (stop_le hd hb) (event c)).2

end

end Collatz.HigherProfile
