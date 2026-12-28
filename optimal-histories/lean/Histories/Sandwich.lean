module

public import Histories.FreshMass
public import Histories.Limits

/-! Birth mass and the first moment at one and the same level. The coefficient 27 follows by using this sharper estimate. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma arrival_lower (hx : x ∈ labels (n+1)) :
    delta n x / (2*3^(n+1)) ≤ score (n+1) x := by
  obtain ⟨hw,hlt⟩ := mem_labels.mp hx
  have ho := odd_iter hw.1 (n+1)
  have h₁ := sub_pos.mpr (table_lt ho n)
  have h₂ := sub_pos.mpr (table_lt ho (n+1))
  rw [hw.score_eq,inc_eq ho,Nat.add_sub_cancel]
  refine le_trans ?_ (one_sub_inv_le_log_of_pos (div_pos h₁ h₂))
  rw [inv_div,one_sub_div h₁.ne',sub_sub_sub_cancel_left]
  apply div_le_div_of_nonneg_left (delta_pos hx).le h₁
  have hc : (U^[n+1] x:ℝ) < 2*3^(n+1) := by exact_mod_cast hlt
  exact (sub_le_self _ (table_nn _ _)).trans hc.le

lemma arrival_upper (hn : 0 < n) (hx : x ∈ fresh n) :
    score (n+1) x ≤ (liftCost n x * weight n x) / (2*3^(n+1)) := by
  have hl := ((fresh_iff hn).mp hx).1
  have hw := (mem_labels.mp hl).1
  have ho := odd_iter hw.1 (n+1)
  have h₁ := sub_pos.mpr (table_lt ho n)
  have h₂ := sub_pos.mpr (table_lt ho (n+1))
  have hj : (0:ℝ) < liftNo n x := by exact_mod_cast lift_pos hn hx
  have he : (parent n x:ℝ) + 2*3^n*liftNo n x = U^[n] x := by exact_mod_cast parent_eq n x
  have ht := table_lt (mem_rows.mp (parent_row hw.1 n)).2 n
  have hb : (2:ℝ)^lastGap n x * ((U^[n+1] x:ℝ)-table (n+1) (U^[n+1] x)) ≥
      (2*3^(n+1)) * liftNo n x := by
    have h : (2:ℝ)^lastGap n x * U^[n+1] x = 3*U^[n] x+1 := by exact_mod_cast last_eq n x
    rw [mul_sub,h,weight_eq hn hl,pow_succ]
    linarith only [he,ht]
  rw [hw.score_eq,inc_eq ho,Nat.add_sub_cancel]
  refine (log_le_sub_one_of_pos (div_pos h₁ h₂)).trans ?_
  rw [div_sub_one h₂.ne',sub_sub_sub_cancel_left,liftCost,ite_eq_left hx,weight]
  change delta n x / _ ≤ _
  rw [one_div,inv_mul_eq_div,div_div,mul_comm (liftNo n x:ℝ)]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [div_mul_eq_mul_div,div_le_iff₀ h₂]
  calc
    _ ≤ delta n x * _ := mul_le_mul_of_nonneg_left hb (delta_pos hl).le
    _ = _ := by ring


lemma mean_sum (n : ℕ) :
    meanJump (n+1) = (∑ x ∈ labels (n+1), delta n x) / 3^(n+1) := by
  rw [meanJump,reindex]
  rfl

theorem births_lower (hn : 0 < n) : meanJump (n+1) / 6 ≤ births n := by
  rw [births,mean_sum]
  refine le_trans ?_ (sum_le_sum fun _ hx => arrival_lower ((fresh_iff hn).mp hx).1)
  rw [← Finset.sum_div]
  field_simp
  linarith only [fresh_third hn]

theorem births_upper (hn : 0 < n) : births n ≤ 227/200 * meanJump (n+1) := by
  have hmap : ∀ x ∈ labels (n+1), parent n x ∈ active n := fun _ => parent_active hn
  have h : ∑ x ∈ fresh n, liftCost n x * weight n x ≤
      227/100 * ∑ x ∈ labels (n+1), delta n x := by
    rw [← labels_filter_fresh n,sum_filter,← sum_fiberwise_of_maps_to hmap,
      ← sum_fiberwise_of_maps_to hmap,mul_sum]
    apply sum_le_sum
    intro r _
    refine le_trans ?_ (weighted_bound hn r)
    apply sum_le_sum
    intro x _
    split
    · exact le_rfl
    rename_i hx
    rw [liftCost,ite_eq_right hx,zero_mul]
  rw [births,mean_sum]
  refine le_trans (sum_le_sum (fun _ hx => arrival_upper hn hx)) ?_
  rw [← Finset.sum_div]
  field_simp
  linarith only [h]

theorem sharp_budget (hn : 0 < n) : births n + 27 * size (n+1) < 27 * size n := by
  have h := size_step hn
  unfold ratio at h
  linarith only [h,births_upper hn,mean_bound (Nat.succ_pos n),size_pos hn]

def corrected (K : ℝ) (n : ℕ) := board n - log (4/3) + K*size n

theorem corrected_decreases {K : ℝ} (hK : 27 ≤ K) (hn : 0 < n) :
    corrected K (n+1) < corrected K n := by
  have hs := size_step hn
  have hd := mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr
    (hs.trans (mul_le_of_le_one_left (size_nn _) ratio_lt.le)))
  unfold corrected
  linarith only [hd,sharp_budget hn,board_step n]

open scoped Topology

theorem corrected_limit (K : ℝ) : Tendsto (corrected K) atTop (𝓝 excess) := by
  unfold corrected
  simpa [excess] using
    (board_limit.sub_const (log (4/3))).add (size_limit.const_mul K)

theorem excess_lt_corrected {K : ℝ} (hK : 27 ≤ K) (hn : 0 < n) :
    excess < corrected K n := by
  refine lt_of_le_of_lt (le_of_tendsto (corrected_limit K) ?_) (corrected_decreases hK hn)
  filter_upwards [eventually_ge_atTop (n+1)] with m hm
  induction m,hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (corrected_decreases hK (by omega : 0 < m)).le.trans ih

end
end Collatz.Histories
