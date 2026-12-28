module

public import Weights.Series

/-! Divergence below the entropy exponent follows already from the fixed band. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates Histories
open B2 (theta)
open Bridge (decay decay_pos)
variable {s : ℝ} {n : ℕ}

theorem new_band (hs : 0 < s) : ∃ l : ℝ, 0 < l ∧ ∀ᶠ n in atTop,
    l * orderAt s n ≤ admitted s n := by
  obtain ⟨D,u,b,_,hu,hb,h⟩ := band_exists
  obtain ⟨l,hl,H⟩ := band_lower h hu hb hs
  have hp := price_pos s
  refine ⟨((u/2)^s * price s / (1+price s))*l,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop 2] with n hh hn
  cases n with
  | zero => omega
  | succ n =>
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans (admitted_lower (by omega) hs hu)

lemma order_diverges (hs : s < theta) : Tendsto (orderAt s) atTop atTop := by
  let a := (theta-s)*log 3/2
  have ha := div_pos (mul_pos (sub_pos.mpr hs) log3pos) (by norm_num : (0:ℝ)<2)
  change 0 < a at ha
  obtain ⟨B,hB,H⟩ := geometric_absorb ha
  have ht : Tendsto (fun n : ℕ => exp (a*n) / B) atTop atTop :=
    (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop ha)).atTop_div_const hB
  apply tendsto_atTop_mono' atTop _ ht
  filter_upwards with n
  have hp := rt_pos n
  have h := H n
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h
  rw [orderAt,scaleAt,Bridge.decay,← div_eq_mul_one_div,div_le_div_iff₀ hB (by positivity),
    show (theta-s)*log 3*n = a*n+a*n by unfold a; ring,exp_add]
  linarith only [mul_le_mul_of_nonneg_left h (exp_pos (a*n)).le]

lemma admitted_diverges (hs : 0 < s) (ht : s < theta) : Tendsto (admitted s) atTop atTop := by
  obtain ⟨l,hl,h⟩ := new_band hs
  exact tendsto_atTop_mono' atTop h ((order_diverges ht).const_mul_atTop hl)

lemma top_entry (s : ℝ) (n : ℕ) :
    ∑ x ∈ fresh n, topLabel s x = admitted s (n+1) := by
  rw [admitted,Nat.add_sub_cancel]
  exact sum_congr rfl fun x hx => by rw [topLabel,peak_at hx]

theorem diverging_mass (hs : 0 < s) (ht : s < theta) :
    Tendsto (fun n => ∑' x, mass n x ^ s) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ (admitted_diverges hs ht)
  filter_upwards [eventually_ge_atTop 1] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  rw [tsum_eq_sum (s := labels (m+1)) fun x hx => by rw [mass_out hx,zero_rpow hs.ne']]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show fresh m ⊆ labels (m+1) from sdiff_subset) (f := fun x => mass (m+1) x ^ s) (fun _ _ _ => rpow_nonneg (mass_nn _ _) _))
  rw [admitted,Nat.succ_sub_one]
  exact sum_le_sum fun x hx => by rw [mass_eq (Finset.mem_sdiff.mp hx).1]

theorem top_diverges (hs : 0 < s) (ht : s < theta) : ¬Summable (topLabel s) := by
  intro h
  obtain ⟨n,hn,hu⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((admitted_diverges hs ht).eventually (eventually_gt_atTop (∑' x, topLabel s x)))).exists
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  apply hu.not_ge
  rw [← top_entry]
  exact h.sum_le_tsum _ fun _ _ => top_nn _ _

theorem series_threshold (cert : Grid.Certificate) (hs : 0 < s) :
    (Summable (invLabel s) ↔ theta ≤ s) ∧ (Summable (topLabel s) ↔ theta ≤ s) := by
  have ht : Summable (topLabel s) → theta ≤ s :=
    fun h => le_of_not_gt fun e => top_diverges hs e h
  exact ⟨⟨fun h => ht (Summable.of_nonneg_of_le (top_nn s) (top_le hs) h),inv_sum cert⟩,
    ⟨ht,top_sum cert⟩⟩

lemma entry_disjoint (k : ℕ) (s : Finset ℕ) :
    (s : Set ℕ).PairwiseDisjoint (fun j => fresh (k+j)) := by
  intro i _ j _ hij
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have := (fresh_arrival hx).symm.trans (fresh_arrival hy)
  omega

lemma tail_lower (cert : Grid.Certificate) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ Y : ℝ, Y ≤ 3^(N+1) →
      c*(rt N)⁻¹ ≤ seriesTail (topLabel theta) Y := by
  obtain ⟨l,hl,h⟩ := new_band theta_pos
  obtain ⟨M,hM⟩ := eventually_atTop.1 h
  refine ⟨l/8,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop M] with N hn
  intro Y hY
  let k := 2*(N+1)
  let t := (range (N+1)).biUnion fun j => fresh (k+j)
  have hs := tail_summable (top_sum cert le_rfl) (top_nn _) Y
  apply le_trans _ (hs.sum_le_tsum t (fun _ _ => ite_nonneg (top_nn _ _) le_rfl))
  have hx : ∀ x ∈ t, Y < x := by
    intro x ht
    obtain ⟨j,_,hh⟩ := mem_biUnion.mp ht
    have he : 3^(N+1) < x := lower_clock (n := k+j+1) (by simpa using hh)
      (by unfold k; omega) (by omega)
    exact hY.trans_lt (by exact_mod_cast he)
  rw [sum_congr (s₂ := t) rfl (g := topLabel theta) (fun x ht => ite_eq_left (hx x ht))]
  unfold t
  rw [sum_biUnion (entry_disjoint k _)]
  have hp := rt_pos N
  have he : l/8*(rt N)⁻¹ = ∑ _j ∈ range (N+1), l * (1/(2*rt N)^3) := by
    rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_succ,← rt_sq]
    field_simp
    norm_num
  rw [he]
  apply sum_le_sum
  intro j hj
  have hu := mem_range.mp hj
  rw [top_entry]
  apply le_trans _ (hM (k+j+1) (by unfold k; omega))
  rw [order_theta,Bridge.decay]
  exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pow_pos (rt_pos _) _)
    (pow_le_pow_left₀ (rt_pos _).le (rt_ratio (by unfold k; omega)) 3)) hl.le

end
end Collatz.Weights
