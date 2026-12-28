module

public import Weights.Positive
public import Weights.Jumps

/-! The three regimes and the positive limit of the normalized partition sum. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
variable {s : ℝ}

lemma center_bias : biasOf critical = Rates.slope := by
  rw [biasOf,crit_price,sub_sub_cancel]

lemma right_bias (hs : critical < s) : Rates.slope < biasOf s := by
  rw [← center_bias,biasOf,biasOf,sub_lt_sub_iff_left,price,price,exp_lt_exp]
  exact mul_lt_mul_of_pos_right (neg_lt_neg hs) log2pos

lemma at_transition (hs : 0 < s) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {u l C : ℝ}
    (hu : 0 < u) (hl : 0 < l) (hC : 0 < C)
    (lo : ∀ᶠ n in atTop, l * f n ≤ survive (biasOf s) u n)
    (hi : ∀ᶠ n in atTop, survive (biasOf s) 0 n ≤ C * f n) :
    Law s (fun n => f n / normAt s n) := by
  apply law_of_estimates hs (fun n => div_nonneg (hf n) (norm_pos hs n).le) hu
  · refine ⟨l,hl,?_⟩
    filter_upwards [lo,eventually_gt_atTop 0] with n hn hp
    rwa [← mul_div_assoc,div_le_iff₀ (norm_pos hs n),mul_comm (Z _ _ _),← survive_Z _ hp hu.le]
  refine ⟨C,hC,?_⟩
  filter_upwards [hi,eventually_gt_atTop 0] with n hn hp
  rwa [← mul_div_assoc,le_div_iff₀ (norm_pos hs n),mul_comm (Z _ _ _),← survive_Z _ hp le_rfl]

theorem critical_law : Law critical (fun n => (rt n)⁻¹ / normAt critical n) := by
  obtain ⟨u,l,hu,hl,lo⟩ := center_lower
  obtain ⟨C,hC,hi⟩ := center_upper
  apply at_transition (by linarith [one_lt_critical]) (fun n => inv_nonneg.mpr (rt_pos n).le) hu hl hC
  · rwa [center_bias]
  rw [center_bias]
  exact (eventually_gt_atTop 0).mono fun n hn => hi n hn 0 le_rfl

theorem right_law (hs : critical < s) : Law s (fun n => 1 / normAt s n) := by
  have hp : 0 < s := by linarith [one_lt_critical]
  obtain ⟨t,h⟩ := ascending (chosen_bias hp) (right_bias hs)
  obtain ⟨u,l,hu,hl,he⟩ := h.paid
  apply at_transition hp (f := fun _ => 1) (fun _ => zero_le_one) hu hl zero_lt_one
  · simpa only [mul_one] using he
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa using survive_le h.bias hn (le_refl (0:ℝ))

theorem right_limit (hs : critical < s) :
    ∃ l : ℝ, 0 < l ∧ Tendsto (fun n => normAt s n * Z s 0 n) atTop (𝓝 l) := by
  have hq := chosen_bias (show 0 < s by linarith [one_lt_critical])
  obtain ⟨t,h⟩ := ascending hq (right_bias hs)
  obtain ⟨u,l,hu,hl,he⟩ := h.paid
  have ht := survive_tends hq (le_refl (0:ℝ))
  refine ⟨_,hl.trans_le (ge_of_tendsto ht ?_),ht.congr' ?_⟩
  · filter_upwards [he,eventually_gt_atTop 0] with n he' hn
    exact he'.trans (survive_mono hq hn le_rfl le_rfl hu.le)
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact survive_Z s hn le_rfl

def model (s : ℝ) : ℕ → ℝ := fun n => if s < critical then orderAt s n else
  if s = critical then (rt n)⁻¹ / normAt critical n else 1 / normAt s n

theorem partition (cert : Grid.Certificate) : ∃ ε : ℝ, 0 < ε ∧ ε < theta ∧
    ∀ s : ℝ, theta-ε ≤ s → Law s (model s) := by
  obtain ⟨ε,he,hθ,h⟩ := left_law cert
  refine ⟨ε,he,hθ,fun s hs => ?_⟩
  unfold model
  rcases lt_trichotomy s critical with hl | rfl | hr
  · simpa only [hl,ite_true] using h s hs hl
  · simpa only [lt_self_iff_false,ite_false,ite_true] using critical_law
  simpa only [not_lt.mpr hr.le,hr.ne',ite_false] using right_law hr

end
end Collatz.Weights
