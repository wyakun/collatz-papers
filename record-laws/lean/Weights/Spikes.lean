module

public import Weights.Gauge
public import Weights.Dimension

/-! The gain and drawdown moment pays for all record prefixes outside the narrow region. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 Histories MeasureTheory
open scoped ENNReal

def spike (n x : ℕ) :=
  width/8 * third (bitLog (dur n x+1)) ≤ |distance n (dur n x)|

def expensive (n : ℕ) := (labels n).filter (spike n)
def spikesOften := {y : Two | ∀ N : ℕ, ∃ n ≥ N, ∃ x ∈ expensive n,
  y ∈ patch (bits x (dur n x+1))}

variable {n x : ℕ} {e t a : ℝ}

def smallA (e t : ℝ) := min e t * log 3 * (width/8)

lemma spike_payment (he : 0 < e) (ht : 0 < t) (ha : a ≤ smallA e t) (hn : 0 < n)
    (hx : x ∈ expensive n) :
    price theta ^ (dur n x+1) * exp (a * third (bitLog (dur n x+1))) ≤
      price theta ^ dur n x * exp (e*draw n x+t*max (logGain n x) 0) := by
  obtain ⟨hl,hs⟩ := mem_filter.mp hx
  have hd := draw_both hn hl
  apply mul_le_mul (pow_le_pow_of_le_one (price_pos _).le
    (price_lt theta_pos).le (Nat.le_succ _)) _ (exp_pos _).le (price_nn _ _)
  apply exp_le_exp.mpr
  have hq : a * third (bitLog (dur n x+1)) ≤ min e t * |logGain n x| := by
    rw [logGain,abs_mul,abs_of_pos log3pos,← mul_assoc]
    apply (mul_le_mul_of_nonneg_right ha (third_nn (bitLog_nn _))).trans
    rw [smallA,mul_assoc _ (width/8)]
    exact mul_le_mul_of_nonneg_left hs (mul_nonneg (le_min he.le ht.le) log3pos.le)
  apply hq.trans
  rcases le_total 0 (logGain n x) with hp|hp
  · rw [abs_of_nonneg hp,max_eq_left hp]
    exact le_add_of_nonneg_of_le (mul_nonneg he.le hd.1)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hp)
  rw [abs_of_nonpos hp,max_eq_right hp,mul_zero,add_zero]
  exact mul_le_mul (min_le_left _ _) hd.2 (neg_nonneg.mpr hp) he.le

theorem spike_null (cert : Grid.Certificate) : ∃ A : ℝ, 0 < A ∧
    ∀ a ≤ A, Measure.mkMetric (little a) spikesOften = 0 := by
  obtain ⟨e,he,h⟩ := critical_moment cert
  have ht := half_pos p_bias.1
  obtain ⟨C,_,hb⟩ := h (p/2) ht.le (half_lt_self p_bias.1)
  have h₃ := log3pos
  have hw := width_pos
  refine ⟨smallA e (p/2),by unfold smallA; positivity,fun a ha => ?_⟩
  apply null_patches (α := fun _ => ℕ) (little a) _ (Bridge.decay_sum.mul_left C)
    expensive (fun n x => dur n x+1) (fun n x => bits x (dur n x+1))
  · filter_upwards [eventually_gt_atTop 0] with n hn x hx
    have hl := (mem_filter.mp hx).1
    rw [← selected_zero] at hl
    exact Nat.le_succ_of_le (selected_dur hn hl).1
  · filter_upwards [eventually_ge_atTop 30] with n hn
    simp_rw [little_at]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (price_nn _ _) (exp_pos _).le)]
    apply ENNReal.ofReal_le_ofReal
    apply le_trans _ (hb _ hn)
    apply (sum_le_sum (s := expensive n) fun i hi => spike_payment he ht ha (by omega) hi).trans
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ =>
      mul_nonneg (price_nn _ _) (exp_pos _).le
  exact fun _ hx => hx

end
end Collatz.Weights
