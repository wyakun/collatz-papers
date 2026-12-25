module

public import Collatz.Opportunities.Penalty

/-!
# Uniform local contraction for all admissible biases
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Precision Rees

variable {a b i l : ℕ} {p r γ d c : ℝ}

lemma Budget.dense (h : Budget r γ d c) (hp : Bias p) (hr : r ≤ 1-p)
    (hab : (a,b) ≠ (0,0)) (hc : 1/4 ≤ p) (i l : ℕ) :
    4*c*E p (prize i l) ≤ rebate γ * pair p (mark a b i l) := by
  have hg := rebate_pos h.pos
  by_cases hw : δ < x i l
  · have hw' := compact_win hp h.rad.le (h.small.trans hc) hr hab hw
    apply le_trans _ (h.pays.trans (mul_le_mul_of_nonneg_left hw' hg.le))
    have he := (prize_mean hp i l).trans (by linarith [hp.2] : 2*p ≤ 2)
    linarith only [mul_le_mul_of_nonneg_left he h.gain.le,h.c_le_d,h.drift]
  rw [prize_dark hw,mul_zero]
  exact mul_nonneg hg.le (mark_nn hp _ _ _ _)

lemma Budget.sparse_even (h : Budget r γ d c) (hp : Bias p) (hs : p ≤ 1/4)
    (he : (2:ℤ) ∣ deltaW i l) :
    driftMean p (d*p) i l + 4*c*E p (prize i l) ≤ 1 := by
  have ht := mul_nonneg h.drift.le hp.1.le
  have hu := (mul_le_of_le_one_right h.drift.le hp.2.le).trans h.upper
  have hd := drift_even hp hs ht hu he
  by_cases hw : δ < x i l
  · have hh := mul_lt_mul_of_pos_left hw h.drift
    have h₁ := mul_le_mul_of_nonneg_right (h.scale.trans hh.le) hp.1.le
    have h₂ := mul_le_mul_of_nonneg_left (prize_mean hp i l) h.gain.le
    linarith only [hd,h₁,h₂,mul_nonneg h.gain.le hp.1.le]
  rw [prize_dark hw,mul_zero,add_zero]
  exact hd.trans (sub_le_self _ (div_nonneg (mul_nonneg ht (x_bounds i l).1) (by norm_num)))

lemma Budget.sparse_odd (h : Budget r γ d c) (hp : Bias p) (hr : r ≤ 1-p)
    (hab : (a,b) ≠ (0,0)) (hi : 29 ≤ i) (ho : ¬(2:ℤ) ∣ deltaW i l) :
    driftMean p (d*p) i l + 4*c*E p (prize i l) ≤
      1 + rebate γ * pair p (mark a b i l) := by
  have ht := mul_nonneg h.drift.le hp.1.le
  have hu := (mul_le_of_le_one_right h.drift.le hp.2.le).trans h.upper
  have hw := sparse_win hp h.rad.le hr hab hi ho
  have hh := mul_le_mul_of_nonneg_left hw (rebate_pos h.pos).le
  have h₁ := mul_le_mul_of_nonneg_right h.pays hp.1.le
  have h₂ := mul_le_mul_of_nonneg_left (prize_mean hp i l) h.gain.le
  linarith only [drift_upper hp ht hu i l,h₁,h₂,hh,ht,mul_le_mul_of_nonneg_right h.c_le_d hp.1.le]

theorem Budget.local_bound (h : Budget r γ d c) (hp : Bias p) (hr : r ≤ 1-p)
    (hab : (a,b) ≠ (0,0)) : Local p (score a b γ (slopeAt d p) c) := by
  intro i l
  obtain ⟨ht,hu⟩ := h.bounded hp
  apply (h.decompose hp ht hu a b i l).trans
  have hn := mul_nonneg (rebate_pos h.pos).le (mark_nn hp a b i l)
  by_cases hi : 29 ≤ i
  · unfold slopeAt
    split
    · rename_i hs
      by_cases he : (2:ℤ) ∣ deltaW i l
      · exact (sub_le_self _ hn).trans (h.sparse_even hp hs he)
      exact sub_le_iff_le_add.mpr (h.sparse_odd hp hr hab hi he)
    rename_i hs
    rw [drift_zero]
    linarith only [h.dense hp hr hab (le_of_not_ge hs) i l]
  have hw : ¬δ < x i l := fun h => hi (white h).1
  rw [drift_end _ _ hi,prize_dark hw,mul_zero,add_zero]
  exact sub_le_self _ hn

end

end Collatz.Opportunities
