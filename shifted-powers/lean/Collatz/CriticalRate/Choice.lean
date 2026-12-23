module

public import Collatz.CriticalRate.Score

/-!
# A unique bias for each improving critical value
-/

@[expose] public section

namespace Collatz.CriticalRate

open Rates Set Real

noncomputable section

variable {β κ q : ℝ}

lemma continuous_score (β : ℝ) :
    ContinuousOn (fun q => score β q) (Icc (1/2:ℝ) slope) := by
  have hq (q) (hq : q ∈ Icc (1/2:ℝ) slope) : 2*q ≠ 0 :=
    (mul_pos (by norm_num) (bounded_bias hq).1).ne'
  have hr (q) (hq : q ∈ Icc (1/2:ℝ) slope) : 2*(1-q) ≠ 0 :=
    (mul_pos (by norm_num) (bounded_bias hq).compl.1).ne'
  unfold score
  exact (continuousOn_const.mul ((continuousOn_const.mul continuousOn_id).log hq)).add
    (continuousOn_const.mul ((continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id)).log hr))

lemma interior_root (hk : 0 < κ) (ht : κ < threshold β) :
    ∃ q ∈ Ioo (1/2:ℝ) slope, score β q = κ := by
  have hh : κ ∈ Icc (score β (1/2)) (score β slope) := by
    rw [fair_score,← threshold_eq]
    exact ⟨hk.le,ht.le⟩
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc tilt_slope.1.le (continuous_score β) hh
  change score β q = κ at he
  refine ⟨q,⟨hq.1.lt_of_ne ?_,hq.2.lt_of_ne ?_⟩,he⟩
  · intro h
    rw [← h,fair_score] at he
    exact hk.ne he
  intro h
  rw [h,← threshold_eq] at he
  exact ht.ne' he

theorem choose_bias (hb : slope ≤ β) (hk : 0 < κ) (ht : κ < threshold β) :
    ∃! q : ℝ, q ∈ Ioo (1/2:ℝ) slope ∧ score β q = κ := by
  obtain ⟨q,hq,he⟩ := interior_root hk ht
  refine ⟨q,⟨hq,he⟩,?_⟩
  rintro r ⟨hr,hr'⟩
  exact (monotone_score hb).injOn (Ioo_subset_Icc_self hr)
    (Ioo_subset_Icc_self hq) (hr'.trans he.symm)

end

end Collatz.CriticalRate
