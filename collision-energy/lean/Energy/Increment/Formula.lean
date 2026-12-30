module

public import Energy.Increment.Candidates

@[expose] public section

/-! Closed form of the optimization over the Gaussian coordinate.
The argument of the exponential is the negative of half the squared
coordinate. -/

namespace Energy.Increment.Grid
open Edge Gaussian Real
noncomputable section

def stationary (c : ℝ) := max 0 (1-6*c/5)
def crest (c : ℝ) := exp (-stationary c)*(c+5/6*stationary c)
def evaluate (a b : ℝ) := pdf 0 * max (a-1/3) (crest (1/3-b))

lemma stationary_nn (c : ℝ) : 0 ≤ stationary c := le_max_left _ _

lemma crest_pos (c : ℝ) : 0 < crest c := by
  apply mul_pos (exp_pos _)
  have h : 1-6*c/5 ≤ stationary c := le_max_right _ _
  linarith

lemma crest_upper (c : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    exp (-v)*(c+5/6*v) ≤ crest c := by
  let w := stationary c
  have hh : c+5/6*v ≤ (v-w+1)*(c+5/6*w) := by
    unfold w stationary
    rw [max_def]
    split
    · exact le_of_eq (by ring)
    next h =>
      have hc : 5/6 ≤ c := by linarith
      linarith [mul_le_mul_of_nonneg_right hc hv]
  have hw : 0 < c+5/6*w := by
    have h : 1-6*c/5 ≤ w := le_max_right _ _
    linarith
  have ht := hh.trans (mul_le_mul_of_nonneg_right (add_one_le_exp (v-w)) hw.le)
  apply (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans_eq
  rw [← mul_assoc,← Real.exp_add,show -v+(v-w) = -w by ring]
  rfl

lemma pdf_at (y : ℝ) : pdf y = pdf 0 * exp (-(y^2/2)) := by
  simp only [pdf,bell,zero_pow (by decide : 2 ≠ 0),mul_zero,Real.exp_zero,
    show -(1/2:ℝ)*y^2 = -(y^2/2) by ring]
  ring

lemma pdf_max (y : ℝ) : pdf y ≤ pdf 0 := by
  rw [pdf_at y]
  exact mul_le_of_le_one_right (pdf_pos _).le (exp_le_one_iff.mpr (by nlinarith))

lemma corr_at (y : ℝ) : corr y/2 = pdf y * (-1/3-5/12*y^2) := by
  have h := lead_eq 0 y
  rw [lead] at h
  linarith

variable {p : ℕ → Row}

theorem positive_coefficient (hp : Family p) (k : ℕ) :
    sidePeak p k 1 = pdf 0 * max 0 (extremum p k 1-1/3) := by
  have h0 := pdf_pos 0
  apply le_antisymm
  · apply sidePeak_le (mul_nonneg h0.le (le_max_left _ _))
    intro u y
    rw [one_mul,profileAt,lead_eq]
    have hh : phaseMean p k u - 1/3 - 5/12*y^2 ≤ extremum p k 1-1/3 := by
      linarith only [extremum_ge hp k 1 u,sq_nonneg y]
    exact (mul_le_mul_of_nonneg_left (hh.trans (le_max_right _ _)) (pdf_pos y).le).trans
      (mul_le_mul_of_nonneg_right (pdf_max _) (le_max_left _ _))
  rw [mul_max_of_nonneg _ _ h0.le,mul_zero]
  refine max_le (sidePeak_bounds hp k abs_one 0 0).1 ?_
  have hh := side_extremum hp k abs_one 0
  rw [corr_at] at hh
  linarith only [hh]

theorem negative_coefficient (hp : Family p) (k : ℕ) :
    sidePeak p k (-1) = pdf 0 * crest (1/3 + extremum p k (-1)) := by
  let c := 1/3 + extremum p k (-1)
  have h0 := pdf_pos 0
  change sidePeak p k (-1) = pdf 0 * crest c
  apply le_antisymm
  · apply sidePeak_le (mul_nonneg h0.le (crest_pos c).le)
    intro u y
    rw [profileAt,lead_eq]
    have h1 : -(phaseMean p k u - 1/3 - 5/12*y^2) ≤ c+5/6*(y^2/2) := by
      unfold c
      linarith only [extremum_ge hp k (-1) u]
    have h2 : pdf y*(c+5/6*(y^2/2)) ≤ pdf 0*crest c := by
      rw [pdf_at y,mul_assoc]
      exact mul_le_mul_of_nonneg_left (crest_upper c (show 0 ≤ y^2/2 by positivity)) h0.le
    linarith only [h2,mul_le_mul_of_nonneg_left h1 (pdf_pos y).le]
  let y := √(2*stationary c)
  have hy : y^2 = 2*stationary c := sq_sqrt (by linarith [stationary_nn c])
  have hh := side_extremum hp k (by norm_num : |(-1:ℝ)| = 1) y
  rw [corr_at,pdf_at y,hy,show 2*stationary c/2 = stationary c by ring] at hh
  unfold crest c
  unfold c at hh
  linarith only [hh]

theorem evaluate_peak (hp : Family p) (k : ℕ) :
    peak p k = evaluate (extremum p k 1) (-extremum p k (-1)) := by
  rw [peak_max hp,positive_coefficient hp,negative_coefficient hp,evaluate,sub_neg_eq_add,
    ← mul_max_of_nonneg _ _ (pdf_pos _).le,max_assoc,
    max_eq_right ((crest_pos _).le.trans (le_max_right _ _))]

theorem finite_evaluation {p : ℕ → Row} (hp : Family p) (k : ℕ) :
    ∃ i < 3^k, ∃ j < 3^k, 0 < p k i ∧ 0 < p k j ∧
      (∀ v < 3^k, fromLeft p k v ≤ fromLeft p k i ∧ fromRight p k j ≤ fromRight p k v) ∧
      extremum p k 1 = fromLeft p k i ∧ -extremum p k (-1) = fromRight p k j ∧
      sidePeak p k 1 = pdf 0 * max 0 (fromLeft p k i-1/3) ∧
      sidePeak p k (-1) = pdf 0 * crest (1/3-fromRight p k j) ∧
      peak p k = evaluate (fromLeft p k i) (fromRight p k j) := by
  obtain ⟨i,hi,j,hj,pi,pj,h₁,h₂⟩ := finite_extrema hp k
  refine ⟨i,hi,j,hj,pi,pj,fun v _ => ?_,h₁,h₂,?_,?_,?_⟩
  · rw [← h₁,← h₂]
    exact ⟨fromLeft_le hp _ _,fromRight_ge hp _ _⟩
  · rw [positive_coefficient hp,h₁]
  · rw [negative_coefficient hp,← h₂,sub_neg_eq_add]
  rw [evaluate_peak hp,h₁,h₂]

end
end Energy.Increment.Grid
