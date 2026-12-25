module

public import Collatz.Fourier.Smoothing

/-!
# Intervals with arbitrary endpoint conventions and a displacement allowance
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

variable {F : ℕ} {a u d η y : ℝ}

/-- The outer cutoff uses the ceiling even if the grid winds around. -/
def outer (F : ℕ) (u d η : ℝ) := ⌈(u+2*(d+η))*F⌉₊

/-- The inner cutoff is zero when the interval disappears. -/
def inner (F : ℕ) (u d η : ℝ) := ⌊(u-2*(d+η))*F⌋₊

lemma outer_bound (hF : 0 < F) (hη : 0 < η) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    (outer F u d η:ℝ)/F ≤ u+2*(d+η)+1/F := by
  have hp : (0:ℝ) < F := by exact_mod_cast hF
  rw [div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  exact (Nat.ceil_lt_add_one (by positivity)).le

lemma inner_le (hη : 0 < η) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    (inner F u d η:ℝ) ≤ u*F := by
  unfold inner
  by_cases h : u - 2*(d+η) ≤ 0
  · rw [Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg _)),
      Nat.cast_zero]
    positivity
  exact (Nat.floor_le (mul_nonneg (le_of_not_ge h) (Nat.cast_nonneg _))).trans
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

lemma inner_lower (hF : 0 < F) (u d η : ℝ) :
    u-2*(d+η)-1/F ≤ (inner F u d η:ℝ)/F := by
  have hp : (0:ℝ) < F := by exact_mod_cast hF
  rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
  exact (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le)

lemma in_interval (hF : 0 < F) (hη : 0 < η) (h₁ : a-d ≤ y) (h₂ : y ≤ a+u+d) :
    1 ≤ initial F (outer F u d η) (y + (-a+(d+η))) + loss F η := by
  have hp : (0:ℝ) < F := by exact_mod_cast hF
  apply inside hF hη
  intro j hj hFj
  have hl : u + 2*(d+η) ≤ (j:ℝ)/F := (le_div_iff₀ hp).mpr (Nat.le_of_ceil_le hj)
  have hr : (j:ℝ)/F < 1 := (div_lt_one hp).mpr (by exact_mod_cast hFj)
  rw [abs_of_nonpos (by linarith : y + (-a+(d+η)) - j/F ≤ 0)]
  constructor <;> linarith

lemma out_interval (hF : 0 < F) (hη : 0 < η) (hd : 0 ≤ d)
    (hu : u ≤ 1) (h₁ : a+u-1-d ≤ y) (h₂ : y ≤ a+1+d)
    (hout : y ≤ a+d ∨ a+u-d ≤ y) :
    initial F (inner F u d η) (y + (-a-(d+η))) ≤ loss F η := by
  have hp : (0:ℝ) < F := by exact_mod_cast hF
  apply far hF hη
  · rw [card_range]
    apply Nat.floor_le_of_le
    exact mul_le_of_le_one_left hp.le (by linarith)
  intro j hj
  have hr : (j:ℝ)/F < u - 2*(d+η) :=
    (div_lt_iff₀ hp).mpr (Nat.lt_of_lt_floor (mem_range.mp hj))
  have hl : 0 ≤ (j:ℝ)/F := by positivity
  rcases hout with h|h
  · rw [abs_of_nonpos (by linarith : y + (-a-(d+η)) - j/F ≤ 0)]
    constructor <;> linarith
  rw [abs_of_nonneg (by linarith : 0 ≤ y + (-a-(d+η)) - j/F)]
  constructor <;> linarith

end

end Collatz.Fourier
