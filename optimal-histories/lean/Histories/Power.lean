module

public import Histories.Parent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! A strict contraction for the three-halves moment of the full period. All numerical comparisons below are rational. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def power (u : ℝ) := u * √u
def moment (n : ℕ) := (∑ y ∈ active n, power (jump n y)) / (3:ℝ)^n
def size (n : ℕ) := moment n ^ ((2:ℝ)/3)
def ratio : ℝ := 96455/100000

lemma ratio_pos : 0 < ratio := by norm_num [ratio]
lemma ratio_lt : ratio < 1 := by norm_num [ratio]

lemma power_nn {u : ℝ} (h : 0 ≤ u) : 0 ≤ power u := mul_nonneg h (sqrt_nonneg _)
lemma power_pos {u : ℝ} (h : 0 < u) : 0 < power u := mul_pos h (sqrt_pos_of_pos h)
lemma power_mul {u : ℝ} (h : 0 ≤ u) (v : ℝ) : power (u*v) = power u * power v := by
  simp only [power,sqrt_mul h]; ring
lemma power_le {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) : power u ≤ power v :=
  mul_le_mul h (sqrt_le_sqrt h) (sqrt_nonneg _) (hu.trans h)

lemma moment_nn (n : ℕ) : 0 ≤ moment n := by
  apply div_nonneg _ (by positivity)
  exact sum_nonneg fun _ hy => power_nn (jump_nn (mem_rows.mp (mem_active.mp hy).1).2 _)

lemma size_nn (n : ℕ) : 0 ≤ size n := rpow_nonneg (moment_nn n) _

lemma size_cube (n : ℕ) : size n ^ 3 = moment n ^ 2 := by
  rw [size, ← rpow_mul_natCast (moment_nn _)]
  norm_num [Real.rpow_two]

lemma power_size (n : ℕ) : power (size n) = moment n := by
  have h : (power (size n))^2 = (moment n)^2 := by
    rw [power,mul_pow,sq_sqrt (size_nn n),← pow_succ,size_cube]
  exact (pow_left_inj₀ (power_nn (size_nn n)) (moment_nn n) (by decide : (2:ℕ) ≠ 0)).mp h

lemma scale_sum (d : ℕ) :
    ∑ i ∈ range d, power (scale (i+1)) ≤ 2841885/1000000 := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    have h₃ : √(3:ℝ) ≤ 1732051/1000000 := sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    have h₂ : 1414213/1000000 ≤ √(2:ℝ) := (le_sqrt (by norm_num) (by norm_num)).mpr
      (by norm_num)
    have hs (i : ℕ) : power (scale (i+1+1)) = power (scale (i+1))/(2*√2) := by
      rw [show scale (i+1+1) = scale (i+1)/2 by rw [scale,scale,pow_succ]; ring,
        power, power, sqrt_div (scale_pos _).le]
      ring
    rw [sum_range_succ']
    simp only [hs,← Finset.sum_div]
    norm_num only [Nat.zero_add]
    rw [show power (scale 1) = (3*√3)/(2*√2) by
      rw [power,scale,pow_one,sqrt_div (by norm_num)];ring,← add_div,
      div_le_iff₀ (by positivity)]
    linarith only [h₃,h₂,ih]

lemma active_nn (hy : y ∈ active n) : 0 ≤ jump n y :=
  jump_nn (mem_rows.mp (mem_active.mp hy).1).2 n

lemma power_fiber (hn : 0 < n) (hy : y ∈ active n) :
    ∑ x ∈ (labels (n+1)).filter (fun x => parent n x = y),
      power (jump (n+1) (U^[n+1] x)) ≤ (2841885/1000000) * power (jump n y) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (scale_sum (n+3)) (power_nn (active_nn hy)))
  rw [sum_mul]
  apply sum_le_sum_of_injOn (fun x => lastGap n x - 1)
  · intro x hx z hz he
    change lastGap n x - 1 = lastGap n z - 1 at he
    obtain ⟨hx,hpx⟩ := mem_filter.mp hx
    obtain ⟨hz,hpz⟩ := mem_filter.mp hz
    have hx' := gap_pos (mem_labels.mp hx).1.1 n
    have hz' := gap_pos (mem_labels.mp hz).1.1 n
    exact child_unique hx hz (hpx.trans hpz.symm) (by omega)
  · intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    have := gap_le (mem_labels.mp (mem_filter.mp hx).1).1
    exact mem_range.mpr (by omega)
  · intro x hx
    obtain ⟨hx,hp⟩ := mem_filter.mp hx
    have hw := (mem_labels.mp hx).1
    rw [Nat.sub_add_cancel (gap_pos hw.1 n),← power_mul (scale_pos _).le,← hp]
    exact power_le (jump_nn (odd_iter hw.1 _) _) (jump_child hn hw)
  · exact fun i _ _ => mul_nonneg (power_nn (scale_pos _).le) (power_nn (active_nn hy))

theorem moment_step (hn : 0 < n) :
    moment (n+1) ≤ (947295/1000000) * moment n := by
  have hmap : ∀ x ∈ labels (n+1), parent n x ∈ active n := fun _ => parent_active hn
  rw [moment, moment, reindex, ← sum_fiberwise_of_maps_to hmap]
  apply le_trans (div_le_div_of_nonneg_right
    (sum_le_sum fun y hy => power_fiber hn hy) (by positivity))
  rw [← mul_sum,pow_succ]
  exact le_of_eq (by ring)

theorem size_step (hn : 0 < n) : size (n+1) ≤ ratio * size n := by
  apply (pow_le_pow_iff_left₀ (size_nn _) (mul_nonneg ratio_pos.le (size_nn _))
    (by decide : (3:ℕ) ≠ 0)).mp
  rw [size_cube,mul_pow,size_cube]
  have h := pow_le_pow_left₀ (moment_nn _) (moment_step hn) 2
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num [ratio]) (sq_nonneg _))

end
end Collatz.Histories
