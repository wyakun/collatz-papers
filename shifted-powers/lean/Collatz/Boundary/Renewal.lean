module

public import Collatz.Oscillation.Mean
public import Collatz.Bridge.Endpoints

@[expose] public section

namespace Collatz.Boundary

open Filter Topology Finset Classical Real MeasureTheory
open Powers Rates Bridge Bridge.Line SquareProfile SquareProfile.Condition Reversal Collatz.Oscillation

noncomputable section

variable {d n : ℕ} {a u x q : ℝ}

/-! Cut a nonempty positive word at its lowest positive vertex.
The resulting renewal identity rules out cancellation at every frequency. -/

def headHeight := standard.rise [true]

def firstBlock (n : ℕ) :=
  (1/2:ℝ) * law (1/2) n (fun w => standard.Down w ∧ 0 < headHeight + standard.rise w)

lemma first_bit (n : ℕ) :
    positiveMass (1/2) (n+1) = (1/2:ℝ) * law (1/2) n (standard.Stays headHeight) := by
  have ht : standard.Up [true] := by
    intro u v h hu
    cases u with
    | nil => contradiction
    | cons b u =>
      simp at h
      obtain ⟨rfl,rfl,rfl⟩ := h
      simpa [rise,standard] using sub_pos.mpr slope_bias.2
  unfold positiveMass law
  rw [mul_sum]
  symm
  apply sum_bij (fun w _ => [true] ++ w)
  · intro w hw
    obtain ⟨hn,hu⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_bag.mpr (by simp [mem_bag.mp hn]), ht.extend hu⟩
  · intro v _ w _ h
    simpa using h
  · intro w hw
    obtain ⟨hn,hu⟩ := mem_filter.mp hw
    rw [mem_bag] at hn
    cases w with
    | nil => simp at hn
    | cons b w =>
      cases b
      · have h := hu [false] w rfl (by simp)
        simp [rise,standard] at h
        linarith [slope_bias.1]
      · exact ⟨w,mem_filter.mpr ⟨mem_bag.mpr (by simpa using hn),
          Up.after (a := [true]) hu (by simp)⟩,rfl⟩
  · intro w _
    rw [weight_append]
    simp [weight]

lemma renewal (n : ℕ) :
    positiveMass (1/2) (n+1) =
      ∑ j ∈ range (n+1), positiveMass (1/2) j * firstBlock (n-j) := by
  rw [first_bit,law,sum_filter,at_minimum standard,sum_filter,pairs_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [positiveMass,firstBlock,law,law,sum_filter,sum_filter,sum_mul,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro u _
  by_cases h : standard.Down u ∧ standard.Up v
  · have hs : standard.Split (u++v) u v := ⟨rfl,h⟩
    simp only [h,ite_true,hs.stays,weight_append,true_and]
    split <;> ring
  · by_cases hv : standard.Up v
    · simp [hv,show ¬ standard.Down u from fun hu => h ⟨hu,hv⟩]
    · simp [hv]

lemma weighted_eq (hd : 2 ≤ d) (n : ℕ) :
    massAt (bias d) n * Z (bias d)^phase n =
      positiveMass (1/2) n * exp (rate d)^n := by
  have ht := bias_tilt hd
  rw [massAt_eq ht,rate_eq hd,rpow_neg ht.odds.1.le,exp_nat_mul]
  have hv := rpow_pos_of_pos ht.odds.1 (phase n)
  field_simp

lemma empty_mass : positiveMass (1/2) 0 = 1 := by
  have h := weighted_eq (d := 2) le_rfl 0
  have hp := (bias_tilt (d := 2) le_rfl).odds.1
  rw [massAt_zero,phase_zero,rpow_one,div_mul_cancel₀ _ hp.ne',pow_zero,mul_one] at h
  exact h.symm

lemma block_nonneg (n : ℕ) : 0 ≤ firstBlock n :=
  mul_nonneg (by norm_num) (law_nonneg (by constructor <;> norm_num) _ _)

lemma block_bound (n : ℕ) : firstBlock n ≤ positiveMass (1/2) (n+1) := by
  rw [renewal]
  have h := single_le_sum (s := range (n+1))
    (f := fun j => positiveMass (1/2) j * firstBlock (n-j))
    (fun j _ => mul_nonneg (fair_pos j).le (block_nonneg _))
    (mem_range.mpr (Nat.zero_lt_succ n))
  simpa only [empty_mass,one_mul,Nat.sub_zero] using h

def fairSeries (z : ℂ) := ∑' n, (positiveMass (1/2) n : ℂ) * z^n

lemma fair_summable (hd : 2 ≤ d) {z : ℂ} (hz : ‖z‖ ≤ exp (rate d)) :
    Summable fun n => ‖(positiveMass (1/2) n : ℂ) * z^n‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (transformed_sum hd)
  intro n
  rw [weighted_eq hd,norm_mul,norm_pow,Complex.norm_real,norm_of_nonneg (fair_pos n).le]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (fair_pos n).le

theorem fair_ne_zero (hd : 2 ≤ d) {z : ℂ} (hz : ‖z‖ ≤ exp (rate d)) :
    fairSeries z ≠ 0 := by
  let b (n : ℕ) := (positiveMass (1/2) n : ℂ) * z^n
  let c (n : ℕ) := (firstBlock n : ℂ) * z^(n+1)
  have hb : Summable fun n => ‖b n‖ := fair_summable hd hz
  have hc : Summable fun n => ‖c n‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ ((summable_nat_add_iff 1).mpr hb)
    intro n
    simp only [b,c,norm_mul,norm_pow,Complex.norm_real,
      norm_of_nonneg (fair_pos _).le,norm_of_nonneg (block_nonneg _)]
    exact mul_le_mul_of_nonneg_right (block_bound _) (by positivity)
  have he (n : ℕ) : b (n+1) = ∑ j ∈ range (n+1), b j * c (n-j) := by
    simp only [b,c,renewal,Complex.ofReal_sum,sum_mul,Complex.ofReal_mul]
    apply sum_congr rfl
    intro j hj
    have h : j + (n-j+1) = n+1 := by have := mem_range.mp hj; omega
    rw [mul_mul_mul_comm _ (z^j),← pow_add,h]
  have hh : fairSeries z = 1 + fairSeries z * ∑' n, c n := by
    change ∑' n, b n = 1 + (∑' n, b n) * ∑' n, c n
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hb hc,← funext he,
      hb.of_norm.tsum_eq_zero_add]
    simp only [b,empty_mass,Complex.ofReal_one,pow_zero,one_mul]
  intro h
  simp [h] at hh

end

end Collatz.Boundary
