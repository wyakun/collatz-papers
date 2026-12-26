module

public import Records.BallotUnits

/-! Summing the exact count slices. A closed unit interval in logarithmic height uses at most two possible durations in the geometric law. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Gaps
open Rees Matching IntegerWindow Starts Fourier

variable {n S X i : ℕ} {w : Bits S} {a b D : ℝ} {F : Schedule}

variable {x y : ℝ} {d : ℕ}

open Collatz.Bridge (decay_pos)

theorem prob_slices (hn : 0 < n) (P : Schedule → Prop) :
    GapLaw.prob hn (.geometric (Rates.slope⁻¹)) P =
      ∑' d : ℕ, prob slope (selected n P (S := n+d)) := by
  rw [GapLaw.prob]
  apply tsum_congr
  intro d
  rw [← sample_eq hn (Nat.le_add_right n d),GapLaw.prob,tsum_eq_single d]
  · rw [piece,piece]
    apply sum_congr rfl
    intro W hw
    simp only [restrictTime,terminal hw,true_and]
  intro d' hd'
  rw [piece]
  apply sum_eq_zero
  intro W hW
  exact ite_eq_right (fun h => hd' (Nat.add_left_cancel ((terminal hW).symm.trans h.1)))

def possible (n : ℕ) (x y : ℝ) : Finset ℕ :=
  let b := ⌊(x+n*log 3-y)/log 2-n⌋₊
  Icc (b-1) b

lemma possible_count (n : ℕ) (x y : ℝ) : (possible n x y).card ≤ 2 := by
  simp only [possible,Nat.card_Icc]
  omega

lemma in_pair {w' : Bits (n+d)} (h : selected n (gapWindow n x y) w') :
    d ∈ possible n x y := by
  obtain ⟨hw,_,h₁,h₂⟩ := h
  rw [terminal hw,Nat.cast_add] at h₁ h₂
  have hp := log_pos (by norm_num : (1:ℝ)<2)
  have ht : (d:ℝ) ≤ (x+n*log 3-y)/log 2-n := by
    rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith only [h₁]
  have hu : ⌊(x+n*log 3-y)/log 2-n⌋₊ < d+2 := by
    rw [Nat.floor_lt ((Nat.cast_nonneg d).trans ht),sub_lt_iff_lt_add,div_lt_iff₀ hp]
    push_cast
    linarith only [h₂,Real.log_two_gt_d9]
  exact mem_Icc.mpr ⟨by omega,Nat.le_floor ht⟩

theorem geometric_ballot (hn : 0 < n) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    GapLaw.prob hn (.geometric (Rates.slope⁻¹)) (gapWindow n x y) ≤
       2*(constantB*(x+1)*(y+2)*Collatz.Bridge.decay n) := by
  rw [prob_slices,tsum_eq_sum (s := possible n x y)]
  · have hc := constantB_pos
    have hp := decay_pos n
    apply le_trans (b := ∑ _ ∈ possible n x y,
      constantB*(x+1)*(y+2)*Collatz.Bridge.decay n)
    · apply sum_le_sum
      intro d _
      apply le_trans _ ((bit_ballot hx hy (n+d)).trans
        (mul_le_mul_of_nonneg_left (decay_antitone (Nat.le_add_right n d)) (by positivity)))
      exact prob_mono slope_bias (fun _ h => window_transfer h)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast possible_count n x y) (by positivity)
  intro d hd
  exact prob_empty _ fun _ h => hd (in_pair h)

end Gaps

end
end Collatz.B2
