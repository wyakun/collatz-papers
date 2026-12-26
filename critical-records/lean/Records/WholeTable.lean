module

public import Records.FixedRow

/-! The complete table has a one-sided lower bound at the enhanced scale. The same lower bound holds for the loss on the old starts alone. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

def lambda := (3:ℝ)^(theta-1)
def fullScale (n : ℕ) := lambda^n / √(n:ℝ)

lemma lambda_pos : 0 < lambda := by unfold lambda; positivity

lemma scale_eq (n : ℕ) : (n+1:ℝ)*Band.densityScale n = lambda^n/rt n := by
  rw [Band.densityScale,Band.size,Band.entropyScale,Collatz.Bridge.decay,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤3),lambda,
    Real.rpow_sub (by norm_num : (0:ℝ)<3),Real.rpow_one,div_pow,← rt_sq]
  have := rt_pos n
  field_simp

lemma scale_lower (hn : 0 < n) : fullScale n ≤ 4*n*Band.densityScale n := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ht := rt_pos n
  have hp := lambda_pos
  have hl : rt n ≤ 2*√(n:ℝ) := by
    nlinarith [rt_sq n,Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity),Real.sqrt_nonneg (n:ℝ)]
  apply le_trans (b := 2*((n+1:ℝ)*Band.densityScale n))
  · rw [scale_eq,fullScale,← mul_div_assoc,div_le_div_iff₀ (by positivity) ht]
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ lambda^n by positivity)]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Band.densityScale_pos _).le

theorem table_gain (lines : Subspace.External.Schlickewei23) (logs : Separation.External.BLS) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop,
      log (4/3) + c*fullScale n ≤ board n ∧ c*fullScale n ≤ oldLoss n := by
  obtain ⟨D,u,a,_,_,_,_,ha,_,hh⟩ := energy_law lines logs
  obtain ⟨_,_,_,L,_,_,_,_,hL,_,hb⟩ := hh D le_rfl
  refine ⟨L*a/4,by positivity,?_⟩
  filter_upwards [hb] with n h
  let l := ⌊a*n⌋₊
  have h₁ : (l:ℝ) ≤ a*n := Nat.floor_le (by positivity)
  have h₂ : a*n ≤ (l:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hl := h.range_le l h₁
  have hp := Band.densityScale_pos n
  have hs : L*a/4*fullScale n ≤ loss D n l u := by
    apply le_trans _ (h.attrition l h₁)
    linarith only [mul_le_mul_of_nonneg_left (scale_lower h.hn)
      (show 0 ≤ L*a by positivity),mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ L*Band.densityScale n by positivity)]
  refine ⟨?_,hs.trans (partial_loss h.hn (by omega) D u)⟩
  apply le_trans _ (board_lower h.hn hl D)
  have hz : 0 ≤ delayed D n l 1 := sum_nonneg fun _ _ => term_nn _ _
  linarith only [hs,hz,value_loss D u h.hn l]

end Energy

end
end Collatz.B2
