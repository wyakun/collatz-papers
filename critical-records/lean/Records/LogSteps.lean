module

public import Records.Margin

/-! A telescoping logarithmic weight on a dyadic shell and a pointwise comparison with the actual logarithmic increment. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

def step (X : ℕ) := log (1+1/(X:ℝ))

lemma log_bounds {x g : ℝ} (hx : 0 < x) (hg : 0 ≤ g) (hu : g ≤ 1) :
    g/(x+1) ≤ log (1+g/x) ∧ log (1+g/x) ≤ g/x := by
  have hp : 0 < 1+g/x := by positivity
  constructor
  · apply le_trans _ (one_sub_inv_le_log_of_pos hp)
    apply le_trans (div_le_div_of_nonneg_left hg (by positivity)
      (add_le_add_right hu x) : g/(x+1) ≤ g/(x+g))
    exact le_of_eq (by field_simp; ring)
  linarith only [log_le_sub_one_of_pos hp]

lemma step_bounds (hx : 0 < X) :
    1/((X:ℝ)+1) ≤ step X ∧ step X ≤ 1/(X:ℝ) :=
  log_bounds (by positivity) zero_le_one le_rfl

lemma step_anti (hx : 0 < X) (h : X ≤ Y) : step Y ≤ step X :=
  log_le_log (by positivity)
    (add_le_add_right (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr h)) _)

lemma step_range (hl : 0 < L) (hx : L ≤ X) : 0 ≤ step X ∧ step X ≤ 1/(L:ℝ) := by
  have he := step_bounds (hl.trans_le hx)
  exact ⟨le_trans (by positivity) he.1,he.2.trans
    (one_div_le_one_div_of_le (by positivity) (Nat.cast_le.mpr hx))⟩

lemma step_log (hx : 0 < X) : step X = log (↑(X+1:ℕ):ℝ) - log X := by
  have hp : 0 < (X:ℝ) := by positivity
  rw [step,Nat.cast_add,Nat.cast_one,← log_div (by positivity) hp.ne']
  congr 1
  field_simp

lemma step_sum (hl : 0 < L) : ∑ X ∈ Ico L (2*L), step X = log 2 := by
  rw [sum_congr (s₂ := Ico L (2*L)) (g := fun X : ℕ =>
    log (↑(X+1:ℕ):ℝ) - log X) rfl
    (fun X h => step_log (hl.trans_le (mem_Ico.mp h).1))]
  rw [sum_Ico_sub (fun X : ℕ => log (X:ℝ)) (show L ≤ 2*L by omega)]
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
  ring

lemma step_error {g : ℝ} (hl : 0 < L) (hx : L ≤ X) (hg : 0 ≤ g) (hu : g ≤ 1) :
    |log (1+g/X) - g*step X| ≤ 1/(L:ℝ)*(g*step X) := by
  have hx' : (0:ℝ) < X := by exact_mod_cast hl.trans_le hx
  obtain ⟨h₁,h₂⟩ := log_bounds hx' hg hu
  obtain ⟨h₃,h₄⟩ := step_bounds (hl.trans_le hx)
  have ha := mul_le_mul_of_nonneg_left h₃ hg
  have hb := mul_le_mul_of_nonneg_left h₄ hg
  have hs : 0 ≤ g*step X := mul_nonneg hg (step_range hl hx).1
  have hh : g/(X:ℝ)-g/((X:ℝ)+1) ≤ 1/(L:ℝ)*(g*step X) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity : (0:ℝ)<L) (Nat.cast_le.mpr hx)) hs)
    apply le_trans _ (mul_le_mul_of_nonneg_left ha (by positivity))
    exact le_of_eq (by field_simp; ring)
  rw [← mul_div_assoc,mul_one] at ha hb
  exact abs_le.mpr ⟨by linarith only [hh,h₁,hb],by linarith only [hh,h₂,ha]⟩

end Energy

end
end Collatz.B2
