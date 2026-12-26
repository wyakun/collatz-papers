module

public import Records.CubeScale
public import Records.Parameters
public import Records.PrefixDrift

/-! Three exponential tails with one common exponent times the cube root of n. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Scale
open Predictable

variable {c y δ F v : ℝ} {n l H R L : ℕ} {B : ℝ}

def speed := -log (xi slope tilt)/4
def depthAt (y : ℝ) := ⌈speed/tilt*y⌉₊

lemma tilt_pos : 0 < tilt := by unfold tilt; linarith [slope_bounds.1]

lemma speed_pos : 0 < speed := by
  have hx := xi_lt_one slope_bias (by linarith [slope_bounds.1])
  exact div_pos (neg_pos.mpr (log_neg (xi_pos slope_bias tilt) hx)) (by norm_num)

lemma components (hw : work n H R L B ≤ exp F) (hl : l ≤ n) :
    2*((l:ℝ)+1) ≤ exp F ∧
    (candidates l H R).card*(((l:ℝ)+1)*3^H) ≤ exp F ∧
    (candidates l H R).card*exp (tilt*H) ≤ exp F ∧
    ∀ S : ℕ, (S:ℝ) ≤ 3*n → peakBudget S B + 2^L*exp B/3 ≤ exp F := by
  have hm := size_le hl H R
  have hp : 0 ≤ size n H R := Nat.cast_nonneg _
  unfold work at hw
  have h₁ : size n H R * (((n:ℝ)+1)*3^H) ≤ exp F := by
    apply le_trans _ hw
    exact (le_add_of_nonneg_left (by positivity)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  refine ⟨?_,le_trans ?_ h₁,?_,?_⟩
  · apply le_trans _ hw
    apply le_trans (b := 2*((n:ℝ)+1)) (by gcongr)
    exact (le_add_of_nonneg_right (by positivity)).trans
      ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))
  · gcongr
  · apply le_trans (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
    apply le_trans _ hw
    exact (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  intro S hs
  apply le_trans _ hw
  apply le_trans _ (le_add_of_nonneg_left (by positivity))
  unfold peakBudget
  linarith only [mul_le_mul_of_nonneg_right hs (exp_pos B).le,
    show (0:ℝ) ≤ n * exp B by positivity,show (0:ℝ) ≤ 2^L * exp B by positivity]

lemma drift_exponent (hy : 1 ≤ y) (h₁ : F ≤ v*y) (h₂ : tilt ≤ v*y)
    (hv : v ≤ speed) :
    F + (tilt*depthAt y + log (xi slope tilt)*⌈y⌉₊) ≤ -v*y := by
  have hp := zero_lt_one.trans_le hy
  have ht := tilt_pos
  have hs := speed_pos
  have hh : (depthAt y:ℝ) ≤ speed/tilt*y+1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h₃ : tilt*depthAt y ≤ speed*y+tilt := by
    apply (mul_le_mul_of_nonneg_left hh ht.le).trans
    exact le_of_eq (by field_simp)
  have he : log (xi slope tilt) = -4*speed := by unfold speed; ring
  rw [he]
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left (Nat.le_ceil y) hs.le,
    mul_le_mul_of_nonneg_right hv hp.le]

lemma run_exponent (_hc : 0 < c) (hy : 1 ≤ y) (h₁ : F ≤ v*y)
    (hh : 2*v+2*log 3 ≤ -log Rates.slope*(20*c)*y) :
    F + (log 3*⌈y⌉₊ + log Rates.slope*lengthAt c y) ≤ -v*y := by
  have hp := zero_lt_one.trans_le hy
  have hs := log_neg slope_bias.1 slope_bias.2
  have h₃ := log_pos (by norm_num : (1:ℝ)<3)
  have hq : (⌈y⌉₊:ℝ) ≤ 2*y := (Nat.ceil_lt_add_one hp.le).le.trans (by linarith)
  unfold lengthAt
  linarith only [mul_le_mul_of_nonneg_left hq h₃.le,h₁,mul_le_mul_of_nonneg_right hh hp.le,
    mul_le_mul_of_nonpos_left (Nat.le_ceil (20*c*y^2)) hs.le]

lemma cube_price (hc : 0 < c) (hy : 1 ≤ y) (hn : y^3=n) (hl : δ*n ≤ l) (ht : l ≤ n)
    (hw : work n H R L B ≤ exp F) (h₁ : F ≤ v*y) (h₂ : tilt ≤ v*y)
    (hv : v ≤ speed) (hδ : v ≤ c^2*δ) (hu : tiltAt c y ≤ 1/2)
    (hh : 2*v+2*log 3 ≤ -log Rates.slope*(20*c)*y) :
    prob slope (alarmPast (l := l) (tiltAt c y) H R (lengthAt c y) ⌈y⌉₊ (depthAt y)) ≤
      3*exp (-v*y) := by
  have hp := zero_lt_one.trans_le hy
  have ha : 0 < tiltAt c y := div_pos hc hp
  apply (alarm_price ha hu _ _ _ _ _ _).trans
  obtain ⟨hA,hR,hD,_⟩ := components hw ht
  rw [warningPrice,show 3*exp (-v*y)=exp (-v*y)+exp (-v*y)+exp (-v*y) by ring]
  apply add_le_add (add_le_add _ _) _
  · rw [← mul_assoc,mul_comm _ (2:ℝ)]
    apply (mul_le_mul_of_nonneg_right hA (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [h₁,alarm_drop hc hp hn hl,mul_le_mul_of_nonneg_right hδ hp.le]
  · have he : (3:ℝ)^(H+⌈y⌉₊)*Rates.slope^lengthAt c y =
        3^H * exp (log 3*⌈y⌉₊ + log Rates.slope*lengthAt c y) := by
      rw [pow_add,exp_add,mul_comm (log _),mul_comm (log Rates.slope),
        exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<3),exp_log slope_bias.1,mul_assoc]
    rw [he,← mul_assoc ((l:ℝ)+1),← mul_assoc]
    apply (mul_le_mul_of_nonneg_right hR (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    exact run_exponent hc hy h₁ hh
  rw [driftPrice,mul_add,add_comm (tilt*_),add_assoc,exp_add,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hD (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  exact drift_exponent hy h₁ h₂ hv
end Scale

end
end Collatz.B2
