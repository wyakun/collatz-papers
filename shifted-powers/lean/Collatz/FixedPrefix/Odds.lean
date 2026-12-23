module

public import Collatz.FixedPrefix.Second

/-!
# Survival and odd-layer endpoints for the shift by two
-/

@[expose] public section

namespace Collatz.FixedPrefix

open Finset Classical Powers Rates SquareProfile SquareProfile.Condition Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {t d : ℕ}

def surviveTwo (d t : ℕ) := (Second.survivalCount d t:ℝ)/2^t

def endTwo (d t : ℕ) :=
  ((block t).filter fun m => m^d-2 < T^[t] (m^d-2)).card / (2^t:ℝ)

lemma zero_layer (hd : 0 < d) (ht : 0 < t) : 0 ∈ range (cutoff d t) := by
  rw [mem_range]
  by_contra hn
  have h := (cutoff_iff hd).mp (le_of_not_gt hn)
  rw [Nat.mul_zero] at h
  omega

theorem survival_only (hd : 2 ≤ d) (ht : 0 < t) :
    surviveTwo d t = oddMass safe d t := by
  rw [surviveTwo,Second.compute_survival hd ht,oddMass,tally]
  exact congrArg (fun x : ℕ => (x:ℝ)/2^t) (Second.zero_contribution d t).symm

def D' (d : ℕ) := density slope * (2*slope)^zeros d / 2

lemma D'_pos (d : ℕ) : 0 < D' d :=
  div_pos (mul_pos (density_pos slope_bias)
    (pow_pos (zero_lt_one.trans tilt_slope.twice) _)) (by norm_num)

lemma initial_height (d : ℕ) : start (zeros d) (zeros d) = (zeros d:ℝ)*(1-slope) := by
  unfold start
  ring

lemma initial_pos (d : ℕ) : 0 < start (zeros d) (zeros d) := by
  rw [initial_height]
  exact mul_pos (Nat.cast_pos.mpr (zeros_pos _)) slope_bias.compl.1

theorem odd_limit (hd : 0 < d) (c : Condition) :
    Tendsto (fun t : ℕ => Real.sqrt t ^ power c * (time t * oddMass c d t) -
      D' d * fromLeft c (zeros d) (zeros d) * total (rightWeight c t))
      atTop (𝓝 0) := by
  have h := (fixed_total c le_rfl (fun _ => (initial_pos d).le)).const_mul (1/2:ℝ)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (zeros d)] with t ht
  dsimp only [D']
  rw [odd_layer hd ht,all_ones]
  ring

theorem second_survival (hd : 2 ≤ d) :
    Tendsto (fun t : ℕ => Real.sqrt t ^ 3 * (time t * surviveTwo d t) -
      D' d * standard.flip.U ((zeros d:ℝ)*(1-slope)) *
        ∑' h : ℕ, Z slope ^ ((h:ℝ)+phase t) * standard.U (h+phase t))
      atTop (𝓝 0) := by
  apply (odd_limit (by omega : 0 < d) safe).congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [survival_only hd ht,fromLeft,initial_height]
  rfl

theorem odd_endpoint (hd : 0 < d) :
    Tendsto (fun t : ℕ => Real.sqrt t * (time t * oddMass high d t) -
      D' d * (Z slope ^ phase t / (1-Z slope))) atTop (𝓝 0) := by
  simpa only [power,pow_one,fromLeft,mul_one,high_right] using odd_limit hd high

end

end Collatz.FixedPrefix
