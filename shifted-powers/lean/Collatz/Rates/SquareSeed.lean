module

public import Collatz.Rates.SquareLayers

/-!
# One layer for both square lower bounds

We take valuation three and end two counts above the rounded threshold.
The free part then has a bounded excess of at least one.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {t : ℕ}

def Ready (t : ℕ) : Prop := 24 ≤ t ∧ 96 ≤ varBit slope * rt (free 2 3 t)

noncomputable def target (t : ℕ) := bar t - 4

lemma seed_index (ht : 24 ≤ t) : 3 < stop 2 t := by
  rw [stop_iff (by decide : 0 < 2)]
  have ht' : (24:ℝ) ≤ t := by exact_mod_cast ht
  have h : (6:ℝ) < bar t := by nlinarith [bar_gt t,slope_bounds.1]
  exact_mod_cast h

lemma seed_length (ht : 24 ≤ t) : 2*3 + zeros 2 + free 2 3 t = t :=
  (fitted (by decide : 0 < 2) (large_square ht) (seed_index ht)).1

lemma seed_count (ht : 24 ≤ t) : 2*3 + target t = bar t + 2 := by
  have h := (stop_iff (by decide : 0 < 2)).mp (seed_index ht)
  unfold target
  omega

lemma seed_height : 0 < launch 2 3 := by
  rw [launch,zeros_two]
  norm_num
  linarith [slope_bounds.2]

lemma seed_bounds (ht : 24 ≤ t) :
    1 ≤ (target t:ℝ) - (free 2 3 t:ℝ)*slope ∧
    |(target t:ℝ) - ((free 2 3 t:ℝ)+1)*slope| ≤ 3 := by
  have h := seed_length ht
  rw [zeros_two] at h
  have hL : (free 2 3 t:ℝ)+9 = t := by exact_mod_cast (show free 2 3 t+9 = t by omega)
  have hc : (6:ℝ)+target t = (bar t:ℝ)+2 := by exact_mod_cast seed_count ht
  have hh := congrArg (fun x => x*slope) hL
  rw [abs_le]
  constructor
  · linarith only [hh,hc,bar_gt t,slope_bounds.1]
  constructor <;> linarith only [hh,hc,bar_gt t,bar_le t,slope_bounds.1,slope_bounds.2]

lemma seed_atom (ht : Ready t) :
    1 ≤ 32 * (atom slope (free 2 3 t) (target t) * rt t) := by
  have hf := seed_length ht.1
  have ha := atom_lower slope_bias (seed_bounds ht.1).2 (by linarith only [ht.2])
  exact ha.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (rt_mono (by omega : free 2 3 t ≤ t)) (atom_nonneg slope_bias _ _)) (by norm_num))

lemma seed_endpoint (ht : 24 ≤ t) :
    atom slope (free 2 3 t) (target t) ≤ mass slope 2 3 t 2 High := by
  apply prob_mono slope_bias
  intro w hw
  have hc : 2*3 + count w = bar t + 2 := by rw [hw,seed_count ht]
  refine ⟨hc, ?_⟩
  rw [high_iff,count_pattern (seed_length ht),hc]
  omega

lemma seed_survival (ht : 24 ≤ t) :
    atom slope (free 2 3 t) (target t) ≤
      (free 2 3 t:ℝ) * mass slope 2 3 t 2 Safe := by
  have hs := (seed_bounds ht).1
  have hr := rotation_bound slope_bias slope_bias (Or.inl rfl : (1:ℝ) = 1 ∨ (1:ℝ) = -1)
    (fun w : Bits (free 2 3 t) => count w = target t)
    (fun u v h => by rw [h]) (D := 1) (by
      intro w hw
      rw [height,one_mul]
      change 1 ≤ (count w:ℝ) - (free 2 3 t:ℝ)*slope
      rwa [hw])
  rw [one_mul] at hr
  refine hr.trans (mul_le_mul_of_nonneg_left (prob_mono slope_bias ?_) (by positivity))
  intro w hw
  exact slice_forward (seed_length ht) seed_height (by rw [hw.1,seed_count ht]) hw.2

end Collatz.Rates
