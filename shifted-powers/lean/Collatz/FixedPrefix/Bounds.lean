module

public import Collatz.FixedPrefix.Weights

/-!
# A bound uniform over prefixes of length at most half the observation time
-/

@[expose] public section

namespace Collatz.FixedPrefix

open Finset Classical Powers Rates SquareProfile SquareProfile.Condition Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {n m t h : ℕ}

theorem after_join (ht : n ≤ t) (ha : 0 ≤ start n m) (h : ℕ) :
    tilted safe n m t h * rt (t-n)^3 ≤
      72 * (start n m+1) * ((h:ℝ)+2) / varBit slope^3 := by
  have hb : tilted safe n m t h ≤
      prob slope (fun w : Bits (t-n) => Rates.Bridge slope (start n m) (finish t h) w) := by
    apply prob_mono slope_bias
    intro w hw
    refine ⟨fun i hi => (hw.2 i hi).le,?_⟩
    have hm := (match_count ht w).mp hw.1
    rw [rise_ofFn] at hm
    change (1:ℝ) * ((count w:ℝ) - ((t-n:ℕ):ℝ)*slope) = _ at hm
    rw [height,← show count w = ones w (t-n) from rfl,hm]
    ring
  have hv := varBit_pos slope_bias
  apply (mul_le_mul_of_nonneg_right hb (pow_pos (rt_pos _) _).le).trans
  apply (ballot slope_bias ha (finish_pos _ _).le _).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (by linarith [finish_le t h]) (by positivity)

lemma dilate (ht : 2*n ≤ t) : Real.sqrt t ≤ 2*rt (t-n) := by
  have hn : (t:ℝ) ≤ 4*((t-n:ℕ)+1:ℝ) := by
    exact_mod_cast (by omega : t ≤ 4*((t-n)+1))
  nlinarith [rt_pos (t-n),rt_sq (t-n),Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) t)]

theorem uniform_safe (ht : 2*n ≤ t) (hm : m ≤ n) (ha : 0 ≤ start n m) (h : ℕ) :
    Real.sqrt t ^ 3 * tilted safe n m t h ≤
      576 / varBit slope^3 * ((n:ℝ)+1) * ((h:ℝ)+2) := by
  have hv := varBit_pos slope_bias
  have hlo : start n m ≤ n := (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _)
    slope_bias.1.le)).trans (Nat.cast_le.mpr hm)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (dilate ht) 3)
    (tilted_nonneg _ _ _ _ _)).trans
  have hb := after_join (show n ≤ t by omega) ha h
  calc
    _ = 8 * (tilted safe n m t h * rt (t-n)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = 576 / varBit slope^3 * (start n m+1) * ((h:ℝ)+2) := by ring
    _ ≤ _ := by gcongr

lemma tilt_bound (c : Condition) (hm : m ≤ n) (ha : c = safe → 0 ≤ start n m) :
    ∃ C : ℝ, ∀ t, 2*n ≤ t → ∀ h,
      Real.sqrt t ^ power c * tilted c n m t h ≤ C * poly h := by
  have hv := varBit_pos slope_bias
  cases c with
  | safe =>
    refine ⟨576 / varBit slope^3 * ((n:ℝ)+1) * 2,fun t ht h => ?_⟩
    apply (uniform_safe ht hm (ha rfl) h).trans
    rw [mul_assoc _ 2]
    exact mul_le_mul_of_nonneg_left (by unfold poly; nlinarith [Nat.cast_nonneg (α := ℝ) h])
      (by positivity)
  | high =>
    refine ⟨2 * (1 / varBit slope),fun t ht h => ?_⟩
    have hb := Line.atom_upper regular_standard (t-n) (finish t h-start n m)
    change standard.atom slope (t-n) (finish t h-start n m) * rt (t-n) ≤
      1 / varBit slope at hb
    rw [← as_atom (by omega : n ≤ t)] at hb
    rw [power,pow_one]
    apply (mul_le_mul_of_nonneg_right (dilate ht) (tilted_nonneg _ _ _ _ _)).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (poly_one h))
    rw [mul_assoc,mul_comm (rt _)]
    exact mul_le_mul_of_nonneg_left hb (by norm_num)

end

end Collatz.FixedPrefix
