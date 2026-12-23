module

public import Collatz.Rates.Measure
public import Collatz.Rates.Ballot
public import Collatz.Rates.Rotations

/-!
# Gluing a suffix onto the forced prefix

Forward survival from a positive join and reverse survival from a
positive endpoint each suffice, even when some centered sums vanish.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {d k t h i : ℕ} {q : ℝ}

noncomputable def launch (d k : ℕ) := ((d*k:ℕ):ℝ) - ((d*k+zeros d:ℕ):ℝ)*slope

noncomputable def finish (t h : ℕ) := ((bar t + h : ℕ):ℝ) - (t:ℝ)*slope

lemma finish_pos (t h : ℕ) : 0 < finish t h := by
  rw [finish,Nat.cast_add]
  linarith [bar_gt t,Nat.cast_nonneg (α := ℝ) h]

lemma finish_le (t h : ℕ) : finish t h ≤ (h:ℝ)+1 := by
  rw [finish,Nat.cast_add]
  linarith [bar_le t]

lemma launch_le (d k : ℕ) : launch d k ≤ ((d*k:ℕ):ℝ) :=
  sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) slope_bias.1.le)

lemma end_height (hf : d*k + zeros d + free d k t = t) (w : Bits (free d k t))
    (hc : d*k + count w = bar t + h) :
    launch d k + height slope 1 w (free d k t) = finish t h := by
  have ht := congrArg (fun i : ℕ => (i:ℝ)) hf
  simp only [Nat.cast_add] at ht
  unfold launch height finish
  rw [← show (d*k+count w:ℕ) = bar t+h from hc]
  push_cast at ht ⊢
  rw [← ht]
  unfold count
  ring

lemma prefix_pattern (w : Bits (free d k t)) {j : ℕ} (hj : j ≤ t) :
    ones (pattern d k t w) j = min j (d*k) + ones w (j-(d*k+zeros d)) :=
  ones_fill w hj

lemma suffix_prefix (hf : d*k + zeros d + free d k t = t) (w : Bits (free d k t))
    (hi : i ≤ free d k t) :
    (d*k+zeros d+i:ℕ)*slope < (ones (pattern d k t w) (d*k+zeros d+i):ℝ) ↔
    0 < launch d k + height slope 1 w i := by
  rw [prefix_pattern w (by omega),min_eq_right (by omega : d*k ≤ d*k+zeros d+i),
    Nat.add_sub_cancel_left,launch,height]
  push_cast
  constructor <;> intro h <;> linarith

/-- Strict inequalities throughout the free part, including the join. -/
theorem safe_suffix (hf : d*k + zeros d + free d k t = t) (w : Bits (free d k t)) :
    Safe (pattern d k t w) ↔
    ∀ i, i ≤ free d k t → 0 < launch d k + height slope 1 w i := by
  rw [safe_iff]
  constructor
  · intro h i hi
    have hr := zeros_pos d
    exact (suffix_prefix hf w hi).mp (h _ (by omega) (by omega))
  intro hp j hj hjt
  by_cases he : d*k+zeros d ≤ j
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le he
    rw [hi]
    exact (suffix_prefix hf w (by omega)).mpr (hp i (by omega))
  rw [prefix_pattern w hjt,show j-(d*k+zeros d) = 0 by omega,ones_zero,Nat.add_zero]
  by_cases hj' : j ≤ d*k
  · rw [min_eq_left hj']
    exact mul_lt_of_lt_one_right (by positivity) slope_bias.2
  rw [min_eq_right (by omega : d*k ≤ j)]
  have h0 := hp 0 (Nat.zero_le _)
  rw [height_zero,add_zero,launch] at h0
  have hh : (j:ℝ) ≤ ((d*k+zeros d:ℕ):ℝ) := by exact_mod_cast (by omega : j ≤ d*k+zeros d)
  exact (mul_le_mul_of_nonneg_right hh slope_bias.1.le).trans_lt (sub_pos.mp h0)

lemma slice_bridge (hf : d*k + zeros d + free d k t = t)
    {w : Bits (free d k t)} (hw : Slice d k t h Safe w) :
    Bridge slope (launch d k) (finish t h) w :=
  ⟨fun i hi => ((safe_suffix hf w).mp hw.2 i hi).le,end_height hf w hw.1⟩

lemma slice_forward (hf : d*k + zeros d + free d k t = t) (ha : 0 < launch d k)
    {w : Bits (free d k t)} (hc : d*k + count w = bar t + h) (hw : Above slope 1 0 w) :
    Slice d k t h Safe w := by
  refine ⟨hc,(safe_suffix hf w).mpr ?_⟩
  intro i hi
  have hh := hw i hi
  linarith

lemma slice_reverse (hf : d*k + zeros d + free d k t = t)
    {w : Bits (free d k t)} (hc : d*k + count w = bar t + h)
    (hw : Above slope (-1) 0 (revBits w)) : Slice d k t h Safe w := by
  refine ⟨hc,(safe_suffix hf w).mpr ?_⟩
  intro i hi
  have hh := hw (free d k t-i) (by omega)
  rw [height_rev w (by omega),Nat.sub_sub_self hi] at hh
  linarith only [hh,end_height hf w hc,finish_pos t h]

lemma bridge_bound (hf : d*k + zeros d + free d k t = t) (h : ℕ) :
    mass slope d k t h Safe * rt (free d k t)^3 ≤
      72 * (((d*k:ℕ):ℝ)+1) * ((h:ℝ)+2) / varBit slope^3 := by
  have hv := varBit_pos slope_bias
  by_cases ha : 0 ≤ launch d k
  · have hp : mass slope d k t h Safe ≤
        prob slope (fun w : Bits (free d k t) => Bridge slope (launch d k) (finish t h) w) :=
      prob_mono slope_bias fun _ hw => slice_bridge hf hw
    refine (mul_le_mul_of_nonneg_right hp (pow_pos (rt_pos _) _).le).trans
      ((ballot slope_bias ha (finish_pos t h).le _).trans ?_)
    have hb := finish_pos t h
    have hh : finish t h+1 ≤ h+2 := by linarith [finish_le t h]
    gcongr
    exact launch_le d k
  have he : mass slope d k t h Safe = 0 :=
    prob_empty slope fun _ hw => ha (above_nonneg (slice_bridge hf hw).1)
  rw [he,zero_mul]
  positivity

end Collatz.Rates
