module

public import Collatz.Reversal.Iterate

/-!
# The suffix read from its endpoint
-/

@[expose] public section

namespace Collatz.Reversal

open Finset Classical Filter Topology Powers Rates Fluctuations Real

noncomputable section

variable {d k t h : ℕ}

lemma flip_height {n i : ℕ} (w : Bits n) (hi : i ≤ n) :
    height slope 1 (revBits w) i = height slope 1 w n - height slope 1 w (n-i) := by
  have hh := height_rev (e := 1) (q := slope) w hi
  simp only [height,neg_one_mul,one_mul] at hh ⊢
  linarith

theorem reversed (hf : d*k + zeros d + free d k t = t)
    (w : Bits (free d k t)) (hc : d*k+count w=bar t+h) :
    Safe (pattern d k t w) ↔ Below (finish t h) (revBits w) := by
  rw [safe_suffix hf]
  have hh := end_height hf w hc
  constructor
  · intro hw i hi
    rw [flip_height w hi]
    linarith only [hh,hw (free d k t-i) (by omega)]
  intro hw i hi
  have hv := hw (free d k t-i) (by omega)
  rw [flip_height w (by omega),Nat.sub_sub_self hi] at hv
  linarith only [hv,hh]

lemma needed (hf : d*k + zeros d + free d k t = t) (ht : bar t + (zeros d+h) ≤ t)
    (w : Bits (free d k t)) :
    d*k+count w = bar t+h ↔ zc w = Fluctuations.target (zeros d+h) t := by
  have := count_le w
  unfold zc Fluctuations.target
  omega

theorem safe_mass (hf : d*k + zeros d + free d k t = t) (ht : bar t + (zeros d+h) ≤ t)
    (q : ℝ) :
    mass q d k t h Safe =
    crossFree q (finish t h) (Fluctuations.target (zeros d+h) t) (free d k t) := by
  rw [crossFree,← prob_rev]
  apply prob_congr
  intro w
  have he : zc (revBits w) = zc w := by simp [zc,count_rev]
  rw [Slice,he,← needed hf ht w]
  exact and_congr_right fun hc => reversed hf w hc

theorem high_mass (hf : d*k + zeros d + free d k t = t) (ht : bar t + (zeros d+h) ≤ t)
    (q : ℝ) :
    mass q d k t h High =
    hit q (Fluctuations.target (zeros d+h) t) (free d k t) := by
  apply prob_congr
  intro w
  rw [Slice,high_iff,count_pattern hf,← needed hf ht w]
  exact and_iff_left_of_imp fun he => by omega

end

end Collatz.Reversal
