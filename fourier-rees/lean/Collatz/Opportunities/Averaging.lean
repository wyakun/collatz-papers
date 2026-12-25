module

public import Collatz.Opportunities.Mean

/-!
# A fixed-total exponential bound and its separation
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Conditioning Matching Fourier

def offset (c : ℝ) := (1+60*c)/30

def active (a b : ℕ) {m : ℕ} (z : Bits m) (W : Word) :=
  (hits (selected (starts m) (mask z)) (marked (m+1) a b W):ℝ)

def focal (J : Finset ℕ) (m : ℕ) (W : Word) := (hits J (whiteAt m W):ℝ)

def joint (J : Finset ℕ) (a b : ℕ) (γ c : ℝ) {m : ℕ} (z : Bits m) (W : Word) :=
  exp (-offset c + c/30 * focal J m W - 2*γ*active a b z W)

variable {r γ d c p : ℝ} {m s a b : ℕ} {J : Finset ℕ}

lemma Budget.charge (h : Budget r γ d c) (hJ : DisjointPairs (m+1) J)
    (w z : Bits m) (hs : count w + 1 = s) (a b : ℕ) :
    joint J a b γ c z (place w) ≤ exp ((-1 + c * whiteCount s w -
      2*γ*windowsWon a b s w z) / 30) := by
  apply exp_le_exp.mpr
  unfold offset focal active
  linarith only [mul_le_mul_of_nonneg_left (white_comparison hJ w hs) h.gain.le,
    mul_le_mul_of_nonneg_left (mark_comparison w z hs a b) h.pos.le]

/-- Both charges live on exactly the same uniform word. Only the
bounded-order charge also sees the independent mask. -/
theorem Budget.tilt (h : Budget r γ d c) (hp : Bias p) (hr : r ≤ 1-p)
    (hab : (a,b) ≠ (0,0)) (hs : 0 < s+1) (ht : s+1 ≤ m+1)
    (hm : (m:ℝ)*p=s) (hJ : DisjointPairs (m+1) J) :
    (fairSample m).mean (fun z => (sample hs ht).mean (joint J a b γ c z)) ≤
      4*((s:ℝ)+1) := by
  rw [masked hs ht (joint J a b γ c)]
  exact uniform_compare hp hm (by omega) (fun w z => joint J a b γ c z (place w)) _
    (fun _ _ => (exp_pos _).le) (fun _ _ => (exp_pos _).le)
    (fun w hw z => h.charge hJ w z (by rw [hw]) a b)
    (h.all_starts hp hr hab m (s+1))

lemma young_exp (f g D T : ℝ) (hT : 0 < T) : exp (-g) ≤
    T * exp (-f) + exp D / T * exp (-D + f - 2*g) := by
  let y := T * exp (-f)
  let z := exp D / T * exp (-D + f - 2*g)
  have he : y*z = exp (-g)^2 := by
    calc
      y*z = (T*(exp D/T)) * exp (-f) * exp (-D + f - 2*g) := by unfold y z; ring
      _ = _ := by
        rw [mul_div_cancel₀ _ hT.ne',← Real.exp_add,← Real.exp_add,sq,← Real.exp_add]
        congr 1
        ring
  have hy : 0 < y := mul_pos hT (exp_pos _)
  change exp (-g) ≤ y + z
  apply le_of_mul_le_mul_left _ hy
  nlinarith only [he,sq_nonneg (y-exp (-g)),mul_pos hy (exp_pos (-g))]

lemma young_mean (J : Finset ℕ) (a b : ℕ) (γ c : ℝ) (hs : 0 < s+1)
    (ht : s+1 ≤ m+1) {T : ℝ} (hT : 0 < T) (z : Bits m) :
    (sample hs ht).mean (fun W => exp (-γ*active a b z W)) ≤
      T * charge hs ht J (right (m+1) 0 0 1) Precision.δ (c/30) +
      exp (offset c) / T * (sample hs ht).mean (joint J a b γ c z) := by
  rw [charge,Moment.mul_mean,Moment.mul_mean,← Sample.mean_add]
  apply Sample.mean_mono
  intro W _
  have hy := young_exp (c/30*focal J m W) (γ*active a b z W) (offset c) T hT
  rw [← neg_mul,← neg_mul,← mul_assoc] at hy
  exact hy

end

end Collatz.Opportunities
