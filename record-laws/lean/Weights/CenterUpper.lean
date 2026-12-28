module

public import Weights.Splitting

/-! The continuation bound grows only logarithmically with the initial intercept. No finite certificate is used. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates MeasureTheory
open Bridge (decay decay_pos)
variable {n i : ℕ} {M h c q : ℝ} {z : Ω}

def ballotConst := 3/varBit Rates.slope
lemma ballotConst_pos : 0 < ballotConst :=
  div_pos (by norm_num) (varBit_pos slope_bias)

lemma stay_critical (hM : 0 ≤ M) (n : ℕ) :
    stay slope 1 M n ≤ ballotConst * (M+1)*(rt n)⁻¹ := by
  rw [← div_eq_mul_inv,le_div_iff₀ (rt_pos n)]
  exact (stay_upper slope_bias (by norm_num : (1:ℝ)^2=1) hM n).trans_eq
    (by unfold ballotConst; ring)

lemma minimum_split (h M : ℝ) (n : ℕ) :
    prob slope (live (1/4) h (n := n)) ≤ stay slope 1 M n +
      ∑ j ∈ range (n+1), prob slope (low h M (n := j))*stay slope 1 0 (n-j) := by
  apply le_trans _ (add_le_add_right (sum_le_sum fun j hj =>
    bottom_bound (Nat.le_of_lt_succ (mem_range.mp hj)) h M) _)
  let G (w : Bits n) := ∃ j ∈ range (n+1), bottom h M j w
  apply le_trans _ (add_le_add_right (union_prob (range (n+1)) slope_bias
    (fun j => bottom h M j (n := n)) (R := G) fun _ hw => hw) _)
  apply prob_pair slope_bias (Above slope 1 M) G
  intro w hw
  obtain ⟨j,hj,hm⟩ := exists_min_image (range (n+1)) (level w)
    (nonempty_range_iff.mpr (by omega))
  have he (i : ℕ) (hi : i ≤ n) := hm i (mem_range.mpr (Nat.lt_succ_of_le hi))
  rcases le_or_gt (-M) (level w j) with hh|hh
  · left
    intro i hi
    change 0 ≤ M + level w i
    linarith only [hh,he i hi]
  exact .inr ⟨j,hj,hw,hh,he⟩

theorem continuation :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ h : ℝ, 0 ≤ h →
      prob slope (live (1/4) h (n := n)) ≤ C * (1+log (1+h)) * (rt n)⁻¹ := by
  obtain ⟨C,a,hC,ha,H⟩ := low_bound
  have hu := ballotConst_pos
  have ht := total_pos
  let K := C*ballotConst*(16*totalDecay)
  have hk : 0 < K := by unfold K; positivity
  refine ⟨ballotConst*(1+1/a)+K,by positivity,?_⟩
  intro n h hh
  let M := log (1+h)/a
  have hl := log_nonneg (show 1 ≤ 1+h by linarith)
  have hm := div_nonneg hl ha.le
  change 0 ≤ M at hm
  have hp := rt_pos n
  have he : (1+h) * exp (-a*M) = 1 := by
    rw [neg_mul,show a*M = log (1+h) from mul_div_cancel₀ _ ha.ne',
      exp_neg,exp_log (by positivity),mul_inv_cancel₀ (by positivity)]
  have hb (j : ℕ) (_ : j ∈ range (n+1)) :
      prob slope (low h M (n := j)) * stay slope 1 0 (n-j) ≤
      C*ballotConst * (decay j * (rt (n-j))⁻¹) := by
    have h₁ := H j h M hh hm
    rw [mul_assoc C (1+h),he,mul_one] at h₁
    have h₂ := stay_critical (le_refl (0:ℝ)) (n-j)
    have hd := decay_pos j
    exact (mul_le_mul h₁ h₂ (prob_nonneg slope_bias _) (by positivity)).trans_eq (by ring)
  apply (minimum_split h M n).trans
  apply (add_le_add (stay_critical hm n) (sum_le_sum hb)).trans
  rw [← mul_sum]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left (sqrt_conv n)
    (mul_pos hC hu).le) _).trans
  rw [← mul_assoc (C*ballotConst),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  change ballotConst * (log (1+h)/a+1) + K ≤ _
  rw [div_eq_mul_one_div (log (1+h))]
  linarith only [mul_nonneg hu.le (by positivity : 0 ≤ 1/a),
    mul_nonneg hu.le hl,mul_nonneg hk.le hl]

lemma run_live (hn : 0 < n) (hz : z ∈ run n c) : live (1/4) 0 (takeBits n z) := by
  obtain ⟨S,h⟩ := hz
  have hl := actual_live hn h.1
  have hu := hit_time h
  intro j hj hj'
  rw [← front_take hu z,(front_pair hu hj' (takeBits S z)).2]
  exact hl j hj (hj'.trans hu)

lemma beyond_live (hn : 0 < n) (hz : z ∈ run n c) (hi : i ≤ n) :
    live (1/4) (flow 0 (takeBits i z) i) (takeBits (n-i) (shift i z)) := by
  have hl := run_live hn hz
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [take_add] at hl
  rw [Nat.add_sub_cancel_left]
  exact (live_append.mp hl).2

lemma survive_bits (hq : Bias q) (hn : 0 < n) (hc : 0 ≤ c) :
    q * survive q c n ≤ prob q (live (1/4) 0 (n := n)) := by
  rw [← run_mass hq hn hc,← watch_mass hq]
  exact measureReal_mono (fun _ hz => run_live hn hz)

theorem center_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ c : ℝ, 0 ≤ c →
      survive slope c n ≤ C * (rt n)⁻¹ := by
  obtain ⟨C,hC,H⟩ := continuation
  have hs := slope_bias.1
  refine ⟨C/Rates.slope,by positivity,?_⟩
  intro n hn c hc
  rw [div_mul_eq_mul_div,le_div_iff₀ hs,mul_comm]
  exact (survive_bits slope_bias hn hc).trans (by simpa using H n 0 le_rfl)

end
end Collatz.Weights
