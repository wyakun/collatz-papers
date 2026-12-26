module

public import Records.AllPatterns

/-! Exact lengths 3^n / 2^d, including nonintegral d. Counts and relative probabilities after division by the actual sample size. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

open IntegerWindow

variable {n m j X : ℕ} {D Z d α t R z δ c C : ℝ} {P : Finset ℕ}

lemma Law.relative (h : Law P n m z R δ) (hj : j ≤ m) (w : Bits j) :
    |(N j:ℝ)*(portion P n w).card/P.card - 1| ≤ 3*(R*err n) := by
  have hall : |(P.card:ℝ)-z| ≤ R*z*err n := by
    simpa only [portion_zero,N,pow_zero,Nat.cast_one,one_mul] using
      h.approx 0 (Nat.zero_le m) (fun _ => false)
  have hh := quotient (p := 1) (q := 1) (x := (N j:ℝ)*(portion P n w).card)
    (y := (P.card:ℝ)) zero_le_one zero_lt_one h.pos (mul_nonneg h.const.le (err_nonneg n))
    (by rw [one_mul,mul_right_comm]; exact h.approx j hj w)
    (by rw [one_mul,mul_right_comm]; exact hall) (by linarith only [h.count.1])
  simpa only [div_one,mul_one] using hh

def short (n : ℕ) (Z d : ℝ) : Request := ⟨Z,3^n/2^d,0,0,[]⟩

lemma short_valid (hz : 0 ≤ Z) : (short n Z d).Valid α D n := by
  refine ⟨hz, ?_, by simp [short], by simp [short], by simp [short]⟩
  change 0 < (3:ℝ)^n/2^d
  positivity

lemma short_need (hd : 0 ≤ d) :
    (short n Z d).need n (m+1) = m+1+d := by
  have he : log 3/log 2*n - log ((3:ℝ)^n/2^d)/log 2 = d := by
    rw [log_div (by positivity) (by positivity),log_pow,log_rpow (by norm_num)]
    have := log2
    field_simp
    ring
  simp [Request.need,short,width,he,max_eq_right hd]

lemma short_price (n : ℕ) (Z d : ℝ) : (short n Z d).price 0 = 1 := by
  simp [Request.price,short,K,M,N,width]

lemma mem_short (hn : 0 < n) :
    X ∈ sample (short n Z d) D n t ↔
    time n X ∈ Band.slots D n ∧ (Z ≤ X ∧ (X:ℝ) < Z+3^n/2^d) ∧ retained n t X := by
  rw [mem_sample hn]
  simp [Request.accepts,short,digits,M,Nat.modEq_one]

lemma short_count (h : Law P n m (3^n/2^d*Band.density D n t) R δ)
    (hb : Band.Bounds D c C t n) :
    (2*c/3)*(Band.size n/2^d) ≤ P.card ∧
    (P.card:ℝ) ≤ (4*C/3)*(Band.size n/2^d) := by
  have he (b : ℝ) : (3^n/2^d:ℝ)*(b*Band.densityScale n) = b*(Band.size n/2^d) := by
    unfold Band.densityScale
    field_simp
  have hl := mul_le_mul_of_nonneg_left hb.lo (show (0:ℝ) ≤ 3^n/2^d by positivity)
  have hu := mul_le_mul_of_nonneg_left hb.hi (show (0:ℝ) ≤ 3^n/2^d by positivity)
  rw [he] at hl hu
  constructor
  · apply le_trans _ h.count.1
    linarith only [hl]
  apply h.count.2.trans
  linarith only [hu]

end Starts

end
end Collatz.B2
