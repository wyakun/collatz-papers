module

public import Collatz.Barrier.Width

/-!
# The one-sided estimate for arbitrary bounded steps
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

variable {I : Type*} (P : Sample I) (d : I → ℝ) {n : ℕ} {L r x : ℝ}

lemma reduce (hn : 0 < (n:ℝ)) {K a : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (hx : 0 ≤ x)
    (h : n * survive P d n x ≤ envelope n K a L x) :
    survive P d n x ≤ (x+L)*(1/a+K/n*(a+L)) := by
  rw [← mul_le_mul_iff_right₀ hn]
  refine h.trans ?_
  unfold envelope
  calc
    _ ≤ n*(x+L)/a + K*((x+L)*(a+L)) := by gcongr; linarith
    _ = _ := by
      have e : (n:ℝ)*(K/n) = K := by field_simp
      calc
        _ = n*(x+L)/a + n*(K/n)*((x+L)*(a+L)) := by rw [e]
        _ = _ := by ring

theorem survival (hn : 1 ≤ n) (hL : 0 ≤ L) (hr : 0 < r) (hx : 0 ≤ x)
    (hb : ∀ i ∈ P.labels, |d i| ≤ L) (hv : 2*r ≤ variance P d) :
    survive P d n x ≤ (x+L)*factor L r*(1/Real.sqrt n+|P.mean d|) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  obtain ⟨a,K,ha,hK,hν,hpay,he⟩ := width hn' (abs_nonneg _) (mean_abs_le P d hb) hr
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (add_nonneg hx hL))
  by_cases h : x ≤ a+L
  · exact reduce P d (by linarith) hK hL hx
      (envelope_bound P d hK ha hL hb hν hv n hpay x hx h)
  refine (survive_le P d n x).trans ?_
  rw [mul_add,mul_one_div]
  refine le_add_of_le_of_nonneg ((one_le_div ha).mpr (by linarith)) (by positivity)

theorem positive (hn : 1 ≤ n) (hL : 0 ≤ L) (hr : 0 < r)
    (hb : ∀ i ∈ P.labels, |d i| ≤ L) (hv : 2*r ≤ variance P d) :
    survive P d n 0 ≤ L*factor L r*(1/Real.sqrt n+|P.mean d|) := by
  simpa only [zero_add] using survival P d hn hL hr le_rfl hb hv

end

end Collatz.Barrier
