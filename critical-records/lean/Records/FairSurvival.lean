module

public import Records.FairDrift

/-! Exponential survival of the killed affine recursion in shortcut time and the deterministic implication from a later record. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {h H : ℝ} {n k X : ℕ}

def gamma := -log contraction/32

lemma gamma_pos : 0 < gamma :=
  div_pos (neg_pos.mpr (log_neg contraction_pos contraction_lt)) (by norm_num)

lemma gamma_eq : exp (-gamma*32) = contraction := by
  rw [show -gamma*32 = log contraction by unfold gamma; ring,exp_log contraction_pos]

lemma use_block (h : ℝ) (k : ℕ) :
    prob (1/2) (live (1/4) h (n := 32+k)) =
      E (1/2) (fun w : Bits 32 => if live (1/4) h w then
        prob (1/2) (live (1/4) (flow h w 32) (n := k)) else 0) := by
  rw [prob,E_append 32 k]
  apply E_congr
  intro w
  by_cases hw : live (1/4) h w
  · simp only [live_append,hw,true_and,ite_true,prob]
  simp only [live_append,hw,false_and,ite_false,E_const]

theorem fair_survival (n : ℕ) (hh : 0 ≤ h) :
    prob (1/2) (live (1/4) h (n := n)) ≤ exp (-gamma*(n-32:ℝ))*reserve h := by
  induction n using Nat.strong_induction_on generalizing h with
  | ind n ih =>
    rcases lt_or_ge n 32 with hs|hs
    · have hn : (n:ℝ) ≤ 32 := by exact_mod_cast hs.le
      apply (prob_le_one fair_bias _).trans
      have he := Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos
        (neg_nonpos.mpr gamma_pos.le) (sub_nonpos.mpr hn))
      exact one_le_mul_of_one_le_of_one_le he (by unfold reserve; linarith [Real.sqrt_nonneg h])
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
    rw [use_block]

    let a := exp (-gamma*(k-32:ℝ))
    have he : exp (-gamma*((↑(32+k:ℕ):ℝ)-32)) = a*contraction := by
      unfold a
      rw [← gamma_eq,← exp_add,Nat.cast_add,Nat.cast_ofNat]
      congr 1
      ring
    rw [he,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (killed hh) (show 0 ≤ a from (exp_pos _).le))
    rw [← E_mul]
    apply E_mono fair_bias
    intro w
    split
    · exact ih k (by omega) (flow_nn hh w 32)
    rw [mul_zero]

lemma first_odd (hx : X%2=1) (h : ℝ) :
    flow h (bits X 1) 1 = (3*h+1)/2 := by
  norm_num [flow,input,bits,hx]

lemma continue_live {t : ℝ} (hk : 0 < k) (hr : retained (n+k) t X) :
    live (1/4) (intercept n X) (bits (U^[n] X) (time k (U^[n] X))) := by
  have hx := hr.1
  have hn : 0 < n+k := by omega
  have he := actual_live hn ((actual_at hn hx).mpr hr)
  rw [time_add,append_bits,(time_data hx n).1] at he
  exact (live_append.mp he).2

lemma live_forced {t : ℝ} (hk : 0 < k) (hr : retained (n+k) t X)
    (hH : 1 ≤ H) (hb : intercept n X ≤ H) :
    live (1/4) (2*H) (future n (k-1) X) := by
  have hh := continue_live hk hr
  have hx := odd_iter hr.1 n
  have he : 1+(k-1) ≤ time k (U^[n] X) := by have := time_ge hx k; omega
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le he
  rw [hj,append_bits] at hh
  have h₁ := (live_append.mp hh).1
  rw [append_bits] at h₁
  have h₂ := (live_append.mp h₁).2
  rw [first_odd hx] at h₂
  exact live_mono (by linarith : (3*intercept n X+1)/2 ≤ 2*H) h₂

end Starts

end
end Collatz.B2
