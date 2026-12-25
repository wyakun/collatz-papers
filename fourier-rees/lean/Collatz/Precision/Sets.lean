module

public import Collatz.Precision.Statements

/-!
# Arbitrary sets in the first push-forward question
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

variable {s h p : ℕ} {ε A C τ : ℝ} {d : Law}

theorem by_class (he : 0 < ε) (hs : 0 < s) (hd : d.Valid ε s)
    (hc : ∀ b, b%2 = 1 → |((N p:ℝ)/2) * prob hs d (Endpoint s p b) - 1| ≤ 1)
    (Y : Finset ℕ) (hY : Y ⊆ range (N p)) :
    prob hs d (target s p Y) ≤ 4*Y.card/N p := by
  have hb (b : ℕ) : prob hs d (Endpoint s p b) ≤ 4/(N p:ℝ) := by
    rcases eq_zero_or_pos p with h|hp
    · subst p
      have ho : Endpoint s 0 b = fun _ => True := by
        funext G
        exact eq_true Nat.modEq_one
      rw [ho,prob_all he hs hd]
      norm_num [N]
    by_cases ho : b%2 = 1
    · have hn : (0:ℝ) < N p := by exact_mod_cast N_pos p
      rw [le_div_iff₀ hn]
      linarith [(abs_le.mp (hc b ho)).2]
    rw [endpoint_empty hs d hp ho]
    positivity
  rw [endpoint_sum he hs hd hY]
  refine (sum_le_sum (fun b _ => hb b)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul]
  ring

/-- This implies the requested upper bound with the factor 4s.
Shrinking the width makes it valid at every positive length. -/
theorem rees_one (he : 0 < ε) (hx : Exchange) :
    ∃ v : ℝ, 0 < v ∧ ∀ (s : ℕ) (hs : 0 < s) (d : Law), d.Valid ε s →
      ∀ p : ℕ, (p:ℝ) ≤ v*s → ∀ Y ⊆ range (N p),
        prob hs d (target s p Y) ≤ 4*Y.card/N p ∧
        prob hs d (target s p Y) ≤ 4*s*Y.card/N p := by
  obtain ⟨v,C,hv,hC,ht⟩ := odd he one_pos hx
  obtain ⟨w,hw,hwv,h⟩ := all_lengths hv (ht.and (make_small one_pos one_pos C))
  refine ⟨w,hw,?_⟩
  intro s hs d hd p hps Y hY
  have hc (b : ℕ) (hb : b%2=1) :
      |((N p:ℝ)/2) * prob hs d (Endpoint s p b) - 1| ≤ 1 := by
    rcases eq_zero_or_pos p with h₀|hp
    · subst p
      have ho : Endpoint s 0 b = fun _ => True := funext fun G => eq_true Nat.modEq_one
      rw [ho,prob_all he hs hd]
      norm_num [N]
    obtain ⟨hl,hr⟩ := h _ _ hp hps
    exact (hl hs d hd p hp (hps.trans (mul_le_mul_of_nonneg_right hwv (Nat.cast_nonneg _)))
      b hb).trans hr
  have h₁ := by_class he hs hd hc Y hY
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from hs)
  exact ⟨h₁,h₁.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith : (4:ℝ) ≤ 4*s) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _))⟩

end

end Collatz.Precision
