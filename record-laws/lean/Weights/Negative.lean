module

public import Weights.Killed
public import Weights.CenterUpper

/-! An exponential upper bound strictly below the critical bias. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2

variable {q d : ℝ}

lemma Down.exp_live (H : Down q d) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ n : ℕ,
      prob q (live (1/4) 0 (n := n)) ≤ C * exp (-a*n) := by
  obtain ⟨b,C,r,hb,hC,hr,hu⟩ := H.killed
  let a := -log r/(b:ℝ)
  have ha : 0 < a := div_pos (neg_pos.mpr (log_neg hr.1 hr.2)) (by positivity)
  have he : exp (-a*b) = r := by
    rw [neg_mul,show a*b = -log r from div_mul_cancel₀ _ (by positivity),neg_neg,exp_log hr.1]
  have hm (n : ℕ) (h : ℝ) (hh : 0 ≤ h) :
      prob q (live (1/4) h (n := n)) ≤ exp (-a*((n:ℝ)-b))*Down.V d C h := by
    induction n using Nat.strong_induction_on generalizing h with
    | ind n ih =>
      rcases lt_or_ge n b with hs|hs
      · have hn : (n:ℝ) ≤ b := by exact_mod_cast hs.le
        apply (prob_le_one H.bias _).trans
        apply one_le_mul_of_one_le_of_one_le
          (one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr ha.le) (sub_nonpos.mpr hn)))
        exact hC.trans (le_add_of_nonneg_right (Real.rpow_nonneg hh d))
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
      have ht : exp (-a*((↑(b+k:ℕ):ℝ)-b)) = exp (-a*((k:ℝ)-b))*r := by
        rw [← he,← exp_add,Nat.cast_add]; congr 1; ring
      rw [prob,E_append b k,ht,mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left (hu h hh) (exp_pos _).le)
      rw [← E_mul]
      apply E_mono H.bias
      intro w
      by_cases hw : live (1/4) h w
      · simp only [live_append,hw,true_and,ite_true]
        exact ih k (by omega) _ (flow_nn hh w _)
      simp only [live_append,hw,false_and,ite_false,E_const,mul_zero,le_refl]
  have hp : 0 < C := by linarith
  refine ⟨a,exp (a*b)*C,ha,by positivity,fun n => (hm n 0 le_rfl).trans_eq ?_⟩
  rw [Down.V,Real.zero_rpow H.expn.1.ne',add_zero,mul_sub,neg_mul a (b:ℝ),sub_neg_eq_add,exp_add]
  ring

theorem negative_survival (hq : Bias q) (hi : q < Rates.slope) :
    ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ c : ℝ, 0 ≤ c →
      survive q c n ≤ C * exp (-a*n) := by
  obtain ⟨d,h⟩ := descending hq hi
  obtain ⟨a,C,ha,hC,hu⟩ := h.exp_live
  refine ⟨a,C/q,ha,div_pos hC hq.1,?_⟩
  intro n hn c hc
  rw [div_mul_eq_mul_div,le_div_iff₀ hq.1,mul_comm]
  exact (survive_bits hq hn hc).trans (hu _)

end
end Collatz.Weights
