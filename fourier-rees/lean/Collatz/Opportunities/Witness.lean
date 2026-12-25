module

public import Collatz.Opportunities.Pattern

/-!
# Joint probabilities of the prescribed words
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Rees Precision

def floorMass (r : ℝ) := r^30 * (1/2:ℝ)^30

variable {r p : ℝ} {i l a b : ℕ}

lemma fair_word (w : Bits 30) : wt (1/2) w = (1/2:ℝ)^30 := by
  rw [wt,show (1:ℝ) - 1/2 = 1/2 by norm_num,← pow_add,Nat.add_sub_of_le (count_le w)]

lemma word_bound (hr : 0 ≤ r) (h₁ : r ≤ p) (h₀ : r ≤ 1-p) (w : Bits 30) :
    r^30 ≤ wt p w := by
  have hh := mul_le_mul (pow_le_pow_left₀ hr h₁ (count w))
    (pow_le_pow_left₀ hr h₀ (30-count w)) (pow_nonneg hr _) (pow_nonneg (hr.trans h₁) _)
  rw [← pow_add,Nat.add_sub_of_le (count_le w)] at hh
  exact hh

lemma rare_word (hp : Bias p) (hr : 0 ≤ r) (h₀ : r ≤ 1-p) (w : Bits 30)
    (hw : count w = 1) : p * r^30 ≤ wt p w := by
  rw [wt,hw,pow_one]
  apply mul_le_mul_of_nonneg_left _ hp.1.le
  exact (pow_le_pow_of_le_one hr (by linarith [hp.1]) (by decide : 30-1 ≤ 30)).trans
    (pow_le_pow_left₀ hr h₀ _)

def mark (a b i l : ℕ) (w z : Bits 30) := flag (hasMark a b i l w z)

lemma mark_nn (hp : Bias p) (a b i l : ℕ) : 0 ≤ pair p (mark a b i l) :=
  (pair_const (n := 30) p 0).symm.le.trans (pair_mono hp fun _ _ => flag_nn _)

theorem sparse_win (hp : Bias p) (hr : 0 ≤ r) (h₀ : r ≤ 1-p)
    (hab : (a,b) ≠ (0,0)) (hi : 29 ≤ i) (ho : ¬(2:ℤ) ∣ deltaW i l) :
    p * floorMass r ≤ pair p (mark a b i l) := by
  obtain ⟨w,hc,hw⟩ := sparse_trial hab hi ho
  rw [floorMass,← mul_assoc,← fair_word w]
  apply le_trans _ (pair_cost hp (f := mark a b i l) (fun _ _ => flag_nn _) (yes hw).ge)
  exact mul_le_mul_of_nonneg_right (rare_word hp hr h₀ _ hc) (wt_pos fair w).le

theorem compact_win (hp : Bias p) (hr : 0 ≤ r) (h₁ : r ≤ p) (h₀ : r ≤ 1-p)
    (hab : (a,b) ≠ (0,0)) (h : δ < x i l) :
    floorMass r ≤ pair p (mark a b i l) := by
  obtain ⟨w,hw⟩ := compact_trial hab h
  rw [floorMass,← fair_word w]
  apply le_trans _ (pair_cost hp (f := mark a b i l) (fun _ _ => flag_nn _) (yes hw).ge)
  exact mul_le_mul_of_nonneg_right (word_bound hr h₁ h₀ w) (wt_pos fair w).le

end

end Collatz.Opportunities
