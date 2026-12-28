module

public import Histories.Visit
public import Mathlib.Analysis.SpecificLimits.Basic

/-! An absolute tail estimate on every simple segment, uniform in its length and start. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

def cutoff (j : ℕ) : ℕ := 2^(8*j)
def decay : ℝ := 6561/8192
def tail (n x j : ℕ) := ∑ i ∈ range n, if cutoff j ≤ U^[i] x then toll (U^[i] x) else 0

lemma shell_step (hx : x%2 = 1) (hs : Simple n x) (j : ℕ) :
    tail n x j ≤ tail n x (j+1) + 25000*decay^j - 25000*decay^(j+1) := by
  let b : ℝ := 1 / (3 * (cutoff j:ℝ))
  have hb : 0 ≤ b := by unfold b; positivity
  have he : tail n x j - tail n x (j+1) ≤ ∑ _ ∈ low n x (8*(j+1)), b := by
    rw [tail,tail,← sum_sub_distrib,low,sum_filter]
    apply sum_le_sum
    intro i hi
    change (if cutoff j ≤ U^[i] x then _ else _) -
      (if cutoff (j+1) ≤ U^[i] x then _ else _) ≤
        if U^[i] x < cutoff (j+1) then b else 0
    by_cases hu : U^[i] x < cutoff (j+1)
    · rw [ite_eq_left hu,ite_eq_right (not_le.mpr hu),sub_zero]
      split
      · rename_i h
        exact (toll_le _).trans (one_div_le_one_div_of_le
          (by unfold cutoff; positivity) (by gcongr))
      exact hb
    rw [ite_eq_right hu,ite_eq_left (not_lt.mp hu)]
    split
    · exact sub_self _ |>.le
    exact sub_nonpos.mpr (toll_nn _)
  rw [sum_const,nsmul_eq_mul] at he
  have hh := he.trans (mul_le_mul_of_nonneg_right (visit_bound hx hs (j+1)) hb)
  have hm : 70 * rate^(j+1) * b ≤ 25000*decay^j - 25000*decay^(j+1) := by
    have hm' : b = 1 / (3 * (256:ℝ)^j) := by
      unfold b cutoff
      push_cast
      rw [pow_mul]
      norm_num
    rw [hm',pow_succ rate, pow_succ decay, show decay = rate/256 by norm_num [decay,rate],
      div_pow]
    field_simp
    unfold rate
    have h : (0:ℝ) ≤ (6561/32:ℝ)^j := by positivity
    linarith
  linarith only [hh,hm]

lemma cutoff_gt (j : ℕ) : j < cutoff j := by
  have h : 8*j < 2^(8*j) := Nat.lt_two_pow_self
  unfold cutoff
  omega

theorem uniform_tail (hx : x%2 = 1) (hs : Simple n x) (j : ℕ) :
    tail n x j ≤ 25000*decay^j := by
  have hi (d j : ℕ) (hz : tail n x (j+d) = 0) : tail n x j ≤ 25000*decay^j := by
    induction d generalizing j with
    | zero =>
      rw [Nat.add_zero] at hz
      rw [hz,decay]
      positivity
    | succ d ih =>
      rw [show j+d.succ=j+1+d by omega] at hz
      linarith only [ih (j+1) hz,shell_step hx hs j]
  let d := (range n).sup fun i => U^[i] x
  apply hi d j
  apply sum_eq_zero
  intro i h
  have h₁ : U^[i] x ≤ d := le_sup (f := fun i => U^[i] x) h
  exact ite_eq_right (not_le.mpr (lt_of_le_of_lt (h₁.trans (Nat.le_add_left d j))
    (cutoff_gt _)))

lemma path_bound (hx : x%2 = 1) (hs : Simple n x) : cost n x ≤ 25000 := by
  have h : tail n x 0 = cost n x := by
    exact sum_congr rfl fun i _ => ite_eq_left (nat_pos (odd_iter hx i))
  simpa only [h,pow_zero,mul_one] using uniform_tail hx hs 0

theorem small_cost {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ ⦃x n : ℕ⦄, x%2 = 1 → Simple n x →
      (∀ i < n, M ≤ U^[i] x) → cost n x < ε := by
  have ht : Tendsto (fun j : ℕ => (25000:ℝ)*decay^j) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num [decay] : 0 ≤ decay) (by norm_num [decay] : decay < 1)).const_mul 25000
  obtain ⟨j,hj⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨cutoff j,?_⟩
  intro x n hx hs h
  have he : tail n x j = cost n x :=
    sum_congr rfl fun i hi => ite_eq_left (h i (mem_range.mp hi))
  rw [← he]
  exact (uniform_tail hx hs _).trans_lt hj

end
end Collatz.Histories
