module

public import Histories.Representative
public import Histories.Sandwich

/-! Equivalences for the full finite layer. Inactive rows contribute zero to both moments. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

/-- Both optimizations range over actual starts and include the empty history. -/
theorem maxima (hy : y%2=1) (n : ℕ) :
    IsGreatest {a | ∃ x k, x%2=1 ∧ k ≤ n ∧ U^[k] x = y ∧ bias k x = a} (table n y) ∧
    IsGreatest {a | ∃ x k, x%2=1 ∧ k ≤ n ∧ U^[k] x = y ∧ cost k x = a} (value n y) := by
  refine ⟨⟨table_best hy n,?_⟩,⟨value_best hy n,?_⟩⟩
  · rintro _ ⟨x,k,hx,hk,rfl,rfl⟩
    exact (actual hx k).le_table hk
  · rintro _ ⟨x,k,hx,hk,rfl,rfl⟩
    exact cost_le hx hk

theorem displayed_iff : x ∈ labels n ↔ Win n x ∧ x < 2^(dur n x+1) := by
  rw [mem_labels]
  exact and_congr_right fun h => least_iff h.1 _

theorem label_interval (ha : x ∈ labels a) (hb : x ∈ labels b) (h₁ : a ≤ n) (h₂ : n ≤ b) :
    x ∈ labels n := by
  induction n, h₁ using Nat.le_induction with
  | base => exact ha
  | succ k hk ih =>
    exact next_in (ih (by omega)) (win_prefix_le (mem_labels.mp hb).1 (by omega) h₂)

theorem jump_inactive (hy : y ∈ rows n) (ha : y ∉ active n) : jump n y = 0 := by
  have ho := (mem_rows.mp hy).2
  exact le_antisymm (le_of_not_gt fun h => ha (mem_active.mpr
    ⟨hy,(inc_pos_iff ho).mpr h⟩)) (jump_nn ho n)

theorem mean_full (n : ℕ) : meanJump n = (∑ y ∈ rows n, jump n y) / (3:ℝ)^n := by
  rw [meanJump,sum_subset (active_subset n) (fun _ hy ha => jump_inactive hy ha)]

theorem moment_full (n : ℕ) :
    moment n = (∑ y ∈ rows n, jump n y ^ ((3:ℝ)/2)) / (3:ℝ)^n := by
  have h (y : ℕ) (hy : y ∈ rows n) : power (jump n y) = jump n y ^ ((3:ℝ)/2) := by
    rw [power,sqrt_eq_rpow,show (3:ℝ)/2=1+1/2 by norm_num,
      rpow_add_of_nonneg (jump_nn (mem_rows.mp hy).2 _) (by norm_num) (by norm_num),rpow_one]
  have he : ∑ y ∈ active n, power (jump n y) = ∑ y ∈ rows n, power (jump n y) := by
    apply sum_subset (active_subset n)
    intro y hy ha
    simp [jump_inactive hy ha,power]
  rw [moment,he,sum_congr rfl h]

theorem size_full (n : ℕ) :
    size n = ((∑ y ∈ rows n, jump n y ^ ((3:ℝ)/2)) / (3:ℝ)^n) ^ ((2:ℝ)/3) := by
  rw [size,moment_full]

end
end Collatz.Histories
