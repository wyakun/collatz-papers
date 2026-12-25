module

public import Collatz.Matching.Rank

/-!
# Identifying the changed rank of a schedule
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

variable {W : Word} {s S j : ℕ}

/-- In the forward orientation the unique one moves one place to the right. -/
def Forward (W : Word) (j : ℕ) := j ∈ W ∧ j+1 ∉ W

lemma moved_rank (h : Forward W j) : rank (turn j W) (j+1) = rank W j := by
  have hn : j ∉ turn j W := fun e => h.2 (turn_left.mp e)
  have he : (turn j W).filter (· < j+1) = (turn j W).filter (· < j) := by
    ext k
    simp only [mem_filter]
    refine and_congr_right fun hk => ?_
    have hne : k ≠ j := fun e => hn (e ▸ hk)
    omega
  rw [← rank_same (j := j) (W := W)]
  unfold rank
  rw [he]

lemma unmoved (hw : W ∈ words s S) (hj : Free S j)
    (h : Forward W j) {i : ℕ} (hi : i < s) (hne : i ≠ rank W j) :
    (schedule S (turn j W)).E i = (schedule S W).E i := by
  have hm := listed hw hi
  have h₁ : (schedule S W).E i ≠ j := by
    intro he
    exact hne ((rank_at hw hi).symm.trans (congrArg (rank W) he))
  have h₂ : (schedule S W).E i ≠ j+1 := fun he => h.2 (he ▸ hm)
  have e := (rank_mem (kept hj hw) ((turn_other h₁ h₂).mpr hm)).2
  rw [rank_turn h₂,rank_at hw hi] at e
  exact e

theorem forward_swap (hw : W ∈ words s S) (hj : Free S j) (h : Forward W j) :
    Schedule.Swap (schedule S W) (schedule S (turn j W)) s (rank W j) := by
  obtain ⟨h₁,h₂⟩ := rank_mem hw h.1
  have h₃ := (rank_mem (kept hj hw) (turn_right.mpr h.1)).2
  rw [moved_rank h] at h₃
  exact ⟨h₁,(terminal (kept hj hw)).trans (terminal hw).symm,
    by rw [h₂,h₃],fun _ hi he => unmoved hw hj h hi he⟩

end

end Collatz.Matching
