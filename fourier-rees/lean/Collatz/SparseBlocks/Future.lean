module

public import Collatz.SparseBlocks.Choice

/-!
# Counting bad totals near an arbitrary integer
-/

@[expose] public section

namespace Collatz.SparseBlocks

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)

noncomputable section

variable {K N u e : ℕ} {k : ℤ} {y : Bits N}

theorem local_count (hn : 2*(tail K+span K+K) ≤ N)
    (q : ℕ) (S : Finset ℕ)
    (h : ∀ a ∈ S, Bad K (u-a) e k y)
    (hw : ∀ a ∈ S, q ≤ a+period K ∧ a ≤ q+period K) :
    (S.card:ℝ) ≤ 4*(period K:ℝ)*(9/10:ℝ)^K := by
  rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
  · rw [card_empty,Nat.cast_zero]
    positivity
  obtain ⟨t,ht⟩ := h a ha
  obtain ⟨z,hz,h'⟩ := neighbors ht hn
  let s := q-period K
  have he : ∑ _ ∈ S, (1:ℝ) ≤
      ∑ j ∈ range (period K*3), BinaryExit.few z (later y t) K (s+j) := by
    apply sum_le_sum_of_injOn (fun b => b-s)
    · intro b hb c hc he
      change b-s=c-s at he
      have := hw b hb
      have := hw c hc
      unfold s at *
      omega
    · intro b hb
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      have := hw c hc
      have := period_pos K
      rw [mem_range]
      unfold s
      omega
    · intro b hb
      have := hw b hb
      have := hw a ha
      have hs : s ≤ b := by unfold s; omega
      rw [Nat.add_sub_of_le hs,BinaryExit.few,ite_eq_left (h' b (by omega) (by omega) (h b hb))]
    exact fun _ _ _ => BinaryExit.few_nn _ _ _ _
  simpa only [sum_const,nsmul_eq_mul,mul_one] using (he.trans (three_periods hz _ _ _))

end

end Collatz.SparseBlocks
