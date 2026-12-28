module

public import Histories.First

/-! Uniform height tails on finite and infinite injective trajectories. Taking a 25th power keeps all constants rational. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def highTerm (x Y i : ℕ) := if Y ≤ U^[i] x then toll (U^[i] x) else 0

lemma high_nn (x Y i : ℕ) : 0 ≤ highTerm x Y i := by
  unfold highTerm
  split <;> simp [toll_nn]

lemma high_bound (hx : x%2=1) (hs : Simple n x) (hy : 0 < y) :
    (y:ℝ) * (∑ i ∈ range n, highTerm x y i)^25 ≤ 256 * 25000^25 := by
  obtain ⟨j,hj,hk⟩ := exists_nat_pow_near (show (1:ℕ) ≤ y from hy) (by decide : 1 < (256:ℕ))
  have h : ∑ i ∈ range n, highTerm x y i ≤ tail n x j := by
    have hc : cutoff j ≤ y := by rw [cutoff,pow_mul]; exact hj
    apply sum_le_sum
    intro i _
    unfold highTerm
    split
    · rename_i hi
      rw [ite_eq_left (hc.trans hi)]
    split <;> simp [toll_nn]
  have hd : 0 ≤ decay := by norm_num [decay]
  have hl := pow_le_pow_left₀ (sum_nonneg fun i _ => high_nn x y i)
    (h.trans (uniform_tail hx hs j)) 25
  have hy' : (y:ℝ) ≤ 256^(j+1) := by exact_mod_cast hk.le
  apply (mul_le_mul hy' hl (pow_nonneg (sum_nonneg fun i _ => high_nn x y i) _) (by positivity)).trans
  have hc : ((256:ℝ) * decay^25)^j ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    norm_num [decay]
  calc
    _ = (256 * 25000^25) * ((256:ℝ)*decay^25)^j := by
      rw [pow_succ,mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hc

lemma high_sum (hx : x%2=1) (he : Escapes x) (y : ℕ) :
    Summable (highTerm x y) := by
  apply summable_of_sum_range_le (c := 25000) (high_nn x y)
  intro n
  apply le_trans _ (path_bound hx (he.simple n))
  apply sum_le_sum
  intro i _
  unfold highTerm
  split <;> simp [toll_nn]

theorem infinite_bound (hx : x%2=1) (he : Escapes x) (hy : 0 < y) :
    (y:ℝ) * (∑' i, highTerm x y i)^25 ≤ 256 * 25000^25 := by
  apply le_of_tendsto (((high_sum hx he y).hasSum.tendsto_sum_nat.pow 25).const_mul (y:ℝ))
  exact Eventually.of_forall fun n => high_bound hx (he.simple n) hy

end
end Collatz.Histories
