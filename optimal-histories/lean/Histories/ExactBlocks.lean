module

public import Histories.ObservedCode

/-! The logarithm of the output ratio is exactly an observed coordinate, including for an empty block. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

theorem block_sum (k : ℕ) (t : ℕ × ℕ) :
    ∑ y ∈ block k (row k) (row (k+1)) t, inc (k+1) y = observed (k+1) t := by
  rw [block,visible_eq,sum_filter,reindex,observed]
  apply sum_congr rfl
  intro x hx
  simp only [blockTag_eq hx,(mem_labels.mp hx).1.score_eq,put,eq_comm (a := t)]

theorem readBlock_exact (k : ℕ) (t : ℕ × ℕ) :
    let R := readBlock k (row k) (row (k+1)) t
    (R.1:ℝ) / R.2 = exp (observed (k+1) t) := by
  simp only [readBlock,← block_sum,Nat.cast_prod,Nat.cast_mul,Nat.cast_ofNat,
    ← prod_div_distrib,Real.exp_sum]
  apply prod_congr rfl
  intro y hy
  have hy' := (mem_filter.mp hy).1
  rw [visible_eq] at hy'
  have ho := (mem_rows.mp (mem_active.mp hy').1).2
  rw [← factor_eq ho,read_factor ho]

theorem readBlock_log (k : ℕ) (t : ℕ × ℕ) :
    let R := readBlock k (row k) (row (k+1)) t
    log ((R.1:ℝ) / R.2) = observed (k+1) t := by
  dsimp only
  rw [readBlock_exact,log_exp]

open scoped Topology

theorem executable_recovery :
    Tendsto (fun k => ∑' t,
      |(let R := readBlock k (row k) (row (k+1)) t
        log ((R.1:ℝ) / R.2)) - limitArray t|) atTop (𝓝 0) := by
  simp only [readBlock_log]
  exact (tendsto_add_atTop_iff_nat 1).mpr recovery_l1

end
end Collatz.Histories
