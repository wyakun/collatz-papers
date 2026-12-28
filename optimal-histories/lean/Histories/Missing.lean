module

public import Histories.Accounting

/-! A one-sided error bound. Total future arrivals pay for all limiting atoms absent from the current table, uniformly over subsets. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def unseen (n x : ℕ) := if x ∈ labels n then 0 else atom x
def missing (n : ℕ) := ∑' x, unseen n x

lemma unseen_nn (n x : ℕ) : 0 ≤ unseen n x := by
  unfold unseen
  split <;> simp [atom_nn]

lemma unseen_summable (n : ℕ) : Summable (unseen n) :=
  Summable.of_nonneg_of_le (unseen_nn n) (fun x => by
    unfold unseen; split <;> simp [atom_nn]) atom_summable

lemma finite_increase (k : ℕ) (S : Finset ℕ) :
    ∑ x ∈ S, mass (k+1) x ≤ (∑ x ∈ S, mass k x) + births k := by
  have hs : ∑ x ∈ S, (if x ∈ fresh k then score (k+1) x else 0) ≤ births k := by
    rw [← sum_filter,births]
    exact sum_le_sum_of_subset_of_nonneg (fun _ hx => (mem_filter.mp hx).2)
      (fun _ _ _ => score_nn _ _)
  apply le_trans _ (add_le_add_right hs _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have h : mass (k+1) x - mass k x ≤ changeAt k x := le_abs_self _
  rw [change_identity] at h
  linarith only [h]

lemma finite_future (n d : ℕ) (S : Finset ℕ) :
    ∑ x ∈ S, mass (n+d) x ≤ (∑ x ∈ S, mass n x) + ∑ j ∈ range d, births (n+j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,← Nat.add_assoc,← add_assoc]
    exact (finite_increase (n+d) _).trans (add_le_add_left ih _)

theorem finite_gain (n : ℕ) (S : Finset ℕ) :
    ∑ x ∈ S, atom x ≤ (∑ x ∈ S, mass n x) + ∑' j, births (n+j) := by
  apply le_of_tendsto ((tendsto_add_atTop_iff_nat n).mpr
    (tendsto_finsetSum S (fun x _ => mass_limit x)))
  have hs : Summable (fun j => births (n+j)) := by
    simpa only [Nat.add_comm _ n] using ((summable_nat_add_iff n).mpr summable_births)
  refine Eventually.of_forall fun d => ?_
  rw [Nat.add_comm d n]
  exact (finite_future _ _ _).trans (add_le_add_right
    (hs.sum_le_tsum _ fun _ _ => births_nn _) _)

theorem missing_le (n : ℕ) : missing n ≤ ∑' j, births (n+j) := by
  apply (unseen_summable n).tsum_le_of_sum_le
  intro S
  have h := finite_gain n (S.filter fun x => x ∉ labels n)
  rw [sum_eq_zero (s := S.filter fun x => x ∉ labels n) (f := mass n)
    (fun x hx => mass_out (mem_filter.mp hx).2),zero_add,sum_filter] at h
  simpa [unseen,ite_not] using h

theorem missing_lt (hn : 0 < n) : missing n < 27 * size n :=
  (missing_le _).trans_lt (tail_bound hn)

lemma error_atom (hn : 0 < n) (x : ℕ) :
    |mass n x - atom x| = mass n x - atom x + 2 * unseen n x := by
  by_cases h : x ∈ labels n
  · simp [mass_eq h,unseen,h,abs_of_nonneg (sub_nonneg.mpr (atom_le x hn))]
  rw [unseen,ite_eq_right h,mass_out h,zero_sub,abs_neg,abs_of_nonneg (atom_nn _)]
  ring

theorem error_identity (hn : 0 < n) :
    ∑' x, |mass n x - atom x| = board n - total + 2 * missing n := by
  rw [board_tsum,total,missing,← (mass_summable n).tsum_sub atom_summable,
    ← (unseen_summable n).tsum_mul_left,← ((mass_summable n).sub atom_summable).tsum_add
      ((unseen_summable n).mul_left 2)]
  exact tsum_congr (error_atom hn)

end
end Collatz.Histories
