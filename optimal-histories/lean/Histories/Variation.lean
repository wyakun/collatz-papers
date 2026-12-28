module

public import Histories.Budget
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Summable variation on the countable set of starts. The variation of each coordinate gives a summable envelope. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def changeAt (n x : ℕ) := |mass (n+1) x - mass n x|
def variation (n : ℕ) := ∑' x, changeAt n x
def envelope (x : ℕ) := ∑' n, changeAt n x
def upper (n : ℕ) := board n - log (4/3) + 28*size n

lemma mass_summable (n : ℕ) : Summable (mass n) :=
  summable_of_ne_finset_zero (s := labels n) fun _ hx => mass_out hx

theorem board_tsum (n : ℕ) : board n = ∑' x, mass n x := by
  rw [board_eq,tsum_eq_sum (s := labels n) (fun _ hx => mass_out hx)]
  exact sum_congr rfl fun _ hx => (mass_eq hx).symm

lemma board_nn (n : ℕ) : 0 ≤ board n := by
  rw [board_tsum]; exact tsum_nonneg (mass_nn n)

lemma change_nn (n x : ℕ) : 0 ≤ changeAt n x := abs_nonneg _
lemma variation_nn (n : ℕ) : 0 ≤ variation n := tsum_nonneg (change_nn _)

lemma changes_summable (n : ℕ) : Summable (changeAt n) :=
  ((mass_summable (n+1)).sub (mass_summable n)).abs

lemma change_identity (n x : ℕ) :
    changeAt n x = 2*(if x ∈ fresh n then score (n+1) x else 0) +
      mass n x - mass (n+1) x := by
  by_cases hx : x ∈ labels n
  · have h : x ∉ fresh n := fun h' => (Finset.mem_sdiff.mp h').2 hx
    rw [changeAt,abs_of_nonpos (sub_nonpos.mpr (old_decrease hx)),ite_eq_right h]
    ring
  rw [changeAt, mass_out hx, sub_zero, abs_of_nonneg (mass_nn _ _)]
  simp only [fresh,Finset.mem_sdiff,hx,not_false_eq_true,and_true,mass]
  ring

theorem variation_balance (n : ℕ) :
    variation n = 2*births n + board n - board (n+1) := by
  let f := fun x => if x ∈ fresh n then score (n+1) x else 0
  have hs : Summable f := summable_of_ne_finset_zero (s := fresh n)
    (fun _ h => ite_eq_right h)
  have ht : ∑' x, f x = births n := by
    rw [tsum_eq_sum (s := fresh n) (fun _ h => ite_eq_right h)]
    exact sum_congr rfl fun _ h => ite_eq_left h
  have he : changeAt n = fun x => 2*f x + mass n x - mass (n+1) x :=
    funext (change_identity n)
  rw [variation,he, ((hs.mul_left 2).add (mass_summable n)).tsum_sub (mass_summable (n+1)),
    (hs.mul_left 2).tsum_add (mass_summable n),hs.tsum_mul_left,ht,← board_tsum,← board_tsum]

lemma board_step (n : ℕ) : board (n+1) ≤ board n + births n := by
  have h : board (n+1) - board n ≤ variation n := by
    rw [board_tsum, board_tsum,← (mass_summable (n+1)).tsum_sub (mass_summable n)]
    exact Summable.tsum_le_tsum (fun _ => le_abs_self _)
      ((mass_summable (n+1)).sub (mass_summable n)) (changes_summable n)
  linarith only [h,variation_balance n]

theorem upper_decreases (hn : 0 < n) : upper (n+1) < upper n := by
  unfold upper
  linarith only [strict_budget hn, board_step n]

lemma variation_tail (hn : 0 < n) (m : ℕ) :
    (∑ k ∈ range m, variation (n+k)) + board (n+m) + 56*size (n+m) ≤
      board n + 56*size n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,← Nat.add_assoc]
    linarith only [ih,strict_budget (show 0 < n+m by omega),variation_balance (n+m)]

theorem summable_variation : Summable variation := by
  rw [← summable_nat_add_iff 1]
  apply summable_of_sum_range_le (c := board 1 + 56 * size 1) (fun _ => variation_nn _)
  intro m
  simp only [Nat.add_comm _ 1]
  linarith only [variation_tail (by decide : 0 < 1) m, board_nn (1+m),size_nn (1+m)]

theorem summable_changes : Summable (fun p : ℕ × ℕ => changeAt p.1 p.2) :=
  (summable_prod_of_nonneg (fun _ => change_nn _ _)).mpr
    ⟨changes_summable,summable_variation⟩

theorem envelope_summable : Summable envelope :=
  ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => changeAt p.2 p.1)
    (fun _ => change_nn _ _)).mp summable_changes.prod_symm).2

lemma mass_zero (x : ℕ) : mass 0 x = 0 := by
  apply mass_out
  exact fun h => (Nat.lt_irrefl 0) (mem_labels.mp h).1.depth

theorem mass_envelope (n x : ℕ) : mass n x ≤ envelope x := by
  have hs := ((summable_prod_of_nonneg (f := fun p : ℕ × ℕ => changeAt p.2 p.1)
    (fun _ => change_nn _ _)).mp summable_changes.prod_symm).1 x
  refine le_trans ?_ (hs.sum_le_tsum (range n) (fun _ _ => change_nn _ _))
  calc
    _ = ∑ i ∈ range n, (mass (i+1) x - mass i x) := by
      rw [sum_range_sub (fun i => mass i x),mass_zero,sub_zero]
    _ ≤ _ := sum_le_sum fun _ _ => le_abs_self _

end
end Collatz.Histories
