module

public import Weights.Birth

/-! Uniform bounds on the difference of two score vectors, including the limiting vector. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates Histories
variable {f g h : ℕ → ℝ}

def normDiff (f g : ℕ → ℝ) := ∑' x, |f x-g x|

lemma norm_triangle (hf : Summable f) (hg : Summable g) (hh : Summable h) :
    normDiff f h ≤ normDiff f g + normDiff g h := by
  unfold normDiff
  rw [← (hf.sub hg).abs.tsum_add (hg.sub hh).abs]
  exact (hf.sub hh).abs.tsum_le_tsum (fun i => abs_sub_le _ _ _) ((hf.sub hg).abs.add (hg.sub hh).abs)

lemma norm_signed (hf : Summable f) (hg : Summable g) :
    (∑' x, f x) - (∑' x, g x) ≤ normDiff f g := by
  rw [← hf.tsum_sub hg]
  exact (hf.sub hg).tsum_le_tsum (fun _ => le_abs_self _) (hf.sub hg).abs

lemma norm_one_step (n : ℕ) :
    normDiff (mass n) (mass (n+1)) = 2*births n + board n - board (n+1) := by
  rw [← variation_balance]
  exact tsum_congr fun x => abs_sub_comm _ _

lemma finite_steps (n d : ℕ) :
    normDiff (mass n) (mass (n+d)) ≤ board n - board (n+d) + 2 * ∑ j ∈ range d, births (j+n) := by
  induction d with
  | zero => simp [normDiff]
  | succ d ih =>
    rw [sum_range_succ,Nat.add_comm d n,← Nat.add_assoc]
    apply (norm_triangle (mass_summable n) (mass_summable (n+d)) (mass_summable _)).trans
    rw [norm_one_step]
    linarith only [ih]

/-- The only choices of the second vector are finite later levels and the limit. -/
def Later (n : ℕ) (f : ℕ → ℝ) := (∃ m > n, f = mass m) ∨ f = Histories.atom

lemma Later.summable {n : ℕ} (h : Later n f) : Summable f := by
  rcases h with ⟨m,_,rfl⟩|rfl
  · exact mass_summable _
  exact atom_summable

lemma norm_control (n : ℕ) (hf : Later n f) :
    board n - (∑' x, f x) ≤ normDiff (mass n) f ∧
    normDiff (mass n) f ≤ board n - (∑' x, f x) + 2 * future n := by
  refine ⟨by rw [board_tsum]; exact norm_signed (mass_summable _) hf.summable,?_⟩
  have h (m : ℕ) (hm : n ≤ m) : normDiff (mass n) (mass m) ≤ board n - board m + 2*future n := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
    apply (finite_steps n d).trans
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      ((future_summable n).sum_le_tsum _ fun j _ => births_nn _) (by norm_num)) _
  rcases hf with ⟨m,hm,rfl⟩|rfl
  · rw [← board_tsum]; exact h m hm.le
  change _ ≤ board n - total + 2*future n
  rw [← add_zero (board n - total + 2*future n)]
  refine ge_of_tendsto (((tendsto_const_nhds.sub board_limit).add_const (2*future n)).add mass_l1) ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (norm_triangle (mass_summable _) (mass_summable _) atom_summable).trans
    (add_le_add_left (h m hm) _)

lemma later_le {n : ℕ} (hf : Later n f)
    (h : ∀ j ≥ n, board (j+1) ≤ board j) : (∑' x, f x) ≤ board (n+1) := by
  have H (m : ℕ) (hm : n < m) : board m ≤ board (n+1) := by
    induction m,hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (h _ (by omega)).trans ih
  rcases hf with ⟨m,hm,rfl⟩|rfl
  · rw [← board_tsum]; exact H m hm
  exact le_of_tendsto board_limit ((eventually_gt_atTop n).mono H)

end
end Collatz.Weights
