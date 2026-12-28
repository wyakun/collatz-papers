module

public import Histories.Sandwich

/-! Exact accounting for arrivals and total variation, including the first layer. The loss is the fall in mass on the old support. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def loss (n : ℕ) := ∑ x ∈ labels n, (mass n x - mass (n+1) x)

lemma loss_nn (n : ℕ) : 0 ≤ loss n :=
  sum_nonneg fun _ hx => sub_nonneg.mpr (old_decrease hx)

lemma births_nn (n : ℕ) : 0 ≤ births n :=
  sum_nonneg fun x _ => score_nn _ x

lemma change_split (n x : ℕ) :
    changeAt n x = (if x ∈ fresh n then score (n+1) x else 0) +
      if x ∈ labels n then mass n x - mass (n+1) x else 0 := by
  by_cases hx : x ∈ labels n
  · have h : x ∉ fresh n := fun h' => (Finset.mem_sdiff.mp h').2 hx
    rw [changeAt,abs_of_nonpos (sub_nonpos.mpr (old_decrease hx)),ite_eq_right h,
      ite_eq_left hx]
    ring
  rw [changeAt,mass_out hx,sub_zero,abs_of_nonneg (mass_nn _ _)]
  simp [fresh,hx,mass]

theorem variation_split (n : ℕ) : variation n = births n + loss n := by
  let f := fun x => if x ∈ fresh n then score (n+1) x else 0
  let g := fun x => if x ∈ labels n then mass n x - mass (n+1) x else 0
  have hf : Summable f := summable_of_ne_finset_zero (s := fresh n)
    (fun _ h => ite_eq_right h)
  have hg : Summable g := summable_of_ne_finset_zero (s := labels n)
    (fun _ h => ite_eq_right h)
  have he : changeAt n = fun x => f x + g x := funext (change_split n)
  rw [variation,he,hf.tsum_add hg,
    tsum_eq_sum (s := fresh n) (f := f) (fun _ h => ite_eq_right h),
    tsum_eq_sum (s := labels n) (f := g) (fun _ h => ite_eq_right h)]
  exact congrArg₂ (· + ·) (sum_congr rfl fun _ h => ite_eq_left h)
    (sum_congr rfl fun _ h => ite_eq_left h)

theorem balance (n : ℕ) : board (n+1) - board n = births n - loss n := by
  linarith only [variation_split n,variation_balance n]

theorem summable_births : Summable births :=
  Summable.of_nonneg_of_le births_nn (fun n => by rw [variation_split]
                                                  exact le_add_of_nonneg_right (loss_nn n))
    summable_variation

theorem summable_loss : Summable loss :=
  Summable.of_nonneg_of_le loss_nn (fun n => by rw [variation_split]
                                                exact le_add_of_nonneg_left (births_nn n))
    summable_variation

lemma board_zero : board 0 = 0 := by simp [board]

lemma ledger (d : ℕ) :
    (∑ i ∈ range d, variation i) + board d = 2 * ∑ i ∈ range d, births i := by
  induction d with
  | zero => simp [board_zero]
  | succ d ih =>
    rw [sum_range_succ,sum_range_succ]
    linarith only [ih,variation_balance d]

theorem variation_total : (∑' i, variation i) + total = 2 * ∑' i, births i := by
  apply tendsto_nhds_unique_of_eventuallyEq
    (summable_variation.hasSum.tendsto_sum_nat.add board_limit)
    (summable_births.hasSum.tendsto_sum_nat.const_mul 2)
  exact Eventually.of_forall ledger

lemma future_births (hn : 0 < n) (d : ℕ) :
    (∑ j ∈ range d, births (n+j)) + 27 * size (n+d) ≤ 27 * size n := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,← Nat.add_assoc]
    linarith only [ih,sharp_budget (show 0 < n+d by omega)]

theorem tail_bound (hn : 0 < n) : ∑' j, births (n+j) < 27 * size n := by
  have ha : Summable (fun j => births (n+j)) := by
    simpa only [Nat.add_comm _ n] using ((summable_nat_add_iff n).mpr summable_births)
  rw [ha.tsum_eq_zero_add]
  refine lt_of_le_of_lt (add_le_add_right ?_ _) (sharp_budget hn)
  have he : (fun j => births (n+(j+1))) = (fun j => births (n+1+j)) :=
    funext fun j => congrArg births (by omega)
  rw [he]
  have hs : Summable (fun j => births (n+1+j)) := by
    simpa only [Nat.add_comm _ (n+1)] using ((summable_nat_add_iff (n+1)).mpr summable_births)
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat
  refine Eventually.of_forall fun d => ?_
  exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0:ℝ) ≤ 27) (size_nn _))).trans
    (future_births (Nat.succ_pos _) d)

end
end Collatz.Histories
