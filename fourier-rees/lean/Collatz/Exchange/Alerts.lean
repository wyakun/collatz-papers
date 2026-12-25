module

public import Collatz.Exchange.Windows

/-!
# An exponentially small loss for all atypical segments
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

def alerts (p : ℝ) (s r : ℕ) {n : ℕ} (w : Bits n) :=
  ∑ i ∈ range r, (alarm p (margin r) s (piece n i).start w +
    alarm p (margin r) s (piece n i).stop w)

def lossRate (r : ℕ) := 2*(margin r)^2

def discarded (r s : ℕ) := 4*(r:ℝ)*exp (-lossRate r*s)

lemma lossRate_pos (r : ℕ) : 0 < lossRate r := mul_pos two_pos (pow_pos (margin_pos r) _)

variable {n s r : ℕ} {p : ℝ} {w : Bits n}

lemma alerts_nn (p : ℝ) (s r : ℕ) (w : Bits n) : 0 ≤ alerts p s r w :=
  sum_nonneg fun _ _ => add_nonneg (alarm_nn _ _ _ _ _) (alarm_nn _ _ _ _ _)

theorem alerts_bad (h : Row p n s) (hs : 2*2^(r+1) ≤ s) (hw : ¬Good p s r w) :
    1 ≤ alerts p s r w := by
  unfold Good at hw
  push Not at hw
  obtain ⟨i,hi,he⟩ := hw
  unfold alerts
  apply le_trans _ (single_le_sum (f := fun i =>
    alarm p (margin r) s (piece n i).start w + alarm p (margin r) s (piece n i).stop w)
    (fun j _ => add_nonneg (alarm_nn _ _ _ _ _) (alarm_nn _ _ _ _ _)) (mem_range.mpr hi))
  by_cases hl : quiet p (margin r) s (piece n i).start w
  · exact le_add_of_nonneg_of_le (alarm_nn _ _ _ _ _)
      (alarm_bad (margin_pos r) (fun hu => he (quiet_part h hs hi hl hu)))
  exact le_add_of_le_of_nonneg (alarm_bad (margin_pos r) hl) (alarm_nn _ _ _ _ _)

theorem alerts_mean (h : Row p n s) (r : ℕ) :
    E p (fun w : Bits n => alerts p s r w) ≤ discarded r s := by
  unfold alerts
  rw [E_sum]
  let b := 2*exp (-2*margin r^2*s)
  apply (sum_le_sum (g := fun _ => b+b) ?_).trans
  · rw [sum_const,card_range,nsmul_eq_mul,discarded,lossRate]
    unfold b
    exact le_of_eq (by simp only [neg_mul]; ring)
  intro i hi
  have hu := (pieces n r).1 i (mem_range.mp hi)
  have hl : (piece n i).start ≤ n := (Nat.le_add_right _ _).trans hu
  rw [E_add]
  exact add_le_add (alarm_mean h.bias hl h.mean_le (margin_pos r) (margin_small r))
    (alarm_mean h.bias hu h.mean_le (margin_pos r) (margin_small r))

end

end Collatz.Exchange
