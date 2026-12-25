module

public import Collatz.Opening.Potential

/-!
# Cutting after a white observation and its test interval
-/

@[expose] public section

namespace Collatz.Opening

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks Sliding
open NearbyTotals (score score_ge score_le score_of bonus)

noncomputable section

open RunCost

lemma potential_split (w : ℕ → Bool) (m n : ℕ) :
    potential w (m+n) ≤ potential w m + potential (shift w m) n := by
  induction n with
  | zero => simp [potential,cost,gap]
  | succ n ih =>
    unfold potential at *
    rw [← Nat.add_assoc,cost_succ,cost_succ,gap,gap,RunCost.bill,RunCost.bill,shift]
    split
    · push_cast
      linarith only [ih,charge_diff (restarted w m n)]
    push_cast
    linarith only [ih]

theorem cost_split (w : ℕ → Bool) (m H : ℕ) :
    cost w H ≤ potential w m + cost (shift w m) (H-m) := by
  have hh := potential_split w m (H-m)
  have he : (gap (shift w m) (H-m):ℝ) ≤ gap w (m+(H-m)) := by
    exact_mod_cast restarted w m (H-m)
  apply (mono w (by omega : H ≤ m+(H-m))).trans
  unfold potential at *
  linarith only [hh,he]

lemma no_bill (w : ℕ → Bool) {L : ℕ} (h : ∀ j < L, w j ≠ true) :
    cost w L = 0 := by
  exact sum_eq_zero fun j hj => ite_eq_right (h j (mem_range.mp hj))

lemma first_price (w : ℕ → Bool) {L : ℕ} (h : ∀ j < L, w j ≠ true)
    (hw : w L = true) (K : ℕ) : potential w (L+1+K) ≤ charge L + K := by
  apply (potential_add _ _ _).trans
  rw [potential,cost_succ,no_bill w h,RunCost.bill,gap,hw]
  simpa using charge_mono (gap_le w L)

end

end Collatz.Opening
