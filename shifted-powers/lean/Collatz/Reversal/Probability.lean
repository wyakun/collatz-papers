module

public import Collatz.Reversal.Strict

/-!
# Errors from removing the strict test
-/

@[expose] public section

namespace Collatz.Reversal

open Finset Classical Filter Topology Powers Rates Fluctuations Real

noncomputable section

def loss (q u : ℝ) (z n : ℕ) := hit q z n - crossFree q u z n

variable {q u : ℝ} {n z : ℕ}

lemma loss_nonneg (hq : Bias q) (u : ℝ) (z n : ℕ) : 0 ≤ loss q u z n :=
  sub_nonneg.mpr (cross_bound hq u z n)

lemma loss_hit (hq : Bias q) (u : ℝ) (z n : ℕ) : loss q u z n ≤ hit q z n :=
  sub_le_self _ (cross_nonneg hq _ _ _)

theorem cross_step (q : ℝ) (hu : 0 < u) (z n : ℕ) :
    crossFree q u (z+1) (n+1) =
    q*crossFree q (u+slope-1) (z+1) n + (1-q)*crossFree q (u+slope) z n := by
  simp only [crossFree,prob_step,zc_step,below_step hu,Bool.toNat_true,Bool.toNat_false,
    Nat.cast_zero,Nat.cast_one,sub_zero,Nat.sub_zero,Nat.sub_self,Nat.add_zero,Nat.add_right_cancel_iff]

lemma hit_step (q : ℝ) (z n : ℕ) :
    hit q (z+1) (n+1) = q*hit q (z+1) n + (1-q)*hit q z n := by
  simp only [hit,prob_step,zc_step,Bool.toNat_true,Bool.toNat_false,
    Nat.sub_zero,Nat.sub_self,Nat.add_zero,Nat.add_right_cancel_iff]

lemma loss_zero_step (q : ℝ) (hu : 0 < u) (n : ℕ) :
    loss q u 0 (n+1) = q*loss q (u+slope-1) 0 n := by
  simp [loss,hit,crossFree,prob_step,zc_step,below_step hu,mul_sub]

theorem loss_step (hq : Bias q) (hu : 0 < u) (z n : ℕ) :
    loss q u z (n+1) ≤
      q*loss q (u+slope-1) z n + (1-q)*loss q (u+slope) (z-1) n := by
  cases z with
  | zero =>
    rw [loss_zero_step q hu]
    exact le_add_of_nonneg_right (mul_nonneg hq.compl.1.le (loss_nonneg hq _ _ _))
  | succ z =>
    rw [loss,cross_step q hu,hit_step,Nat.succ_sub_one,loss,loss]
    exact le_of_eq (by ring)

theorem avoid_mono (hq : Bias q) (u : ℝ) : Antitone (avoid q u) := by
  apply antitone_nat_of_succ_le
  intro n
  induction n generalizing u with
  | zero =>
    by_cases hu : 0 < u
    · exact (avoid_bounds hq u 1).2.trans_eq (avoid_zero _ hu).symm
    simp only [avoid_closed q (not_lt.mp hu),le_refl]
  | succ n ih =>
    by_cases hu : 0 < u
    · rw [avoid_step q hu,avoid_step q hu]
      exact add_le_add (mul_le_mul_of_nonneg_left (ih _) hq.1.le)
        (mul_le_mul_of_nonneg_left (ih _) hq.compl.1.le)
    simp only [avoid_closed q (not_lt.mp hu),le_refl]

end

end Collatz.Reversal
