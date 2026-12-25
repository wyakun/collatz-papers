module

public import Collatz.Moment.Penalty

/-!
# The finite-horizon probability of strict survival
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

variable {I : Type*} (P : Sample I) (d : I → ℝ)

/-- After starting at x, require all the next n positions to be positive.
The starting position itself is not tested. -/
def survive : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => P.mean (fun i =>
      if 0 < x + d i then survive n (x + d i) else 0)

lemma survive_le (n : ℕ) (x : ℝ) : survive P d n x ≤ 1 := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [survive]
    apply le_trans _ (P.mean_const 1).le
    refine P.mean_mono (fun i _ => ?_)
    split
    · exact ih _
    · exact zero_le_one

lemma mean_abs_le {L : ℝ} (h : ∀ i ∈ P.labels, |d i| ≤ L) : |P.mean d| ≤ L := by
  refine abs_le.mpr ⟨(P.mean_const (-L)).symm.le.trans ?_,le_trans ?_ (P.mean_const L).le⟩
  · exact P.mean_mono fun i hi => (abs_le.mp (h i hi)).1
  · exact P.mean_mono fun i hi => (abs_le.mp (h i hi)).2

def variance := P.mean fun i => (d i - P.mean d)^2

theorem variance_eq : variance P d = P.mean (fun i => d i^2) - (P.mean d)^2 := by
  have h : (fun i => (d i - P.mean d)^2) =
      (fun i => d i^2 + (-2*P.mean d)*d i + (P.mean d)^2) := by
    funext i
    ring
  unfold variance
  rw [h,P.mean_add,P.mean_add,← mul_mean,P.mean_const]
  ring

def envelope (t K a L x : ℝ) :=
  t*(x+L)/a + K*((x+L)*(a+L-x))

lemma envelope_nonneg {t K a L x : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (ha : 0 < a) (hx : -L ≤ x) (hx' : x ≤ a+L) :
    0 ≤ envelope t K a L x :=
  add_nonneg (div_nonneg (mul_nonneg ht (by linarith)) ha.le)
    (mul_nonneg hK (mul_nonneg (by linarith) (by linarith)))

lemma upper_exit {t K a L x : ℝ} (ht : 0 ≤ t) (hK : 0 ≤ K)
    (ha : 0 < a) (hL : 0 ≤ L) (hx : a ≤ x) (hx' : x ≤ a+L) :
    t ≤ envelope t K a L x := by
  unfold envelope
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg hK (mul_nonneg (by linarith) (by linarith)))
  rw [le_div_iff₀ ha]
  exact mul_le_mul_of_nonneg_left (by linarith) ht

end

end Collatz.Barrier
