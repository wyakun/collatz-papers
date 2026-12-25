module

public import Collatz.Barrier.Pairs

/-!
# The entire prefix law, including the boundary at time zero
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

open Rates Powers

variable {p : ℝ} (hp : Bias p) (A B : ℝ) {m n : ℕ}

lemma path_probability (hm : m = 2*n) (x : ℝ) :
    prob p (path A B x n (m := m)) =
      survive (pairLaw hp) (increment A B) n x := by
  classical
  induction n generalizing m x with
  | zero =>
    rw [survive,← prob_true (n := m) p]
    refine prob_congr p (fun w => iff_true_intro ?_)
    intro j hj hj'
    omega
  | succ n ih =>
    obtain rfl : m = 2 + 2*n := by omega
    rw [survive]
    change prob p _ = E p (fun i : Bits 2 => _)
    unfold prob
    rw [E_append]
    refine E_congr p fun w => ?_
    by_cases h : 0 < x+increment A B w
    · rw [ite_eq_left h,← ih (m := 2*n) rfl]
      unfold prob
      refine E_congr p fun v => ?_
      simp only [path_cons _ _ _ _ _ (le_refl (2*n)), h, true_and]
    · rw [ite_eq_right h,← E_const (n := 2*n) p 0]
      refine E_congr p fun v => ?_
      simp only [path_cons _ _ _ _ _ (le_refl (2*n)), h, false_and, ite_false,E_const]

lemma reversed_increment :
    reversed (pairLaw hp) (increment A B) =
      increment (drift A B p-A) (-B) := by
  funext w
  rw [reversed,pair_mean,increment,increment]
  ring

lemma reversed_path (u : ℝ) (w : Bits m) :
    path (drift A B p-A) (-B) u n w ↔
      ∀ j : ℕ, 1 ≤ j → j ≤ n → position A B w j - drift A B p*j < u := by
  unfold path position
  refine forall_congr' (fun j => ?_)
  refine imp_congr_right (fun _ => imp_congr_right fun _ => ?_)
  constructor <;> intro h <;> linarith

end

end Collatz.Barrier
