module

public import Collatz.BinaryExit.Variance

/-!
# Translating a periodic test against binomial weights
-/

@[expose] public section

namespace Collatz.BinaryExit

open Finset Classical Filter Topology Powers Rates Real Exchange
open Collatz.Subspace Watch
open Precision (δ)

noncomputable section

variable {p : ℝ} {P : ℕ} {f : ℕ → ℝ}

lemma advance_many (hp : Bias p) (hf : ∀ j, |f j| ≤ 1) (n t : ℕ) :
    E p (fun x : Bits n => f (count x)) ≤
      E p (fun x : Bits n => f (count x+t)) + t / sd p n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := advance hp (f:=fun a => f (a+t)) (fun a => hf _) n
    simp only [show ∀ j : ℕ, j+1+t=j+(t+1) by intros; omega] at h
    rw [Nat.cast_succ,add_div]
    linarith only [h,ih]

theorem periodic_test (hp : Bias p) (hf : ∀ j, |f j| ≤ 1)
    (hP : 0 < P) (ht : ∀ j, f (j+P) = f j)
    {B : ℝ} (hB : ∑ j ∈ range P, f j ≤ P*B) (n : ℕ) :
    E p (fun x : Bits n => f (count x)) ≤ B + P / sd p n := by
  let F (t : ℕ) (x : Bits n) := f (count x+t)
  have h (t : ℕ) (h : t ∈ range P) :
      E p (fun x : Bits n => f (count x)) ≤ E p (F t) + P / sd p n :=
    (advance_many hp hf n t).trans (add_le_add_right
      (div_le_div_of_nonneg_right (by exact_mod_cast (mem_range.mp h).le)
        (sd_pos hp n).le) _)
  have hs := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,card_range,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_range,← E_sum] at hs
  have he : E p (fun x : Bits n => ∑ t ∈ range P, F t x) ≤ P*B := by
    refine le_trans ?_ (E_const (n:=n) p _).le
    refine E_mono hp (fun x => ?_)
    dsimp [F]
    rw [Digits.translate_sum ht]
    exact hB
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hP : (0:ℝ) < P)
  rw [mul_add]
  exact hs.trans (add_le_add_left he _)

end

end Collatz.BinaryExit
