module

public import Collatz.Fourier.Averages

/-!
# Truncating the grid before or after smoothing
-/

@[expose] public section

namespace Collatz.Fourier

open Finset
open scoped ComplexConjugate Real

noncomputable section

variable {F n : ℕ} {η : ℝ}

/-- Sum at the first n points, extended periodically when n > F. -/
def initial (F n : ℕ) (x : ℝ) := ∑ j ∈ range n, cell F x j

def loss (F : ℕ) (η : ℝ) := 1 / (4 * F * η^2)

lemma loss_nonneg (F : ℕ) (η : ℝ) : 0 ≤ loss F η := by
  unfold loss
  positivity

lemma initial_nonneg (F n : ℕ) (x : ℝ) : 0 ≤ initial F n x :=
  sum_nonneg fun _ _ => cell_nonneg _ _ _

lemma initial_mono {m : ℕ} (h : m ≤ n) (F : ℕ) (x : ℝ) :
    initial F m x ≤ initial F n x :=
  sum_le_sum_of_subset_of_nonneg (range_mono h) fun _ _ _ => cell_nonneg _ _ _

lemma far (hF : 0 < F) (hη : 0 < η) {J : Finset ℕ}
    (hc : J.card ≤ F) {x : ℝ}
    (ht : ∀ j ∈ J, η ≤ |x-j/F| ∧ |x-j/F| ≤ 1-η) :
    ∑ j ∈ J, cell F x j ≤ loss F η := by
  have hp : 0 ≤ 1/(4 * (F:ℝ)^2 * η^2) := by positivity
  refine (sum_le_sum (s := J) fun j hj => tail hF hη (ht j hj).1 (ht j hj).2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) hp).trans_eq ?_
  unfold loss
  field_simp

lemma inside (hF : 0 < F) (hη : 0 < η) {x : ℝ}
    (ht : ∀ j, n ≤ j → j < F → η ≤ |x-j/F| ∧ |x-j/F| ≤ 1-η) :
    1 ≤ initial F n x + loss F η := by
  rcases le_total F n with h|h
  · exact (total hF x).symm.le.trans ((initial_mono h F x).trans
      (le_add_of_nonneg_right (loss_nonneg F η)))
  have hh := far hF hη (J := range F \ range n)
    ((card_le_card sdiff_subset).trans_eq (card_range F)) (x := x)
    (fun j hj => ht j (Nat.le_of_not_lt (fun he => (mem_sdiff.mp hj).2 (mem_range.mpr he)))
      (mem_range.mp (mem_sdiff.mp hj).1))
  have eq := sum_sdiff (f := cell F x) (range_mono h)
  rw [total hF] at eq
  unfold initial
  linarith

namespace Sample

variable {I : Type*} (P : Sample I) (y : I → ℝ)

theorem initial_error (hF : 0 < F) (n : ℕ) (c : ℝ) :
    |P.mean (fun i => initial F n (y i + c)) - n/F| ≤ (n/F)*P.error y F := by
  have h (j : ℕ) :
      |P.mean (fun i => cell F (y i + c) j) - 1/F| ≤ P.error y F/F := by
    have hh := P.kernel_error (fun i => y i + (c-j/F)) hF
    rw [error_shift] at hh
    simpa only [cell,add_sub_assoc] using hh
  unfold initial
  rw [mean_sum _ _ (fun i j => cell F (y i + c) j)]
  conv_lhs =>
    arg 1
    rhs
    rw [show (n:ℝ)/F=∑ _j ∈ range n, (1:ℝ)/F by simp [div_eq_mul_inv]]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := range n)
    fun j _ => h j).trans_eq ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  ring

end Sample

end

end Collatz.Fourier
