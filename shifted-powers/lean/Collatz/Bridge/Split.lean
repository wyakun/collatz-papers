module

public import Collatz.Bridge.Endpoints

/-!
# The two endpoint formulae for a strict bridge
-/

@[expose] public section

namespace Collatz.Bridge.Line

open Finset Classical

noncomputable section

variable (D : Line) (p : ℝ)

def piece (m n : ℕ) (a b : ℝ) :=
  ∑ v ∈ bag n, ∑ u ∈ bag m,
    if (D.Down u ∧ D.Up v) ∧ 0 < a + D.rise u ∧ a + D.rise u + D.rise v = b
    then weight p u * weight p v else 0

theorem split_kernel (n : ℕ) (a b : ℝ) :
    D.kernel p n a b = ∑ j ∈ range (n+1), D.piece p (n-j) j a b := by
  rw [kernel_words,pairs_sum]
  rfl

lemma by_drop (m : ℕ) (f : ℝ → ℝ) :
    ∑ u ∈ bag m with D.Down u, weight p u * f (-D.rise u) =
      ∑ x ∈ D.flip.levels m, D.flip.Q p m x * f x := by
  rw [← by_height]
  apply sum_nbij' List.reverse List.reverse
  · intro u hu
    simp only [mem_filter,mem_bag,List.length_reverse,up_reverse] at hu ⊢
    exact hu
  · intro u hu
    simp only [mem_filter,mem_bag,List.length_reverse] at hu ⊢
    rwa [← D.up_reverse,List.reverse_reverse]
  · intros; simp
  · intros; simp
  · intro u _
    rw [weight_reverse,rise_flip]

def endPiece (m n : ℕ) (a b : ℝ) :=
  ∑ u ∈ D.levels m with 0 ≤ u ∧ u < a,
    D.Q p m u * D.flip.Q p n (b-a+u)

theorem piece_left (m n : ℕ) (a b : ℝ) :
    D.piece p m n a b = D.flip.endPiece p m n a b := by
  rw [piece,sum_comm,endPiece,flip_twice]
  have h := D.by_drop p m (fun u => if 0 ≤ u ∧ u < a then D.Q p n (b-a+u) else 0)
  simp only [mul_ite,mul_zero,← sum_filter] at h
  rw [← h]
  simp only [sum_filter]
  apply sum_congr rfl
  intro u _
  by_cases hd : D.Down u
  · have he : 0 ≤ -D.rise u := neg_nonneg.mpr hd.nonpos
    by_cases ha : -D.rise u < a
    · have hr : 0 < a + D.rise u := by linarith
      simp only [hd,true_and,he,ha,hr,ite_true,Q,law,sum_filter,mul_sum]
      apply sum_congr rfl
      intro v _
      have hh : a + D.rise u + D.rise v = b ↔ D.rise v = b-a+ -D.rise u := by
        constructor <;> intro hv <;> linarith
      simp only [hh,mul_ite,mul_zero]
    · have hr : ¬ 0 < a + D.rise u := by linarith
      simp [hd,hr,ha]
  · simp [hd]

theorem piece_right (m n : ℕ) (a b : ℝ) :
    D.piece p m n a b = D.endPiece p n m b a := by
  rw [piece,endPiece]
  have h := by_height D p n (fun v => if 0 ≤ v ∧ v < b then D.flip.Q p m (a-b+v) else 0)
  simp only [mul_ite,mul_zero,← sum_filter] at h
  rw [← h]
  simp only [sum_filter]
  apply sum_congr rfl
  intro v _
  by_cases hu : D.Up v
  · have he : 0 ≤ D.rise v := hu.nonneg
    by_cases hb : D.rise v < b
    · simp only [hu,and_true,he,hb,ite_true,Q_flip,law,sum_filter,mul_sum]
      apply sum_congr rfl
      intro u _
      have hh : (0 < a + D.rise u ∧ a + D.rise u + D.rise v = b) ↔
          -D.rise u = a-b+D.rise v := by
        constructor
        · intro hv; linarith [hv.2]
        · intro hv; constructor <;> linarith
      simp only [hh,mul_ite,mul_zero,mul_comm (weight p u) (weight p v)]
    · simp only [hu,hb,and_false,ite_false,ite_true]
      apply sum_eq_zero
      intro u _
      apply ite_eq_right
      intro hh
      exact hb (by linarith [hh.2.1,hh.2.2])
  · simp [hu]

end

end Collatz.Bridge.Line
