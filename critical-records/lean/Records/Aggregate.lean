module

public import Records.Samples

/-! Summation with duration-dependent intervals. The tail bound holds even in each prescribed future cylinder. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {n S m X b : ℕ} {t H D α v C c δ : ℝ} {A : Request} {W : ℕ → Request}

def Budget (W : ℕ → Request) (α D v : ℝ) (n m : ℕ) :=
  ∀ S ∈ Band.slots D n, (W S).Valid α D n ∧ (W S).need n (m+1) ≤ v*n

lemma Budget.less {j : ℕ} (h : Budget W α D v n m) (hj : j ≤ m) : Budget W α D v n j :=
  fun S hs => ⟨(h S hs).1,((W S).need_mono _ (Nat.succ_le_succ hj)).trans (h S hs).2⟩

def unitWeight (A : Request) (S : ℕ) := (A.Y/N S)/A.price 1

def main (W : ℕ → Request) (D : ℝ) (n : ℕ) (t : ℝ) :=
  ∑ S ∈ Band.slots D n, unitWeight (W S) S * Band.number n S t

def cost (W : ℕ → Request) (D : ℝ) (n : ℕ) :=
  ∑ S ∈ Band.slots D n, unitWeight (W S) S * Band.size n

lemma unitWeight_pos (h : A.Valid α D n) (S : ℕ) : 0 < unitWeight A S :=
  div_pos (div_pos h.hy (N_real _)) (A.price_pos _)

lemma main_nn (h : Budget W α D v n m) (t : ℝ) : 0 ≤ main W D n t :=
  sum_nonneg fun S hs => mul_nonneg (unitWeight_pos (h S hs).1 S).le (Band.number_nn _ _ _)

lemma Request.price_add (A : Request) (p m : ℕ) :
    A.price (m+p) = A.price p * N m := by
  simp only [Request.price,K,N,pow_add,Nat.cast_mul]
  ring

lemma Request.cancel (A : Request) (S : ℕ) :
    A.price 1 * unitWeight A S = A.Y/N S :=
  mul_div_cancel₀ _ (A.price_pos _).ne'

lemma Transfer.slice (h : Transfer α D v C δ n) (ha : A.Valid α D n)
    (hp : A.need n (m+1) ≤ v*n) (hs : S ∈ Band.slots D n) (b : ℕ) (ht : 0 ≤ t) :
    |(N m:ℝ) * (bucket A n S (m+1) b (actual n t)).card -
       unitWeight A S * Band.number n S t| ≤ C * (unitWeight A S * Band.size n) * err n ∧
    ∀ H : ℝ, 1 ≤ H → (N m:ℝ) * (bucket A n S (m+1) b (highRecord n t H)).card ≤
      C * (unitWeight A S * Band.size n) * H^(-δ) := by
  obtain ⟨h₁,h₂⟩ := h.valid A _ ha hp S hs b t ht
  rw [Request.price_add,← A.cancel S] at h₁ h₂
  constructor
  · apply (mul_le_mul_iff_right₀ (A.price_pos 1)).mp
    conv_lhs => rw [← abs_of_pos (A.price_pos 1),← abs_mul,mul_sub,← mul_assoc,← mul_assoc]
    exact h₁.trans (le_of_eq (by ring))
  intro H hH
  apply (mul_le_mul_iff_right₀ (A.price_pos 1)).mp
  rw [← mul_assoc]
  exact (h₂ H hH).trans (le_of_eq (by ring))

def cylinder (W : ℕ → Request) (D : ℝ) (n : ℕ) (t : ℝ) (w : Bits m) :=
  (pool W D n t).filter fun X => future n m X = w

theorem Transfer.sum (h : Transfer α D v C δ n) (hp : Budget W α D v n m)
    (ht : 0 ≤ t) (w : Bits m) :
    |(N m:ℝ) * (cylinder W D n t w).card - main W D n t| ≤ C * cost W D n * err n ∧
    ∀ H : ℝ, 1 ≤ H → (N m:ℝ) *
      ((cylinder W D n t w).filter fun X => H < intercept n X).card ≤
      C * cost W D n * H^(-δ) := by
  obtain ⟨b,hb,he⟩ := code h.hn w
  constructor
  · rw [cylinder,by_time h.hn,Nat.cast_sum,mul_sum,main,← sum_sub_distrib,
        cost,mul_sum,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro S hs
    rw [he]
    exact (h.slice (hp S hs).1 (hp S hs).2 hs b ht).1
  intro H hH
  rw [cylinder,filter_filter,by_time h.hn,Nat.cast_sum,mul_sum,cost,mul_sum,sum_mul]
  apply sum_le_sum
  intro S hs
  rw [← filter_filter,he,high_frame h.hn hb]
  exact (h.slice (hp S hs).1 (hp S hs).2 hs b ht).2 H hH

lemma empty_code (W : ℕ → Request) (D : ℝ) (n : ℕ) (t : ℝ) :
    cylinder W D n t (fun _ : Fin 0 => false) = pool W D n t :=
  filter_true_of_mem fun _ _ => Subsingleton.elim _ _

lemma Transfer.total (h : Transfer α D v C δ n) (hp : Budget W α D v n m)
    (ht : 0 ≤ t) :
    |((pool W D n t).card:ℝ) - main W D n t| ≤ C * cost W D n * err n ∧
    ∀ H : ℝ, 1 ≤ H →
      (((pool W D n t).filter fun X => H < intercept n X).card:ℝ) ≤
      C * cost W D n * H^(-δ) := by
  simpa only [empty_code,N,pow_zero,Nat.cast_one,one_mul] using
    h.sum (hp.less (Nat.zero_le _)) ht (fun _ => false)

end Starts

end
end Collatz.B2
