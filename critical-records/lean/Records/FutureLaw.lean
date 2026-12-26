module

public import Records.Balanced

/-! A common relative estimate for intervals and shells. Division by a cylinder count costs only a fixed constant. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {n S m X b : ℕ} {t H D α v C c δ : ℝ} {A : Request} {W : ℕ → Request}
variable {P : Finset ℕ} {z R u B : ℝ} {j : ℕ}

def portion (P : Finset ℕ) (n : ℕ) (w : Bits j) :=
  P.filter fun X => future n j X = w

def above (P : Finset ℕ) (n : ℕ) (H : ℝ) :=
  P.filter fun X => H < intercept n X

structure Law (P : Finset ℕ) (n m : ℕ) (z R δ : ℝ) : Prop where
  pos : 0 < z
  const : 0 < R
  small : R * err n ≤ 1/3
  approx : ∀ j ≤ m, ∀ w : Bits j,
    |(N j:ℝ) * (portion P n w).card - z| ≤ R * z * err n
  tail : ∀ j ≤ m, ∀ w : Bits j, ∀ H : ℝ, 1 ≤ H →
    (N j:ℝ) * (above (portion P n w) n H).card ≤ R * z * H^(-δ)

lemma Transfer.law (h : Transfer α D v C δ n) (hp : Budget W α D v n m)
    (ht : 0 ≤ t) (hd : 0 ≤ D) (hc : 0 < c) (hC : 0 < C)
    (hs : C*ratio D c * err n ≤ 1/3) (hb : Balanced W D c n t) :
    Law (pool W D n t) n m (main W D n t) (C*ratio D c) δ := by
  have h₁ := mul_le_mul_of_nonneg_left hb.bound hC.le
  rw [← mul_assoc] at h₁
  refine ⟨hb.pos,mul_pos hC (ratio_pos hd hc),hs,?_,?_⟩
  · intro j hj w
    exact (h.sum (hp.less hj) ht w).1.trans
      (mul_le_mul_of_nonneg_right h₁ (err_nonneg _))
  intro j hj w H hH
  exact ((h.sum (hp.less hj) ht w).2 H hH).trans
    (mul_le_mul_of_nonneg_right h₁ (rpow_nonneg (by linarith) _))

lemma portion_zero (P : Finset ℕ) (n : ℕ) :
    portion P n (fun _ : Fin 0 => false) = P :=
  filter_true_of_mem fun _ _ => Subsingleton.elim _ _

lemma Law.compare (h : Law P n m z R δ) (hj : j ≤ m) (w : Bits j) :
    2*z/3 ≤ (N j:ℝ) * (portion P n w).card ∧
    (N j:ℝ) * (portion P n w).card ≤ 4*z/3 := by
  have hh := abs_le.mp (h.approx j hj w)
  have he := mul_le_mul_of_nonneg_right h.small h.pos.le
  constructor <;> linarith only [hh.1,hh.2,he]

lemma Law.count (h : Law P n m z R δ) :
    2*z/3 ≤ P.card ∧ (P.card:ℝ) ≤ 4*z/3 := by
  simpa only [portion_zero,N,pow_zero,Nat.cast_one,one_mul] using
    h.compare (Nat.zero_le m) (fun _ => false)

lemma Law.exists_start (h : Law P n m z R δ) : P.Nonempty := by
  have := h.pos
  apply card_pos.mp
  exact_mod_cast (show 0 < (P.card:ℝ) from lt_of_lt_of_le (by positivity) h.count.1)

lemma Law.uniform (h : Law P n m z R δ) (hj : j ≤ m) (w : Bits j) :
    (N j:ℝ) * (portion P n w).card ≤ 2 * P.card :=
  (h.compare hj w).2.trans (by linarith [h.count.1])

lemma Law.conditional (h : Law P n m z R δ) (hj : j ≤ m) (w : Bits j)
    (hH : 1 ≤ H) :
    ((above (portion P n w) n H).card:ℝ) ≤ 2*R*H^(-δ)*(portion P n w).card := by
  have hr := h.const
  have hp := one_pos.trans_le hH
  have hz : z ≤ 2*((N j:ℝ)*(portion P n w).card) := by
    linarith [(h.compare hj w).1,h.pos]
  apply (mul_le_mul_iff_right₀ (N_real j)).mp
  apply (h.tail j hj w H hH).trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hr.le)
    (rpow_nonneg hp.le (-δ))).trans (le_of_eq (by ring))

lemma Law.high (h : Law P n m z R δ) (hH : 1 ≤ H) :
    ((above P n H).card:ℝ) ≤ 2*R*H^(-δ)*P.card := by
  simpa only [portion_zero] using h.conditional (Nat.zero_le m) (fun _ => false) hH

lemma Law.many (h : Law P n m z R δ) : (N m:ℝ) ≤ 2*P.card := by
  obtain ⟨X,hx⟩ := h.exists_start
  have hp : (1:ℝ) ≤ (portion P n (future n m X)).card := by
    exact_mod_cast (card_pos.mpr (show (portion P n (future n m X)).Nonempty from
      ⟨X,mem_filter.mpr ⟨hx,rfl⟩⟩))
  exact (le_mul_of_one_le_right (N_real m).le hp).trans (h.uniform le_rfl _)

end Starts

end
end Collatz.B2
