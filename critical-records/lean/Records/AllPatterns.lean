module

public import Records.Fair

/-! Uniform relative precision for arbitrary sets of future strings. The estimate is independent of the number of strings in the set. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {n S m X b : ℕ} {t H D α v C c δ : ℝ} {A : Request} {W : ℕ → Request}
variable {P : Finset ℕ} {z R u B : ℝ} {j : ℕ}

def occurs (P : Finset ℕ) (n : ℕ) (Q : Bits j → Prop) :=
  P.filter fun X => Q (future n j X)

lemma occurs_card (P : Finset ℕ) (n : ℕ) (Q : Bits j → Prop) :
    ((occurs P n Q).card:ℝ) =
      ∑ w ∈ univ.filter Q, ((portion P n w).card:ℝ) := by
  have he : occurs P n Q = (univ.filter Q).biUnion (portion P n) := by
    ext X
    simp [occurs,portion,and_comm]
  rw [he,card_biUnion,Nat.cast_sum]
  intro i _ k _ hik
  apply Finset.disjoint_left.mpr
  intro X hx hy
  exact hik ((mem_filter.mp hx).2.symm.trans (mem_filter.mp hy).2)

lemma portion_above (P : Finset ℕ) (n : ℕ) (w : Bits j) (H : ℝ) :
    portion (above P n H) n w = above (portion P n w) n H := by
  ext X; simp [portion,above,and_right_comm]

lemma occurs_above (P : Finset ℕ) (n : ℕ) (Q : Bits j → Prop) (H : ℝ) :
    occurs (above P n H) n Q = above (occurs P n Q) n H := by
  ext X; simp [occurs,above,and_right_comm]

theorem Law.patterns (h : Law P n m z R δ) (hj : j ≤ m) (Q : Bits j → Prop) :
    |((occurs P n Q).card:ℝ) - prob (1/2) Q*z| ≤
    R*err n*(prob (1/2) Q*z) := by
  apply (mul_le_mul_iff_right₀ (N_real j)).mp
  have he : (N j:ℝ)*(prob (1/2) Q*z) = ∑ _ ∈ univ.filter Q, z := by
    rw [fair_prob,← mul_assoc,mul_div_cancel₀ _ (N_real _).ne',sum_const,nsmul_eq_mul]
  conv_lhs =>
    rw [← abs_of_pos (N_real j),← abs_mul,mul_sub,he,occurs_card,mul_sum,← sum_sub_distrib]
  rw [mul_left_comm,he,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  exact sum_le_sum fun w _ => (h.approx _ hj w).trans (le_of_eq (by ring))

lemma Law.compare_set (h : Law P n m z R δ) (hj : j ≤ m) (Q : Bits j → Prop) :
    2/3*(prob (1/2) Q*z) ≤ (occurs P n Q).card := by
  have hh := (abs_le.mp (h.patterns hj Q)).1
  have hz := mul_nonneg (prob_nonneg fair_bias Q) h.pos.le
  linarith only [hh,mul_le_mul_of_nonneg_right h.small hz]

lemma Law.present (h : Law P n m z R δ) (hj : j ≤ m) {Q : Bits j → Prop}
    (hq : 0 < prob (1/2) Q) : (occurs P n Q).Nonempty := by
  have := h.pos
  apply card_pos.mp
  exact_mod_cast (show (0:ℝ) < (occurs P n Q).card from
    lt_of_lt_of_le (by positivity) (h.compare_set hj Q))

theorem Law.pattern_tail (h : Law P n m z R δ) (hj : j ≤ m)
    (Q : Bits j → Prop) (hH : 1 ≤ H) :
    ((above (occurs P n Q) n H).card:ℝ) ≤ 2*R*H^(-δ)*(occurs P n Q).card := by
  rw [← occurs_above,occurs_card,occurs_card,mul_sum]
  apply sum_le_sum
  intro w _
  rw [portion_above]
  exact h.conditional hj w hH

lemma quotient {x y p q z e : ℝ} (hp : 0 ≤ p) (hq : 0 < q) (hz : 0 < z)
    (he : 0 ≤ e) (hx : |x-p*z| ≤ e*(p*z)) (hy : |y-q*z| ≤ e*(q*z))
    (hl : 2/3*(q*z) ≤ y) :
    |x/y-p/q| ≤ 3*e*(p/q) := by
  have hy' : 0 < y := lt_of_lt_of_le (by positivity) hl
  have heq : x/y-p/q = (q*(x-p*z)-p*(y-q*z))/(y*q) := by field_simp; ring
  rw [heq,abs_div,abs_of_pos (show 0 < y*q by positivity),div_le_iff₀ (by positivity)]
  apply (abs_sub_le _ 0 _).trans
  rw [sub_zero,zero_sub,abs_neg]
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_pos hq]
  apply (add_le_add (mul_le_mul_of_nonneg_left hx hq.le)
    (mul_le_mul_of_nonneg_left hy hp)).trans
  rw [show 3*e*(p/q)*(y*q)=3*e*p*y by field_simp]
  linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ e*p by positivity)]

theorem Law.condition (h : Law P n m z R δ) (hj : j ≤ m)
    (Q G : Bits j → Prop) (hg : 0 < prob (1/2) G) :
    let I := fun w => Q w ∧ G w
    |((occurs P n I).card:ℝ)/(occurs P n G).card - prob (1/2) I/prob (1/2) G| ≤
      3*(R*err n)*(prob (1/2) I/prob (1/2) G) :=
  quotient (prob_nonneg fair_bias _) hg h.pos (mul_nonneg h.const.le (err_nonneg _))
    (h.patterns hj _) (h.patterns hj G) (h.compare_set hj G)

theorem Law.card_lower (h : Law P n m z R δ) : 2^m ≤ P.card := by
  have he : (univ : Finset (Bits m)) ⊆ P.image (future n m) := by
    intro w _
    have hp : (portion P n w).Nonempty := by
      by_contra hg
      have hh := (h.compare le_rfl w).1
      rw [not_nonempty_iff_eq_empty.mp hg,card_empty,Nat.cast_zero,mul_zero] at hh
      linarith only [h.pos,hh]
    obtain ⟨X,hX⟩ := hp
    exact mem_image.mpr ⟨X,mem_filter.mp hX⟩
  simpa [Bits,Fintype.card_fun] using (card_le_card he).trans card_image_le

end Starts

end
end Collatz.B2
