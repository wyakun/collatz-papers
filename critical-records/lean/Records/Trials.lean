module

public import Records.GrowthBound

/-! A logarithmic mismatch threshold suffices for the selection rate. The length of a trial is of order n divided by the square of the logarithm. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Scale
open Predictable
variable {H R Q : ℕ → ℕ} {δ : ℝ}

def a (n : ℕ) := 1 / x n^2
def trial (n : ℕ) := ⌈10*(n/x n^2)⌉₊
def size (n H R : ℕ) : ℝ := (candidates n H R).card

lemma size_le {l n : ℕ} (hl : l ≤ n) (H R : ℕ) :
    ((candidates l H R).card:ℝ) ≤ size n H R := by
  unfold size
  rw [candidates_card,candidates_card]
  gcongr

lemma size_poly (h : Slow (fun n => H n)) (r : Poly (fun n => R n)) :
    Poly (fun n => size n (H n) (R n)) := by
  have o := poly_const zero_le_one
  have w := poly_const (show (0:ℝ) ≤ 2 by norm_num)
  have s := h.poly.add o
  have h₁ := (h.power (by norm_num : (1:ℝ)<3)).mul (r.add w)
  have hb := (poly_id.add o).mul (s.mul (s.mul ((w.mul h₁).add o)))
  simpa only [size,candidates_card,radiusZ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,
    Nat.cast_pow,Nat.cast_ofNat] using hb

lemma trial_length (h : Slow (fun n => Q n)) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ((Q n:ℝ)*trial n) ≤ δ*n := by
  obtain ⟨C,hC,hq⟩ := h
  filter_upwards [hq,x_large 1,x_large (11*C/δ),log_small one_pos 1 2]
    with n hq ht hv hw
  have hx : 0 < x n := zero_lt_one.trans_le ht
  have hb : (trial n:ℝ) ≤ 11*(n/x n^2) := by
    have hh : 1 ≤ n/x n^2 := (le_div_iff₀ (by positivity)).mpr (by linarith)
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ 10*(n/x n^2))).le.trans (by linarith)
  apply (mul_le_mul hq.2 hb (Nat.cast_nonneg _) (by positivity)).trans
  rw [div_le_iff₀ hd] at hv
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (α := ℝ) n)]

lemma height_small (hd : 0 < δ) : ∀ᶠ n : ℕ in atTop, ∀ l : ℕ,
    δ*n ≤ l → l ≤ n → ((l:ℝ)+1)*(2*exp (-2*(a n)^2*l)) ≤ unit n := by
  have hp := (poly_id.add (poly_const zero_le_one)).mul (poly_const (by norm_num : (0:ℝ) ≤ 2))
  filter_upwards [hp.fast (show 0 < 2*δ by positivity) 4,x_large 1] with n h ht
  intro l hl hn
  have hx : 0 < x n := zero_lt_one.trans_le ht
  apply le_trans _ h
  rw [← mul_assoc]
  apply mul_le_mul (by gcongr) _ (exp_pos _).le (by positivity)
  apply exp_le_exp.mpr
  unfold a
  field_simp
  linarith only [hl]

lemma diag_small {F : ℕ → ℝ} (h : Poly F) : ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, l ≤ n →
    exp (4*a n*l*log 3) * F n < 2^trial n := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have h₃ := log_pos (by norm_num : (1:ℝ)<3)
  have h₂ : log 3 ≤ 2*log 2 := by
    have h' := log_le_log (by norm_num : (0:ℝ)<3) (show (3:ℝ)≤2^2 by norm_num)
    rwa [log_pow,Nat.cast_ofNat] at h'
  filter_upwards [h.fast hl 2,x_large 1] with n h ht
  intro l hn
  have hx : 0 < x n := zero_lt_one.trans_le ht
  have hf := h.trans_lt (unit_lt ht)
  rw [neg_mul,exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)] at hf
  apply (mul_lt_mul_of_pos_left hf (exp_pos _)).trans_le
  rw [← exp_add,← exp_log (by positivity : (0:ℝ)<2^trial n),log_pow,exp_le_exp]
  have hu : a n*l ≤ n/x n^2 := by unfold a; rw [one_div,inv_mul_eq_div]; gcongr
  have hv : 4*a n*l*log 3 ≤ 4*(n/x n^2)*(2*log 2) := by
    rw [mul_assoc 4]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num)) h₂ h₃.le (by positivity)
  have hm := mul_le_mul_of_nonneg_right (Nat.le_ceil (10*(n/x n^2))) hl.le
  unfold trial
  linarith only [hv,hm,show 0 ≤ log 2*(n/x n^2) by positivity]

lemma trial_prob {F : ℕ → ℝ} (h : Poly F) :
    ∀ᶠ n : ℕ in atTop, F n * slope^trial n ≤ unit n := by
  have hs := log_neg slope_bias.1 slope_bias.2
  have hfast := h.fast (neg_pos.mpr hs) 2
  obtain ⟨_,_,hp⟩ := h
  filter_upwards [hfast,hp] with n h hp
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ hp.1
  rw [← exp_log (pow_pos slope_bias.1 _),log_pow,exp_le_exp,neg_neg,mul_comm (log slope)]
  apply mul_le_mul_of_nonpos_right _ hs.le
  exact le_trans (by linarith [show (0:ℝ) ≤ n/x n^2 by positivity]) (Nat.le_ceil (10*(n/x n^2)))



open Predictable
variable {H R : ℕ → ℕ} {δ : ℝ}

lemma trials (h : Slow (fun n => H n)) (r : Poly (fun n => R n)) (hd : 0 < δ) :
    ∃ Q g : ℕ → ℕ, ∀ᶠ n : ℕ in atTop, (Q n:ℝ)*trial n ≤ δ*n ∧
      ∀ l : ℕ, δ*n ≤ l → l ≤ n →
      warningPrice (a n) l (H n) (R n) (trial n) (Q n) ≤ 2*unit n ∧
      ((candidates l (H n) (R n)).card:ℝ)*(driftPrice (H n) (g n) (Q n)+odds^g n) ≤ 2*unit n := by
  have hp := size_poly h r
  obtain ⟨g,hg,ht⟩ := hp.cut odds_bounds.1 odds_bounds.2
  have htlt : 0 < tilt := by unfold tilt; linarith [slope_bounds.1]
  have hp' := hp.mul (((hg.add h).scale htlt).exponential)
  have hx := xi_lt_one slope_bias (by linarith [slope_bounds.1])
  have hx' : 0 < xi slope tilt := by
    unfold xi
    have := slope_bias.1
    have := slope_bias.compl.1
    positivity
  obtain ⟨Q,hQ,hq⟩ := hp'.cut hx' hx
  have h₀ : Slow (fun n => ((H n + Q n : ℕ):ℝ)) := by simpa only [Nat.cast_add] using h.add hQ
  have h₁ := (hp.mul (poly_id.add (poly_const zero_le_one))).mul
    (h₀.power (by norm_num : (1:ℝ)<3))
  refine ⟨Q,g,?_⟩
  filter_upwards [trial_length hQ hd,ht,hq,height_small hd,trial_prob h₁]
    with n hlen h₁ h₂ h₃ h₄
  refine ⟨hlen,?_⟩
  intro l hl hn
  have hm := size_le hn (H n) (R n)
  have hs := slope_bias.1
  constructor
  · unfold warningPrice
    rw [two_mul (unit n)]
    apply add_le_add (h₃ l hl hn)
    simp only [← mul_assoc] at h₄ ⊢
    have hv : 0 ≤ size n (H n) (R n) := by unfold size; positivity
    apply le_trans _ h₄
    gcongr
  rw [two_mul,mul_add]
  apply add_le_add _ ((mul_le_mul_of_nonneg_right hm (pow_nonneg odds_bounds.1.le _)).trans h₁.2)
  rw [driftPrice,exp_add,mul_comm (log _),exp_nat_mul,exp_log hx',← mul_assoc]
  apply le_trans _ h₂.2
  gcongr

end Scale

end
end Collatz.B2
