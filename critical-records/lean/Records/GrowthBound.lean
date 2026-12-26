module

public import Records.Growth

/-! Exponential absorption for logarithmic choices and for all longer scales. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Scale
variable {F : ℕ → ℝ} {q : ℝ}

lemma unit_lt {n : ℕ} (ht : 1 ≤ x n) : unit n < 1 :=
  exp_lt_one_iff.mpr (by linarith)

lemma Poly.beat (h : Poly F) (h₀ : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, F n * exp (-q*(C*x n)) ≤ unit n := by
  obtain ⟨A,hA,ha⟩ := h
  refine ⟨(A+3)/q,by positivity,?_⟩
  filter_upwards [ha] with n hn
  apply (mul_le_mul_of_nonneg_right hn.2 (exp_pos _).le).trans
  rw [← exp_add,unit]
  apply le_of_eq
  congr 1
  field_simp
  ring

lemma Poly.cut (h : Poly F) (h₀ : 0 < q) (h₁ : q < 1) :
    ∃ f : ℕ → ℕ, Slow (fun n => f n) ∧ ∀ᶠ n : ℕ in atTop,
      0 < f n ∧ F n * q^f n ≤ unit n := by
  have hn := log_neg h₀ h₁
  obtain ⟨C,hC,hc⟩ := h.beat (neg_pos.mpr hn)
  obtain ⟨_,_,hp⟩ := h
  refine ⟨fun n => ⌈C*x n⌉₊,(slow_x.scale hC).ceil,?_⟩
  filter_upwards [hc,hp,x_large 1] with n hc hp ht
  have hi := Nat.le_ceil (C*x n)
  refine ⟨Nat.ceil_pos.mpr (mul_pos hC (zero_lt_one.trans_le ht)),?_⟩
  apply le_trans _ hc
  apply mul_le_mul_of_nonneg_left _ hp.1
  rw [neg_neg,← exp_log (pow_pos h₀ _),log_pow,exp_le_exp,mul_comm (log q)]
  exact mul_le_mul_of_nonpos_right hi hn.le

lemma Poly.raise (h : Poly F) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, F n < exp (C*x n) := by
  obtain ⟨C,hC,hc⟩ := h.beat one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,x_large 1] with n h ht
  have hh := h.trans_lt (unit_lt ht)
  rwa [neg_one_mul,exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)] at hh

lemma Poly.double (h : Poly F) :
    ∃ f : ℕ → ℕ, Slow (fun n => f n) ∧ ∀ᶠ n : ℕ in atTop, F n ≤ 2^f n := by
  obtain ⟨f,hf,hc⟩ := h.cut (by norm_num : (0:ℝ)<2⁻¹) (by norm_num)
  refine ⟨f,hf,?_⟩
  filter_upwards [hc,x_large 1] with n h ht
  have hh := h.2.trans (unit_lt ht).le
  rwa [inv_pow,← div_eq_mul_inv,div_le_one (by positivity)] at hh

lemma Poly.fast (h : Poly F) (h₀ : 0 < q) (i : ℕ) :
    ∀ᶠ n : ℕ in atTop, F n * exp (-q*(n/x n^i)) ≤ unit n := by
  obtain ⟨C,hC,hc⟩ := h.beat h₀
  obtain ⟨_,_,hp⟩ := h
  filter_upwards [hc,hp,x_large 1,log_small one_pos C (i+1)] with n h hp ht hC'
  apply le_trans _ h
  apply mul_le_mul_of_nonneg_left _ hp.1
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr h₀.le)
  have hx : 0 < x n := zero_lt_one.trans_le ht
  rw [le_div_iff₀ (by positivity)]
  rw [pow_succ,one_mul] at hC'
  linarith only [hC']

end Scale

end
end Collatz.B2
