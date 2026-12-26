module

public import Records.Finite
public import Records.Placement

/-! Logarithmic cutoffs for polynomial costs. All functions here are independent of the windows, duration and margin. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Scale

def x (n : ℕ) := log n
def unit (n : ℕ) := exp (-3*x n)

lemma x_large (C : ℝ) : ∀ᶠ n : ℕ in atTop, C ≤ x n :=
  (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

lemma log_small {a : ℝ} (ha : 0 < a) (C : ℝ) (i : ℕ) :
    ∀ᶠ n : ℕ in atTop, C*x n^i ≤ a*n := by
  have h := (isLittleO_pow_log_id_atTop (n := i)).bound
    (show 0 < a/(|C|+1) by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,x_large 1] with n h ht
  have ht' : 0 ≤ log (n:ℝ) := le_trans zero_le_one ht
  simp only [id,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg ht' i),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h
  unfold x
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h
  linarith only [h,mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg ht' i),pow_nonneg ht' i]

def Slow (f : ℕ → ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, 0 ≤ f n ∧ f n ≤ C*x n
def Poly (f : ℕ → ℝ) := ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, 0 ≤ f n ∧ f n ≤ exp (C*x n)

variable {F G : ℕ → ℝ} {q : ℝ}

lemma Slow.add (a : Slow F) (b : Slow G) : Slow (fun n => F n+G n) := by
  obtain ⟨A,ha,h⟩ := a
  obtain ⟨B,hb,g⟩ := b
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h,g] with n h g
  rw [add_mul]
  exact ⟨add_nonneg h.1 g.1,add_le_add h.2 g.2⟩

lemma Slow.scale (a : Slow F) (hq : 0 < q) : Slow (fun n => q * F n) := by
  obtain ⟨A,ha,h⟩ := a
  refine ⟨q*A,by positivity,?_⟩
  filter_upwards [h] with n h
  rw [mul_assoc]
  exact ⟨mul_nonneg hq.le h.1,mul_le_mul_of_nonneg_left h.2 hq.le⟩

lemma Slow.poly (a : Slow F) : Poly F := by
  obtain ⟨A,ha,h⟩ := a
  refine ⟨A,ha,?_⟩
  filter_upwards [h] with n h
  exact ⟨h.1,h.2.trans (by linarith only [add_one_le_exp (A*x n)])⟩

lemma Slow.exponential (a : Slow F) : Poly (fun n => exp (F n)) := by
  obtain ⟨A,ha,h⟩ := a
  refine ⟨A,ha,?_⟩
  filter_upwards [h] with n h
  exact ⟨(exp_pos _).le,exp_le_exp.mpr h.2⟩

lemma Slow.small (a : Slow F) (hq : 0 < q) : ∀ᶠ n : ℕ in atTop, F n ≤ q*n := by
  obtain ⟨A,ha,h⟩ := a
  filter_upwards [h,log_small hq A 1] with n h g
  exact h.2.trans (by simpa using g)

lemma Poly.mul (a : Poly F) (b : Poly G) : Poly (fun n => F n*G n) := by
  obtain ⟨A,ha,h⟩ := a
  obtain ⟨B,hb,g⟩ := b
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [h,g] with n h g
  rw [add_mul,exp_add]
  exact ⟨mul_nonneg h.1 g.1,mul_le_mul h.2 g.2 g.1 (exp_pos _).le⟩

lemma Poly.add (a : Poly F) (b : Poly G) : Poly (fun n => F n+G n) := by
  obtain ⟨A,ha,h⟩ := a
  obtain ⟨B,hb,g⟩ := b
  refine ⟨1+(A+B),by positivity,?_⟩
  filter_upwards [h,g,x_large 1] with n h g ht
  refine ⟨add_nonneg h.1 g.1,?_⟩
  rw [add_mul,one_mul,exp_add]
  have hn : 0 ≤ x n := zero_le_one.trans ht
  have h₂ : 2 ≤ exp (x n) := by linarith only [add_one_le_exp (x n),ht]
  apply le_trans _ (mul_le_mul_of_nonneg_right h₂ (exp_pos _).le)
  rw [two_mul]
  exact add_le_add (h.2.trans (exp_le_exp.mpr (by gcongr; linarith)))
    (g.2.trans (exp_le_exp.mpr (by gcongr; linarith)))

lemma poly_id : Poly (fun n => n) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [x,exp_log (show 0 < (n:ℝ) by positivity)]

lemma poly_const {c : ℝ} (h : 0 ≤ c) : Poly (fun _ => c) := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [x_large c] with n hn
  rw [one_mul]
  exact ⟨h,by linarith only [add_one_le_exp (x n),hn]⟩

lemma Poly.ceil (a : Poly F) : Poly (fun n => ⌈F n⌉₊) := by
  obtain ⟨A,hA,h⟩ := a.add (poly_const zero_le_one)
  obtain ⟨_,_,g⟩ := a
  refine ⟨A,hA,?_⟩
  filter_upwards [h,g] with n h g
  exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one g.1).le.trans h.2⟩

lemma Poly.pow (a : Poly F) (i : ℕ) : Poly (fun n => F n^i) := by
  induction i with
  | zero => simpa using poly_const zero_le_one
  | succ i ih => simpa only [pow_succ] using ih.mul a

lemma Slow.power {f : ℕ → ℕ} (a : Slow (fun n => f n)) (hq : 1 < q) :
    Poly (fun n => q^f n) := by
  have h := (a.scale (log_pos hq)).exponential
  simpa only [mul_comm (log q),exp_nat_mul,exp_log (zero_lt_one.trans hq)] using h

lemma slow_x : Slow x := by
  refine ⟨1,one_pos,?_⟩
  filter_upwards [x_large 0] with n h
  simp [h]

lemma Slow.ceil (a : Slow F) : Slow (fun n => ⌈F n⌉₊) := by
  obtain ⟨A,hA,h⟩ := a
  refine ⟨A+1,by positivity,?_⟩
  filter_upwards [h,x_large 1] with n h hx
  exact ⟨Nat.cast_nonneg _,(Nat.ceil_lt_add_one h.1).le.trans (by linarith only [h.2,hx])⟩
end Scale

end
end Collatz.B2
