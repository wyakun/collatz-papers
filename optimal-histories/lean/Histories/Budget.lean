module

public import Histories.Sparse
public import Histories.Power
public import Histories.Fixed

/-! Three-halves to first moments. The explicit coefficient 28 accounts for all increases of individual masses. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

lemma row_unit (hy : y ∈ active n) : y%3 ≠ 0 := by
  obtain ⟨x,hx,rfl⟩ := row_exists (mem_rows.mp (mem_active.mp hy).1).2 (mem_active.mp hy).2
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.depth.ne'
  exact unit_end (last_eq k x)

lemma card_active (n : ℕ) : 3*(active n).card ≤ 2*3^n := by
  cases n with
  | zero =>
    have hz : active 0 = ∅ := by ext; simp [mem_active]
    simp [hz]
  | succ n =>
    have h : (active (n+1)).card ≤ 2*3^n := by
      rw [← card_range (2*3^n)]
      apply card_le_card_of_injOn (fun y => y / 3)
      · intro y hy
        have h := (mem_rows.mp (mem_active.mp hy).1).1
        rw [pow_succ,← mul_assoc] at h
        exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)
      intro x hx y hy he
      have h₁ := (mem_rows.mp (mem_active.mp hx).1).2
      have h₂ := (mem_rows.mp (mem_active.mp hy).1).2
      have h₃ := row_unit hx
      have h₄ := row_unit hy
      change x/3 = y/3 at he
      omega
    rw [pow_succ]
    omega

lemma active_one (hn : 0 < n) : 1 ∈ active n := by
  simpa using (mem_labels'.mp (label_one hn)).2

lemma size_pos (hn : 0 < n) : 0 < size n := by
  apply rpow_pos_of_pos
  apply div_pos _ (by positivity)
  refine sum_pos' (fun _ hy => power_nn (active_nn hy)) ⟨1,active_one hn,?_⟩
  exact power_pos ((inc_pos_iff (by decide : 1%2=1)).mp (mem_active.mp (active_one hn)).2)

lemma young {b h : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) :
    3*h*b ≤ 2*power b + h^3 := by
  have hd := mul_nonneg (sq_nonneg (√b - h))
    (show 0 ≤ 2*√b + h by positivity)
  unfold power
  have he : 2*b*√b + h^3 - 3*h*b = (√b-h)^2 * (2*√b+h) := by
    nth_rw 1 [← sq_sqrt hb]
    conv_lhs => rhs; rw [← sq_sqrt hb]
    ring
  linarith only [hd,he]

lemma mean_ineq (n : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    3*h * meanJump n ≤ 2 * moment n + (2/3)*h^3 := by
  have h₁ : 3*h * (∑ y ∈ active n, jump n y) ≤
      2 * (∑ y ∈ active n, power (jump n y)) + (active n).card * h^3 := by
    simpa only [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      using sum_le_sum (s := active n) (fun _ hy => young (active_nn hy) hh)
  have hc : (3:ℝ)*(active n).card ≤ 2*3^n := by exact_mod_cast card_active n
  have h₂ := mul_le_mul_of_nonneg_right hc (pow_nonneg hh 3)
  rw [meanJump,moment]
  field_simp
  linarith only [h₁,h₂]

theorem mean_bound (hn : 0 < n) : meanJump n ≤ 874/1000 * size n := by
  have h := size_pos hn
  have hs := sqrt_pos_of_pos h
  have hm := mean_ineq n (show (0:ℝ) ≤ 1145/1000 * √(size n) by positivity)
  rw [← power_size n,power,mul_pow,show (√(size n))^3 = size n * √(size n) by
    rw [pow_succ,sq_sqrt h.le]] at hm
  apply (mul_le_mul_iff_right₀ hs).mp
  linarith only [hm,mul_pos h hs]

theorem strict_budget (hn : 0 < n) : births n + 28 * size (n+1) < 28 * size n := by
  have h := size_step hn
  unfold ratio at h
  linarith only [h, births_bound hn, mean_bound hn, size_pos hn]

end
end Collatz.Histories
