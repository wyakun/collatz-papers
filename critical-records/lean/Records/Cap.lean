module

public import Records.Coding

/-! Kernel-checkable upper bounds over all histories, including unbounded gaps. Setting g to zero tests just the intercept. Positive g compares gain first and then intercept. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Examples

variable {n k y x z p r q g a : ℕ} {f m : ℝ}

def safe (g p r q : ℕ) (f m : ℝ) : Prop :=
  q*f < g ∨ ((g=0 ∨ q*f ≤ g) ∧ q*m+r ≤ p)

def enough (n g p r q : ℕ) : Bool :=
  decide (q*3^n < g*2^n ∨ ((g=0 ∨ q*3^n ≤ g*2^n) ∧
    q*3^n + r*2^n ≤ (p+q)*2^n))

lemma path_bound (h : Path x y k f m) (hk : k ≤ n) :
    f ≤ (3/2:ℝ)^n ∧ m+1 ≤ (3/2:ℝ)^n := by
  have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3/2) hk
  refine ⟨?_,by linarith only [h.intercept.2,hu]⟩
  apply le_trans _ hu
  obtain ⟨d,_,hc,hg,_⟩ := h.encode
  rw [hg]
  rw [div_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (hc ▸ count_le (bits x d)))

lemma by_cap (h : enough n g p r q = true) (hf : f ≤ (3/2:ℝ)^n)
    (hm : m+1 ≤ (3/2:ℝ)^n) : safe g p r q f m := by
  rw [div_pow] at hf hm
  have h₁ : (q:ℝ)*f*2^n ≤ q*3^n := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (by positivity)).mp hf) (by positivity)
  have h₂ : (q:ℝ)*(m+1)*2^n ≤ q*3^n := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (by positivity)).mp hm) (by positivity)
  have hp : 0 < (2:ℝ)^n := by positivity
  unfold enough at h
  rcases of_decide_eq_true h with ht|⟨ht,he⟩
  · exact Or.inl ((mul_lt_mul_iff_left₀ hp).mp (h₁.trans_lt (by exact_mod_cast ht)))
  refine Or.inr ⟨ht.imp_right (fun hc => (mul_le_mul_iff_left₀ hp).mp
    (h₁.trans (by exact_mod_cast hc))),?_⟩
  apply (mul_le_mul_iff_left₀ hp).mp
  have he' : (q:ℝ)*3^n+r*2^n ≤ (p+(q:ℝ))*2^n := by exact_mod_cast he
  linarith only [h₂,he']

lemma step_safe
    (h : safe (2^a*g) (2^a*p) (2^a*r+q) (3*q) f m) :
    safe g p r q (f*scale a) (up a m) := by
  unfold safe at *
  push_cast at h
  rw [scale,up,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  have hp : (0:ℝ) < 2^a := by positivity
  rcases h with h|⟨h,h'⟩
  · exact Or.inl ((div_lt_iff₀ hp).mpr (by linarith only [h]))
  refine Or.inr ⟨?_,?_⟩
  · rcases h with e|e
    · exact Or.inl ((mul_eq_zero.mp e).resolve_left (by positivity))
    exact Or.inr ((div_le_iff₀ hp).mpr (by linarith only [e]))
  rw [← le_sub_iff_add_le,div_le_iff₀ hp]
  linarith only [h']

lemma longer {b : ℕ} (h : safe g p r q (f*scale a) (up a m))
    (hf : 0 ≤ f) (hm : 0 ≤ m) (hab : a ≤ b) :
    safe g p r q (f*scale b) (up b m) := by
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab
  have hs : scale b ≤ scale a :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) he
  have hu : up b m ≤ up a m :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) he
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hf)
    (Nat.cast_nonneg (α := ℝ) q)
  exact h.imp (fun hv => ht.trans_lt hv) (fun ⟨h₁,h₂⟩ =>
    ⟨h₁.imp_right ht.trans, (add_le_add_left
      (mul_le_mul_of_nonneg_left hu (by positivity)) _).trans h₂⟩)

end Examples

end
end Collatz.B2
