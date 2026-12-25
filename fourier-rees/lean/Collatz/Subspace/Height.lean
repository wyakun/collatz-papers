module

public import Collatz.Subspace.Width

/-!
# The height exponent can be fixed before choosing the frequencies
-/

@[expose] public section

namespace Collatz.Subspace

open Filter

noncomputable section

variable {σ C : ℝ} {m e s r : ℕ} {b c : ℤ}

lemma height_est (hb : 2 ≤ b ∧ b ≤ 4) (hc : 2 ≤ c ∧ c ≤ 4) (m e : ℕ) :
    2*b^m*c^e ≤ 2^(1+2*(m+e)) := by
  have h₁ := pow_le_pow_left₀ (show 0 ≤ b by omega) hb.2 m
  have h₂ := pow_le_pow_left₀ (show 0 ≤ c by omega) hc.2 e
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (pow_nonneg (by omega) _) (by positivity))
    (by norm_num : (0:ℤ) ≤ 2)
  rw [← pow_add] at h
  rw [pow_add,pow_one,pow_mul]
  norm_num
  linarith only [h]

lemma scale_height (hb : 2 ≤ b ∧ b ≤ 4) (hc : 2 ≤ c ∧ c ≤ 4)
    (hh : 16 ≤ σ*s) (hs : 1 ≤ s) (hr : 1+2*C ≤ σ*r/8)
    (hme : (m:ℝ)+e ≤ C*s) :
    2*b^m*c^e ≤ scale σ s ^ r := by
  rw [scale,← pow_mul]
  refine (height_est hb hc _ _).trans (pow_le_pow_right₀ (by norm_num) ?_)
  have h₁ := mul_le_mul_of_nonneg_right (width hh).1 (Nat.cast_nonneg r)
  have h₂ := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg s)
  have h₃ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₄ : 1+2*((m:ℝ)+e) ≤ (bits σ s:ℝ)*r := by
    unfold bits
    linarith only [hme,h₁,h₂,h₃]
  exact_mod_cast h₄

lemma large_parameter (hσ : 0 < σ) (T : ℤ) :
    ∀ᶠ s : ℕ in atTop, 1 ≤ s ∧ 16 ≤ σ*s ∧ (T:ℝ) ≤ σ*s/8 := by
  obtain ⟨s₀,h₀⟩ := exists_nat_ge ((16+8*|(T:ℝ)|)/σ)
  filter_upwards [eventually_ge_atTop s₀,eventually_ge_atTop 1] with s hs hs'
  have h : 16+8*|(T:ℝ)| ≤ s*σ := (div_le_iff₀ hσ).mp (h₀.trans (Nat.cast_le.mpr hs))
  exact ⟨hs',by linarith [abs_nonneg (T:ℝ)],by linarith [le_abs_self (T:ℝ)]⟩

end

end Collatz.Subspace
