module

public import Collatz.Subspace.Frequencies
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The integer scale of a linear band
-/

@[expose] public section

namespace Collatz.Subspace

open Filter

noncomputable section

def bits (σ : ℝ) (s : ℕ) := ⌊σ*s/4⌋₊

def scale (σ : ℝ) (s : ℕ) : ℤ := 2^(bits σ s)

variable {σ v : ℝ} {s m : ℕ} {T k k' : ℤ}

theorem width {t : ℝ} (ht : 16 ≤ t) :
    t/8 ≤ (⌊t/4⌋₊:ℝ) ∧ t/8+1 ≤ (⌊t/4⌋₊:ℝ) ∧ (⌊t/4⌋₊:ℝ) ≤ t/4 := by
  have h₁ := Nat.lt_floor_add_one (t/4)
  have h₂ := Nat.floor_le (by linarith : 0 ≤ t/4)
  exact ⟨by linarith,by linarith,h₂⟩

lemma scale_large (hh : 16 ≤ σ*s) (ht : (T:ℝ) ≤ σ*s/8) : T < scale σ s := by
  have h : T ≤ bits σ s := by exact_mod_cast ht.trans (width hh).1
  exact h.trans_lt (by unfold scale; exact_mod_cast (Nat.lt_two_pow_self (n := bits σ s)))

lemma scale_diff (hh : 16 ≤ σ*s) (hv : v ≤ σ/8)
    (hk : |(k:ℝ)| ≤ 2^(v*s)) (hk' : |(k':ℝ)| ≤ 2^(v*s)) :
    |k'-k| ≤ scale σ s := by
  have h₁ := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg s)
  have hc : v*s+1 ≤ (bits σ s:ℝ) := by unfold bits; linarith [(width hh).2.1]
  have h₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hc
  rw [Real.rpow_natCast,Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0)] at h₂
  have h₃ : |(k':ℝ)-k| ≤ (2:ℝ)^bits σ s := by
    linarith only [h₂,hk,hk',abs_sub (k':ℝ) k]
  unfold scale
  exact_mod_cast h₃

lemma scale_lower {b : ℤ} (hb : 2 ≤ b) (hh : 16 ≤ σ*s) (hm : σ*s ≤ m) :
    scale σ s < b^m ∧ scale σ s ^ 2 ≤ b^m ∧ scale σ s ^ 3 ≤ b^m := by
  have h₁ : bits σ s * 3 ≤ m := by
    have : (bits σ s:ℝ) * 3 ≤ m := by unfold bits; linarith [(width hh).2.2]
    exact_mod_cast this
  have h₂ : bits σ s < m := by
    have : (bits σ s:ℝ) < m := by unfold bits; linarith [(width hh).2.2]
    exact_mod_cast this
  have h := pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 2) hb m
  unfold scale
  rw [← pow_mul,← pow_mul]
  exact ⟨(pow_lt_pow_right₀ (by norm_num) h₂).trans_le h,
    (pow_le_pow_right₀ (by norm_num) (by omega)).trans h,
    (pow_le_pow_right₀ (by norm_num) h₁).trans h⟩

end

end Collatz.Subspace
