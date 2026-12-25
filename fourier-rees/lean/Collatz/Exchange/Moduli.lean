module

public import Collatz.Exchange.Ranges
public import Collatz.Precision.Scales

/-!
# Width and exponent budgets in the two reading conventions
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Precision Fourier

variable {s r h e D b n i l : ℕ} {p v : ℝ} {x : Bits (2*D)}

lemma fits_steps (ht : Fits v s h l) : (h:ℝ) ≤ v*s ∧ (l:ℝ) ≤ v*s := by
  have h₂ : (2:ℝ)^l ≤ (2:ℝ)^(v*s) := by
    rw [← GapLaw.radius_eq]
    simpa [Rees.N] using Precision.Fits.binary ht
  have h₃ : (2:ℝ)^h ≤ (2:ℝ)^(v*s) := by
    rw [← GapLaw.radius_eq]
    apply le_trans _ ht
    have he : 2^h ≤ Rees.K h l := by
      apply le_trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) h)
      exact Nat.le_mul_of_pos_right _ (Rees.N_pos _)
    exact_mod_cast he
  rw [← rpow_natCast] at h₂ h₃
  constructor
  · by_contra! hh
    exact (not_lt.mpr h₃) (rpow_lt_rpow_of_exponent_lt (by norm_num) hh)
  by_contra! hh
  exact (not_lt.mpr h₂) (rpow_lt_rpow_of_exponent_lt (by norm_num) hh)

theorem limits (hw : Row p n s) (hs : 2*2^(r+1) ≤ s)
    (hl : 2 ≤ σ r*s) (hv : v ≤ σ r/8) (hk : Fits v s h l) (hi : i < r) :
    Range p v s r (level n i) h ((piece n i).start+l+2) := by
  obtain ⟨h₁,h₂⟩ := fits_steps hk
  refine ⟨hw.bias,hl,hv,?_,hw.at_most i,h₁,?_⟩
  · unfold σ
    linarith only [hw.budget hs hi]
  have h₃ : (piece n i).start ≤ n := by have := start_piece n i; omega
  have h₄ := (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr h₃) hw.bias.1.le).trans
    hw.mean_le
  have h₅ := (mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) l) hw.bias.2.le).trans h₂
  have h₆ : v ≤ 1 := by linarith [σ_small r]
  have h₇ : (2:ℝ) ≤ s := by exact_mod_cast hw.large
  push_cast
  linarith [mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) s) h₆,hw.bias.2]

lemma lower_modulus (g : Range p v s r D h e) (hx : Admissible p D b x)
    {k : ℤ} (hk : k ∈ band (cutoff v s)) {j : ℕ} (hj : j ≤ D) :
    2*|k| < (grid (b+h) e x).A j := by
  have hm := (g.heights hx hj).1
  have he : 1+v*s < height (b+h) x j := by
    linarith [g.low,g.scale,mul_le_mul_of_nonneg_right g.width (Nat.cast_nonneg (α := ℝ) s)]
  have hu : 2 * |(k:ℝ)| < (3:ℝ)^(height (b+h) x j) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (narrow_band v s k hk).2 two_pos.le)
    rw [← show (2:ℝ)^(1+v*s) = 2*2^(v*s) by rw [rpow_add (by norm_num : (0:ℝ) < 2),rpow_one]]
    apply lt_of_lt_of_le _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) _)
    rw [← rpow_natCast]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) he
  change 2*|k| < (3:ℤ)^(height (b+h) x j)
  exact_mod_cast hu

end

end Collatz.Exchange
