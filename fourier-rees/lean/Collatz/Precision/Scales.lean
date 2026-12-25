module

public import Collatz.Precision.Inputs

/-!
# Fitting the smoothing window inside a linear band
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

variable {u v w A C : ℝ} {s h p : ℕ}

theorem Fits.mono (hk : Fits v s h p) (hv : v ≤ w) :
    Fits w s h p := le_trans hk (radius_mono hv s)

lemma Fits.noBinary (hk : Fits v s h p) : Fits v s h 0 := by
  have hl : K h 0 ≤ K h p := Nat.mul_le_mul_left _ (N_mono (Nat.zero_le _))
  exact (Nat.cast_le.mpr hl).trans hk

lemma Fits.binary (hk : Fits v s h p) : (N p:ℝ) ≤ radius v s := by
  have he : N p ≤ K h p := Nat.le_mul_of_pos_left _ (M_pos _)
  exact (Nat.cast_le.mpr he).trans hk

lemma Fits.modulus (hk : Fits v s h p) : K h p < cutoff v s :=
  Nat.lt_succ_of_le (Nat.le_floor hk)

theorem cube (hv : 6*v ≤ w) (s : ℕ) :
    (radius (2*v) s)^3 ≤ (cutoff w s:ℝ) := by
  have he : (radius (2*v) s)^3 = radius (6*v) s := by
    rw [radius_eq,radius_eq,← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [he]
  apply (radius_mono hv s).trans
  rw [cutoff,Nat.cast_succ]
  exact (Nat.lt_floor_add_one _).le

theorem smoothing_decay (hv : 0 < v) (A : ℝ) :
    ∀ᶠ s : ℕ in atTop, radius v s / radius (2*v) s ≤ loss A s := by
  have he : (2:ℝ)^v < (2:ℝ)^(2*v) :=
    rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  filter_upwards [exp_le (by positivity) ((div_lt_one (by positivity)).mpr he) A] with s hs
  rwa [div_pow] at hs

theorem displacement_decay (hv : v < 1) (A : ℝ) :
    ∀ᶠ s : ℕ in atTop, radius v s / N s ≤ loss A s := by
  have he : (2:ℝ)^v < 2 := by
    simpa using rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) hv
  filter_upwards [exp_le (by positivity) ((div_lt_one (by positivity)).mpr he) A] with s hs
  rw [N,Nat.cast_pow,Nat.cast_ofNat,radius,← div_pow]
  exact hs

theorem shrink (hu : 0 < u) (hw : 0 < w) :
    ∃ v : ℝ, 0 < v ∧ v < 1 ∧ v ≤ u ∧ 6*v ≤ w := by
  refine ⟨min (1/2) (min u (w/6)),by positivity,?_,?_,?_⟩
  · exact (min_le_left _ _).trans_lt (by norm_num)
  · exact (min_le_right _ _).trans (min_le_left _ _)
  have h := (min_le_right (1/2:ℝ) (min u (w/6))).trans (min_le_right _ _)
  linarith

end

end Collatz.Precision
