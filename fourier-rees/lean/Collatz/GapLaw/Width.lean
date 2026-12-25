module

public import Collatz.GapLaw.Lower
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Trading a small amount of width for any power saving
-/

@[expose] public section

namespace Collatz.GapLaw

open Filter Topology Function Finset Fourier Rees Matching Real
open Classical

noncomputable section

def loss (A : ℝ) (s : ℕ) := 1/(s:ℝ)^A

variable {ε u v A a : ℝ}

lemma loss_pos (A : ℝ) {s : ℕ} (hs : 0 < s) : 0 < loss A s := by
  unfold loss
  positivity

theorem loss_zero (ha : 0 < A) : Tendsto (loss A) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)

theorem exp_le (h : 0 ≤ a) (ha : a < 1) (A : ℝ) :
    ∀ᶠ s : ℕ in atTop, a^s ≤ loss A s := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one ⌈A⌉₊
    (show |a| < 1 by rwa [abs_of_nonneg h])
  filter_upwards [eventually_gt_atTop 0,ht.eventually (Iio_mem_nhds zero_lt_one)] with s hs he
  rw [loss,le_div_iff₀ (by positivity),mul_comm]
  have hc : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s from hs)
  have hp := rpow_le_rpow_of_exponent_le hc (Nat.le_ceil A)
  rw [rpow_natCast] at hp
  exact (mul_le_mul_of_nonneg_right hp (pow_nonneg h _)).trans (le_of_lt he)

/-- u is both the allowed lower margin in n/s and an upper
bound for the final precision exponent. -/
structure Margin (ε u : ℝ) : Prop where
  pos : 0 < u
  le : u ≤ ε
  budget : (2:ℝ)^u * cutBase ε u < 1

lemma budget_at_zero (he : 0 < ε) : (2:ℝ)^(0:ℝ) * cutBase ε 0 < 1 := by
  rw [cutBase,rpow_zero,one_mul,one_mul,div_lt_one (by positivity)]
  linarith

theorem margin_exists (he : 0 < ε) : ∃ u, Margin ε u := by
  have hc : ContinuousAt (fun x : ℝ => (2:ℝ)^x * cutBase ε x) 0 := by
    unfold cutBase
    have ht := continuousAt_const_rpow (b := 0) (show (2:ℝ) ≠ 0 by norm_num)
    exact ht.mul (ht.mul continuousAt_const)
  have h₁ : ∀ᶠ x in 𝓝[>] (0:ℝ), (2:ℝ)^x * cutBase ε x < 1 :=
    (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds (budget_at_zero he))
  have h₂ : ∀ᶠ x in 𝓝[>] (0:ℝ), x < ε :=
    (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds
  obtain ⟨u,hu,ht,hp⟩ := (h₁.and (h₂.and self_mem_nhdsWithin)).exists
  exact ⟨u,hp,ht.le,hu⟩

theorem absorbed (he : 0 < ε) (hu : Margin ε u) (hv : v ≤ u) (A : ℝ) :
    ∀ᶠ s : ℕ in atTop, radius v s * cutBase ε u ^ s ≤ loss A s := by
  have hc : 0 < cutBase ε u := by unfold cutBase; positivity
  filter_upwards [exp_le (by positivity) hu.budget A] with s hs
  rw [mul_pow] at hs
  exact (mul_le_mul_of_nonneg_right (radius_mono hv s) (by positivity)).trans hs

end

end Collatz.GapLaw
