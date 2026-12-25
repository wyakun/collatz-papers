module

public import Collatz.RealDecay.Comparison

/-!
# An onset uniform in all initial states
-/

@[expose] public section

namespace Collatz.RealDecay

open Finset Classical Filter Topology Real Rates Powers MarkSpacing RealWindow RealGrid
open Watch
open Exchange (grid)
open Precision (δ)

noncomputable section

theorem cutoff (C : ℝ) :
    ∃ i₀ : ℕ, 33 ≤ i₀ ∧ ∀ i ≥ i₀, Large C (level i) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (C*243 / δ)
  refine ⟨32*n+33,by omega,?_⟩
  intro i hi
  have hi' : n ≤ level i := by unfold level; omega
  have hv : (n:ℝ) ≤ (v (level i):ℝ) :=
    by exact_mod_cast hi'.trans (v_large _).le
  have hw : (v (level i):ℝ) ≤ (v (level i):ℝ)^4 :=
    (pow_one _).symm.le.trans (pow_le_pow_right₀ (v_real (level i)) (by decide))
  rw [Large,mul_comm δ]
  exact (div_lt_iff₀ Precision.δ_pos).mp (hn.trans_le (hv.trans hw))

lemma initial_bound {b : ℝ} (hb : 0 < b) {i j : ℕ} (hi : i ≤ j) :
    1 ≤ exp (b*j) * exp (-b*i) := by
  rw [← exp_add,one_le_exp_iff]
  linarith only [mul_le_mul_of_nonneg_left
    (show (i:ℝ) ≤ j by exact_mod_cast hi) hb.le]

end

end Collatz.RealDecay
