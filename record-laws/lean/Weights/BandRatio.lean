module

public import Weights.Jumps
public import Records.Coefficient

/-! The factor of two comparing the restricted mean jump to the earlier coefficient. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates Histories

def bandJump (D : ℝ) (n : ℕ) :=
  ∑ S ∈ Band.slots D n, ∑ x ∈ labels n with dur n x = S,
    Histories.margin n x / (2:ℝ)^S

theorem band_ratio {n : ℕ} (hn : 0 < n) (D : ℝ) :
    bandJump D n = 2 * Energy.coefficient D n := by
  rw [bandJump,Energy.coefficient,mul_sum]
  apply sum_congr rfl
  intro S _
  have he := duration_slice hn (le_refl 0) S
  rw [selected_zero] at he
  rw [he,← sum_div,Energy.mean,Energy.total,Energy.base,Rees.N,Nat.cast_pow,Nat.cast_ofNat,pow_succ]
  simp_rw [margin_eq]
  ring

end
end Collatz.Weights
