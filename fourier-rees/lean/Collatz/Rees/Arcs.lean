module

public import Collatz.Rees.Box
public import Collatz.Fourier.Scale

/-!
# The two half-open tests for a canonical pair
-/

@[expose] public section

namespace Collatz.Rees

open Finset Function Fourier

noncomputable section

namespace Schedule

variable (G : Schedule)

lemma Y_mem (s h p : ℕ) : 0 ≤ G.Y s h p ∧ G.Y s h p < 1 := by
  rw [Y,div_lt_one (mul_pos (M_real _) (M_real _))]
  exact ⟨by positivity,by exact_mod_cast G.target_lt s h p⟩

lemma X_mem (s h p : ℕ) : 0 ≤ G.X s h p ∧ G.X s h p < 1 := by
  rw [X,div_lt_one (mul_pos (N_real _) (N_real _))]
  exact ⟨by positivity,by exact_mod_cast G.source_lt s h p⟩

theorem Y_box (s h p t : ℕ) :
    G.center s h p = t ↔
      (t:ℝ)/K h p ≤ G.Y s h p ∧ G.Y s h p < (t:ℝ)/K h p + 1/K h p := by
  rw [G.Y_eq]
  exact part_of_box (K_real _ _) (by positivity) ((div_lt_one (M_real _)).mpr
    (by exact_mod_cast G.u_lt s))

theorem X_box (s h p t : ℕ) :
    G.center s h p = t ↔
      (t:ℝ)/K h p ≤ G.X s h p ∧ G.X s h p < (t:ℝ)/K h p + 1/K h p := by
  rw [G.X_eq]
  exact part_of_box (K_real _ _) (by positivity) ((div_lt_one (N_real _)).mpr
    (by exact_mod_cast G.n_lt s))

end Schedule

end

end Collatz.Rees
