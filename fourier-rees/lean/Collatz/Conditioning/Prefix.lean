module

public import Collatz.Conditioning.Condition

/-!
# A finite density bound for a partial observation
-/

@[expose] public section

namespace Collatz.Conditioning

open Finset Rates Powers

noncomputable section

variable {p : ℝ} {l u m : ℕ}

/-- The independent majorant only needs to dominate f on the
conditioning event. It may be evaluated on arbitrary other paths. -/
theorem prefix_bound (hp : Bias p) (hm : ((l+u:ℕ):ℝ)*p=m) (hm' : m ≤ l+u)
    (f : Bits (l+u) → ℝ) (g : Bits l → ℝ) (hg : ∀ w, 0 ≤ g w)
    (hf : ∀ (a : Bits l) (b : Bits u), count (Fin.append a b) = m → f (Fin.append a b) ≤ g a) :
    fixed m f ≤ ((((l+u:ℕ):ℝ)+1)/(u+1)) * E p g := by
  apply le_of_mul_le_mul_left _ (mean_pos hp hm')
  rw [conditional _ hm',E_append,← mul_assoc,← E_mul]
  apply E_mono hp
  intro a
  let k := m-count a
  trans g a*atom p u k
  · rw [atom,prob,← E_mul]
    apply E_mono hp
    intro b
    by_cases he : count (Fin.append a b) = m
    · have he' : count b = k := by unfold k; rw [count_append] at he; omega
      rw [ite_eq_left he,ite_eq_left he',mul_one]
      exact hf a b he
    rw [ite_eq_right he]
    split
    · rw [mul_one];exact hg a
    rw [mul_zero]
  rw [mul_comm _ (g a),mul_comm (atom _ _ _)]
  exact mul_le_mul_of_nonneg_left (atom_comparison hp hm hm' (Nat.le_add_left _ _) k) (hg a)

theorem prefix_fraction {η : ℝ} (hp : Bias p) (hm : ((l+u:ℕ):ℝ)*p=m) (hm' : m ≤ l+u)
    (hη : 0 < η) (hη' : η ≤ 1) (hu : η*((l+u:ℕ):ℝ) ≤ u)
    (f : Bits (l+u) → ℝ) (g : Bits l → ℝ) (hg : ∀ w, 0 ≤ g w)
    (hf : ∀ (a : Bits l) (b : Bits u), count (Fin.append a b) = m → f (Fin.append a b) ≤ g a) :
    fixed m f ≤ (1/η)*E p g :=
  (prefix_bound hp hm hm' f g hg hf).trans
    (mul_le_mul_of_nonneg_right (ratio_bound hη hη' hu) (E_nonneg hp hg))

end

end Collatz.Conditioning
