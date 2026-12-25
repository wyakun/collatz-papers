module

public import Collatz.Conditioning.Weighted

/-!
# From independent pairs to a conditioned segment
-/

@[expose] public section

namespace Collatz.Conditioning

open Finset Rates Powers

noncomputable section

variable {p β γ η C : ℝ} {l u m : ℕ} {w t : Bits l → ℕ}

/-- The endpoint of an observation window can differ from the
endpoint of the segment. The count in the negative term
may include extra successes outside the observed prefix. -/
theorem segment (hp : Bias p) (hm : ((l+u:ℕ):ℝ)*p=m) (hm' : m ≤ l+u)
    (hη : 0 < η) (hη' : η ≤ 1) (hu : η*((l+u:ℕ):ℝ) ≤ u)
    (h : Predictable w t) (hγ : 0 ≤ γ) (hg : gate p β γ ≤ 1)
    (c : Bits l → ℝ) (hc : E p (fun i => Real.exp (-β*w i+c i)) ≤ C)
    (T : Bits (l+u) → ℕ) (cost : Bits (l+u) → ℝ)
    (ht : ∀ (a : Bits l) (b : Bits u), count (Fin.append a b) = m →
      t a ≤ T (Fin.append a b) ∧ cost (Fin.append a b) ≤ c a) :
    fixed m (fun i => Real.exp (-γ*T i + cost i/2)) ≤ (1/η)*((1+C)/2) := by
  refine le_trans (prefix_fraction hp hm hm' hη hη' hu _ (fun i =>
    Real.exp (-γ*t i + c i/2)) (fun _ => (Real.exp_pos _).le) ?_)
    (mul_le_mul_of_nonneg_left (tilted_mean c h hp hg hc) (by positivity))
  intro a b he
  obtain ⟨h₁,h₂⟩ := ht a b he
  rw [Real.exp_le_exp]
  have hr := mul_le_mul_of_nonpos_left (Nat.cast_le (α := ℝ) |>.mpr h₁) (neg_nonpos.mpr hγ)
  linarith only [hr,h₂]

end

end Collatz.Conditioning
