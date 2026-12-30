module

public import Energy.Increment.Phase

@[expose] public section

/-! Dilation of smooth functions and the phase offset in a cell.
No continuity is assumed of the distribution of these offsets. -/

namespace Energy.Increment.Grid
open Gaussian Real Edge
noncomputable section

lemma dilation_lip {f g : ℝ → ℝ} (h : ∀ z, HasDerivAt f (g z) z) (hg : Decay g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t z, 1 ≤ t → |f (t*z)-f z| ≤ C*(t-1) := by
  obtain ⟨C,hC,hb⟩ := hg.shift.bound
  refine ⟨C,hC,fun t z ht => ?_⟩
  have hd (s : ℝ) (_ : s ∈ Set.Icc 1 t) :
      HasDerivAt (fun r => f (r*z)) (z*g (s*z)) s := by
    apply ((h (s*z)).comp s ((hasDerivAt_id' s).mul_const z)).congr_deriv
    ring
  simpa only [one_mul] using (segment_bound ht hd (C := C) (by
    intro s hs
    have hh := hb (s*z)
    rw [mul_assoc,abs_mul,abs_of_pos (by linarith [hs.1] : 0 < s)] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) hs.1).trans hh))

def lead (v y : ℝ) := corr y/2 + pdf y*v

lemma unit_two (n : ℕ) : r n = unit n / 2 := by rw [r,unit]; ring

def phaseSum (k : ℕ) (u z : ℝ) := z + phase (u+((k:ℝ)/2-z))

lemma cell_bound (k v : ℕ) : |value k v| ≤ rangeSlope*scale k := by
  simpa only [value,add_sub_cancel_right] using! in_range (cell_right k v)

lemma phaseSum_bound (k v : ℕ) (u : ℝ) :
    |phaseSum k u (value k v)| ≤ (rangeSlope+2)*scale k := by
  apply (abs_add_le _ _).trans
  exact (add_le_add (cell_bound k v) (phase_le _)).trans (by linarith [scale_one k])

end
end Energy.Increment.Grid
