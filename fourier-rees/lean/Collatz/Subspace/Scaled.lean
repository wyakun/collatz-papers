module

public import Collatz.Subspace.Separation

/-!
# Uniform linear separation with the finite-place Subspace Theorem
-/

@[expose] public section

namespace Collatz.Subspace

open Filter

noncomputable section

/-- One threshold for both bases, all narrower bands, and every
segment satisfying the three displayed bounds. The starting point
of the segment is indexed by zero. -/
theorem linear_compact (ext : External.Schlickewei23) {σ : ℝ} (hσ : 0 < σ) (C : ℝ) :
    ∀ᶠ s : ℕ in atTop, ∀ (v : ℝ), v ≤ σ/8 →
      ∀ (b c : ℤ) (h : b = 2 ∧ c = 3 ∨ b = 3 ∧ c = 2)
        (M E : ℕ → ℕ) (hm : Antitone M) (he : Monotone E) (n : ℕ),
        σ*s ≤ M 0 → σ*s ≤ ((E n-E 0:ℕ):ℝ) → (M 0:ℝ)+E n ≤ C*s →
        Separated (Grid.ofPowers b c h M E hm he) n s v := by
  obtain ⟨r,hr,hr'⟩ := height_power hσ C
  obtain ⟨T,_,sep⟩ := frequency_scale ext hr
  filter_upwards [large_parameter hσ T] with s hs
  intro v hv b c h M E hm he n hM hE hC k k' hk hk' hsame
  apply sep (scale σ s) (scale_large hs.2.1 hs.2.2) _ _ k k' hsame
    (scale_diff hs.2.1 hv hk hk')
  · exact (scale_lower (by omega : 2 ≤ b) hs.2.1 hM).2.1
  · rw [Grid.growth_powers]
    exact (scale_lower (by omega : 2 ≤ c) hs.2.1 hE).2.2
  exact scale_height (b := b) (c := c) (by omega) (by omega) hs.2.1 hs.1 hr' hC

end

end Collatz.Subspace
