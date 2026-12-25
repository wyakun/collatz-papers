module

public import Collatz.Subspace.Height

/-!
# Unconditional separation at large growth
-/

@[expose] public section

namespace Collatz.Subspace

open Filter

noncomputable section

/-- Equality of every carry along a segment determines the frequency
inside a prescribed exponential window. -/
def Separated (g : Grid) (n s : ℕ) (v : ℝ) :=
  ∀ k k' : ℤ, |(k:ℝ)| ≤ 2^(v*s) → |(k':ℝ)| ≤ 2^(v*s) → g.Same n k k' → k = k'

variable {σ : ℝ}

/-- With enough growth in the inverse modulus there is no height condition
and no input from Diophantine approximation. -/
theorem linear_sparse (hσ : 0 < σ) :
    ∀ᶠ s : ℕ in atTop, ∀ (v : ℝ), v ≤ σ/8 →
      ∀ (b c : ℤ) (h : b = 2 ∧ c = 3 ∨ b = 3 ∧ c = 2)
        (M E : ℕ → ℕ) (hm : Antitone M) (he : Monotone E) (n : ℕ),
        σ*s ≤ M 0 → b^(M 0) < c^(E n-E 0) →
        Separated (Grid.ofPowers b c h M E hm he) n s v := by
  filter_upwards [large_parameter hσ 0] with s hs
  intro v hv b c h M E hm he n hM hg k k' hk hk' hsame
  apply Grid.sparse hsame
  · exact (scale_diff hs.2.1 hv hk hk').trans_lt
      (scale_lower (by omega : 2 ≤ b) hs.2.1 hM).1
  rwa [Grid.growth_powers]

lemma height_power (hσ : 0 < σ) (C : ℝ) : ∃ r : ℕ, 0 < r ∧ 1+2*C ≤ σ*r/8 := by
  obtain ⟨r,hr⟩ := exists_nat_gt (max (8*(1+2*C)/σ) 0)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
  exact ⟨r,by exact_mod_cast h₂,by linarith [(div_lt_iff₀ hσ).mp h₁]⟩

end

end Collatz.Subspace
