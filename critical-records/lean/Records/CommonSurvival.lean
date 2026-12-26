module

public import Records.Deep
public import Records.GapLaw

/-! One choice of the survival exponent before all horizons, heights, bands and depths. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open Collatz.Bridge (decay_pos)

/-- Lemma 3.4 for any nonnegative crossing kernel. The same upper
factor works for the total mass and the shifted convolution. -/
theorem shifted_convolution {γ C : ℝ} (hg : Bias γ) (hc : 0 < C) :
    ∃ M : ℕ, ∃ δ : ℝ, γ ≤ δ ∧ δ < 1 ∧ ∀ (n : ℕ) (P : ℝ) (T : ℕ → ℝ), 0 ≤ P →
      (∀ j, 0 ≤ T j) → (∑ j ∈ range (n+1), T j ≤ γ * P) →
      (∀ j, T j ≤ C * Collatz.Bridge.decay j * P) →
      ∑ j ∈ range (n+1), T j * Collatz.Bridge.decay (n-j+M) ≤
        δ * P * Collatz.Bridge.decay (n+M) := by
  obtain ⟨M,d,hd,hw⟩ := shift_weight hg hc
  refine ⟨M,max d γ,le_max_right _ _,max_lt hd.2 hg.2,?_⟩
  intro n P T hp ht hs hb
  exact (hw n P T hp ht hs hb).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hp) (decay_pos _).le)

namespace Gaps

variable {a : ℝ}

/-- Uniformity of the exponents in Theorem 3.5 and its two corollaries.
The same exponent applies in all three bounds for the logarithmic walk.
The minimum before the horizon may also occur at time zero. -/
theorem common_survival (ha : 0 < a) :
    ∃ κ : ℝ, 0 < κ ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h y b : ℝ), 0 ≤ h →
      prob slope (through a h y b (n := n)) ≤ C*(1+h)*exp (κ*(y-b))*Collatz.Bridge.decay n) ∧
    (∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
      ∀ (n : ℕ) (h b : ℝ), 0 ≤ h →
      prob slope (fun x : Bits n => live a h x ∧ |walk x n| ≤ D ∧
        ∃ i ≤ n, walk x i ≤ -b) ≤ C*(1+h)*exp (-(κ/log 3)*b)*Collatz.Bridge.decay n) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h b : ℝ), 0 ≤ h →
      prob slope (fun x : Bits n => ∃ i ≤ n, walk x i ≤ -b ∧
        ∀ k, 0 < k → k ≤ i → a ≤ flow h x k) ≤ C*(1+h)*exp (-(κ/log 3)*b)) ∧
    (∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
      ∀ {n S : ℕ} (hn : 0 < n), |(S:ℝ)-log 3/log 2*n| ≤ D → ∀ b : ℝ,
      GapLaw.prob hn (.geometric (Rates.slope⁻¹)) (restrictTime n S (gapWeak n a b)) ≤
        C * exp (-(κ/log 3)*b) * Collatz.Bridge.decay n) := by
  obtain ⟨g⟩ := gauge_exists ha
  refine ⟨g.κ,g.hκ,g.endpoint,g.walk_window,?_,gap_bound g⟩
  obtain ⟨C,hc,H⟩ := g.deep_bound
  refine ⟨C,hc,?_⟩
  intro n h b hh
  rw [show -(g.κ/log 3)*b = -g.κ*(b/log 3) by ring]
  apply le_trans _ (H n h _ hh)
  apply prob_mono slope_bias
  rintro x ⟨i,hi,hd,hl⟩
  refine ⟨i,hi,?_,hl⟩
  rw [walk_eq] at hd
  rw [← neg_div]
  exact (le_div_iff₀ (log_pos (show (1:ℝ)<3 by norm_num))).mpr hd

end Gaps

end
end Collatz.B2
