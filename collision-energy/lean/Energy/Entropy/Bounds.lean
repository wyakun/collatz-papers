import Energy.Entropy.Limits
import Energy.Entropy.Numeric

/-! One numerical consequence of a density theorem, and the unconditional upper bound. -/

namespace Energy.Entropy
open Real Filter Topology
noncomputable section

theorem deficit_lower (hm : Mixing) (hp : PairMoment) {θ z : ℝ}
    (hθ : θ ∈ Set.Ioo (0:ℝ) (3/4)) (hf : HasDensity θ) (hz : z < 1 / divergence θ) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      z < ((m:ℝ) - n*totalVariation m (n-m)) / log m := by
  have ht : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h' := lower_ratio (f := fun m d : ℕ => (m:ℝ) - (d+m:ℕ)*totalVariation m d)
    (c := 1) ht (divergence_pos hθ)
    (fun b hb => by simpa only [one_mul] using (lower hm hp hθ hf hb).2) hz
  filter_upwards [h'] with m hy
  intro n hn
  simpa only [Nat.sub_add_cancel hn] using hy (n-m)

theorem deficit_upper (hm : Mixing) (hp : PairMoment) {t z : ℝ}
    (h : Critical t) (hz : 1 / divergence t < z) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ, m ≤ n →
      ((m:ℝ) - n*totalVariation m (n-m)) / log m < z := by
  have ht : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h' := upper_ratio (f := fun m d : ℕ => (m:ℝ) - (d+m:ℕ)*totalVariation m d)
    (c := 1) ht (divergence_pos (critical_range h))
    (fun b hb hd => by simpa only [one_mul] using (upper hm hp h hb hd).2) hz
  filter_upwards [h'] with m hy
  intro n hn
  simpa only [Nat.sub_add_cancel hn] using hy (n-m)

end
end Energy.Entropy
