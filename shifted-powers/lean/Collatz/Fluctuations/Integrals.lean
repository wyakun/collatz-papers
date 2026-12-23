module

public import Collatz.Fluctuations.Histogram

/-!
# Mass and absolute error as integrals
-/

@[expose] public section

namespace Collatz.Fluctuations

open Filter Topology Finset Rates Bridge Real Stirling

noncomputable section

open MeasureTheory

variable {s : ℝ} {a : ℕ → ℝ}

theorem bin_int (c s : ℝ) (a : ℕ → ℝ) (k : ℕ) : Integrable (bin c s a k) := by
  rw [bin,integrable_indicator_iff measurableSet_Ico]
  exact integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

theorem bin_integral (hs : 0 < s) (c : ℝ) (a : ℕ → ℝ) (k : ℕ) :
    (∫ x, bin c s a k x) = a k := by
  rw [bin,integral_indicator measurableSet_Ico,setIntegral_const,Real.volume_real_Ico,
    smul_eq_mul,show node c s (k+1)-node c s k = 1/s by
      simp only [node,Nat.cast_add,Nat.cast_one]; ring,
    max_eq_left (by positivity)]
  field_simp

lemma bin_abs (hs : 0 < s) (c : ℝ) (a : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    ‖bin c s a k x‖ = bin c s (fun i => ‖a i‖) k x := by
  unfold bin
  simp only [Set.indicator]
  split <;> simp [norm_mul,Real.norm_eq_abs,abs_of_pos hs]

theorem hist_integral (hs : 0 < s) (ha : Summable a) (c : ℝ) :
    (∫ x, hist c s a x) = ∑' k, a k := by
  have hm : Summable (fun k => ∫ x, ‖bin c s a k x‖) := by
    simpa only [bin_abs hs,bin_integral hs] using! (show Summable (fun k => ‖a k‖) from ha.norm)
  simp only [hist_eq hs,← integral_tsum_of_summable_integral_norm (bin_int c s a) hm,
    bin_integral hs]

theorem hist_int (hs : 0 < s) (ha : Summable a) (ha' : ∀ k, 0 ≤ a k)
    (c : ℝ) : Integrable (hist c s a) := by
  by_cases hp : ∃ k, 0 < a k
  · obtain ⟨k,hk⟩ := hp
    exact Integrable.of_integral_ne_zero (by
      rw [hist_integral hs ha]
      exact (ha.tsum_pos ha' k hk).ne')
  have hz : a = fun _ => (0 : ℝ) :=
    funext fun k => le_antisymm (not_lt.mp fun h => hp ⟨k,h⟩) (ha' k)
  rw [show hist c s a = fun _ => 0 from funext fun x => by simp [hz,hist]]
  exact integrable_zero _ _ _

theorem hist_error (hs : 0 < s) (ha : Summable a) {b : ℕ → ℝ} (hb : Summable b) (c : ℝ) :
    (∫ x, |hist c s a x-hist c s b x|) = ∑' k, |a k-b k| := by
  simp only [← hist_norm hs]
  exact hist_integral hs (ha.sub hb).abs c

theorem hist_summable (hs : 0 < s) (ha : ∀ k, 0 ≤ a k) {c : ℝ}
    (hi : Integrable (hist c s a)) : Summable a := by
  apply summable_of_sum_le (c := ∫ x, hist c s a x) ha
  intro S
  have h : Integrable (fun x => ∑ k ∈ S, bin c s a k x) :=
    integrable_finsetSum _ (fun k _ => bin_int _ _ _ k)
  have hl (x : ℝ) : ∑ k ∈ S, bin c s a k x ≤ hist c s a x := by
    by_cases hp : readout c s x ∈ S
    · rw [sum_eq_single_of_mem _ hp]
      · simp [bin,Set.indicator,node_bounds hs,hist]
      intro k _ hk
      simp [bin,Set.indicator,node_bounds hs,Ne.symm hk]
    rw [sum_eq_zero]
    · exact hist_nn hs ha c x
    intro k hk
    have hh : readout c s x ≠ k := by rintro rfl; exact hp hk
    simp [bin,Set.indicator,node_bounds hs,hh]
  have he := integral_mono h hi hl
  rw [integral_finsetSum _ (fun k _ => bin_int _ _ _ k)] at he
  simpa only [bin_integral hs] using he

end

end Collatz.Fluctuations
