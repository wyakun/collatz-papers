module

public import Records.GapSurvival

/-! The weak survival estimate and the fixed-duration upper bound in the independent geometric law. No positive lower bound on the mass at a specified duration is assumed. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Gaps
open Rees Matching IntegerWindow Starts Fourier

variable {n S X i : ℕ} {w : Bits S} {a b D : ℝ} {F : Schedule}

open Collatz.Bridge (decay decay_pos)

lemma impossible (hn : 0 < n) (hs : S < n) (P : Schedule → Prop) :
    GapLaw.prob hn (.geometric (Rates.slope⁻¹)) (restrictTime n S P) = 0 := by
  rw [GapLaw.prob]
  refine (tsum_congr (g := fun _ : ℕ => (0:ℝ)) ?_).trans tsum_zero
  intro d
  rw [piece]
  apply sum_eq_zero
  intro W hW
  exact ite_eq_right fun h => by have := (terminal hW).symm.trans h.1; omega

theorem gap_bound (g : Gauge a) :
    ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ {n S : ℕ} (hn : 0 < n), |(S:ℝ)-log 3/log 2*n| ≤ D → ∀ b : ℝ,
      GapLaw.prob hn (.geometric (Rates.slope⁻¹)) (restrictTime n S (gapWeak n a b)) ≤
        C * exp (-(g.κ/log 3)*b) * Collatz.Bridge.decay n := by
  intro D hD
  obtain ⟨C,hc,h⟩ := g.walk_window (D*log 2) (by positivity)
  refine ⟨C,hc,fun {n S} hn hd b => ?_⟩
  rcases lt_or_ge S n with hs|hs
  · rw [impossible hn hs]; exact mul_nonneg (by positivity) (decay_pos _).le
  rw [sample_eq hn hs]
  have ht := h S 0 b le_rfl
  rw [add_zero,mul_one] at ht
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_left (decay_antitone hs) (by positivity)))
  apply prob_mono slope_bias
  intro w hw
  have hv := read_live hw
  exact ⟨hv.1,by rw [walk,show ones w S = n from read_count hw.1]; exact duration_log hd,hv.2⟩

theorem geometric_survival (ha : 0 < a) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 < C ∧
    ∀ {n S : ℕ} (hn : 0 < n), |(S:ℝ)-log 3/log 2*n| ≤ D → ∀ b : ℝ,
      GapLaw.prob hn (.geometric (Rates.slope⁻¹)) (restrictTime n S (gapWeak n a b)) ≤
        C * exp (-κ*b) * Collatz.Bridge.decay n := by
  obtain ⟨g⟩ := gauge_exists ha
  exact ⟨g.κ/log 3,div_pos g.hκ (log_pos (by norm_num)),gap_bound g⟩

theorem geometric_records (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n S : ℕ} (hn : 0 < n), |(S:ℝ)-log 3/log 2*n| ≤ D →
      GapLaw.prob hn (.geometric (Rates.slope⁻¹)) (restrictTime n S (recordAt n)) ≤
        C * Collatz.Bridge.decay n := by
  obtain ⟨κ,_,h⟩ := weak_survival (by norm_num : (0:ℝ)<1/4)
  obtain ⟨C,hc,h⟩ := h (D*log 2) (by positivity)
  refine ⟨C,hc,fun {n S} hn hd => ?_⟩
  rcases lt_or_ge S n with hs|hs
  · rw [impossible hn hs]; exact mul_nonneg hc.le (decay_pos _).le
  rw [sample_eq hn hs]
  have ht := h S 0 0 le_rfl
  rw [add_zero,mul_one,mul_zero,exp_zero,mul_one] at ht
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_left (decay_antitone hs) hc.le))
  apply prob_mono slope_bias
  intro w hw
  refine ⟨actual_live hn (selected_record hw),?_,0,Nat.zero_le _,?_⟩
  · rw [walk,show ones w S = n from read_count hw.1]; exact duration_log hd
  simp [walk,ones]

end Gaps

end
end Collatz.B2
