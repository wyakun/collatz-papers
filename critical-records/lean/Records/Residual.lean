module

public import Records.Candidates

/-! The fixed-duration replacement for actual competing paths. We sum
over the explicit box of short initial data and pay separately for a
large number of mismatches without a large negative drift. -/

@[expose] public section

namespace Collatz.B2

open Rates Function Finset Classical Filter Real Predictable
open GapLaw (radius)

noncomputable section

def tilt := (2 * slope - 1)/4

def driftPrice (J g₀ : ℕ) (q : ℝ) :=
  exp (tilt*((g₀:ℝ)+J) + log (xi slope tilt)*q)

variable {δ K : ℝ} {l J R g₀ : ℕ} {q : ℝ}

theorem candidate_drift {t : Candidate} (ht : t ∈ candidates l J R) :
    prob slope (largeHits (l := l) q g₀ t) ≤ driftPrice J g₀ q := by
  simp only [candidates,mem_product,mem_range] at ht
  have hl : t.1 ≤ l := by omega
  have hj : (startState t).j ≤ J := Nat.le_of_lt_succ ht.2.2.1
  have h₁ : 0 < tilt := by unfold tilt; linarith [slope_bounds.1]
  have h₂ := xi_lt_one slope_bias (by linarith [slope_bounds.1])
  have h := State.drift_tail slope_bias h₁ h₂ (startState t) t.1 ((g₀:ℝ)+J) q
  rw [← ending_prob hl] at h
  apply le_trans _ h
  apply prob_mono slope_bias
  rintro x ⟨hx,hr⟩
  refine ⟨?_,hr⟩
  change -((g₀:ℝ)+J) ≤ (update t x).drift - (startState t).drift
  unfold State.drift
  have he : ((update t x).i:ℝ) < (update t x).j + (g₀:ℝ) := by exact_mod_cast hx
  have hj' : ((startState t).j:ℝ) ≤ J := by exact_mod_cast hj
  linarith only [he,hj',Nat.cast_nonneg (α := ℝ) (startState t).i]

theorem union_drift (l J R g₀ : ℕ) (q : ℝ) :
    prob slope (fun x : Bits l => ∃ t ∈ candidates l J R, largeHits q g₀ t x) ≤
    (candidates l J R).card * driftPrice J g₀ q := by
  have h := or_union_bound (candidates l J R) (fun _ : Bits l => False) (largeHits q g₀)
  simp only [false_or,prob_false,zero_add] at h
  apply h.trans
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun t ht => candidate_drift ht)

/-- The remainder accounts for missed words, large shortenings and the
few-mismatch exception. For all other disagreements we require exactly
the two trajectories and the short-piece data in competing. -/
theorem residual_linear (lines : Subspace.External.Schlickewei23)
    (logs : Separation.External.BLS) (hδ : 0 < δ) (hK : 0 < K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {l d : ℕ} {cs : List Cut},
      Spaced δ K n l d cs → 1/radius c n ≤ volume cs →
      ∀ (J R g₀ : ℕ) (q : ℝ) (F G E B : Bits (l+d) → Prop),
      (∀ z, E z → cell cs n (num z)) →
      (∀ x y, (¬ (F (Fin.append x y) ↔ G (Fin.append x y))) →
        B (Fin.append x y) ∨ (count x + count y = n ∧ competing n J R g₀ q x y)) →
      discrepancy F G E (volume cs) ≤
        (prob slope (fun z => B z ∧ E z) + volume cs * prob slope B) +
        (candidates l J R).card * (driftPrice J g₀ q + odds^g₀) *
          (3^cs.length+1) * volume cs := by
  obtain ⟨c,hc,h⟩ := selection_linear lines logs hδ hK
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n h
  intro l d cs fit hw J R g₀ q F G E B he cover
  let A (x : Bits l) := ∃ t ∈ candidates l J R, largeHits q g₀ t x
  have hp := h fit hw (candidates l J R) update A g₀ F G E B he (by
    intro x y hxy
    exact (cover x y hxy).imp_right (fun hh => ⟨hh.1,competing_cover hh.2⟩))
  refine hp.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) fit.vol.1.le))
  rw [mul_add]
  exact add_le_add (union_drift _ _ _ _ _) le_rfl

end
end Collatz.B2
