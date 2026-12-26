module

public import Records.Orbits

/-! Normalized record increments on integers. The threshold includes equality for a positive margin. At zero only a strict record qualifies. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

def margin (n X : ℕ) :=
  if retained n 0 X then (intercept n X-table (n-1) (U^[n] X))/growth n X else 0

def term (n X : ℕ) := log (1+margin n X/X)

lemma margin_eq (h : retained n 0 X) :
    margin n X = (intercept n X-table (n-1) (U^[n] X))/growth n X := ite_eq_left h

lemma margin_pos (h : retained n 0 X) : 0 < margin n X := by
  rw [margin_eq h]
  exact div_pos (sub_pos.mpr h.2.2.1) (growth_positive _ _)

lemma margin_nn (n X : ℕ) : 0 ≤ margin n X := by
  by_cases h : retained n 0 X
  · exact (margin_pos h).le
  simp [margin,h]

lemma margin_le_third (hn : 0 < n) (X : ℕ) : margin n X ≤ 1/3 := by
  by_cases h : retained n 0 X
  · rw [margin_eq h,div_le_iff₀ (growth_positive _ _)]
    cases n with
    | zero => omega
    | succ j =>
      rw [Nat.add_sub_cancel]
      linarith only [margin_le (path_actual h.1 (j+1))]
  simp [margin,h]

lemma threshold (h : retained n 0 X) : t ≤ margin n X ↔ retained n t X := by
  rw [margin_eq h,le_div_iff₀ (growth_positive _ _)]
  exact ⟨fun ht => ⟨h.1,h.2.1,h.2.2.1,ht⟩,fun ht => ht.2.2.2⟩

lemma margin_iff (ht : 0 < t) : t ≤ margin n X ↔ retained n t X := by
  by_cases h : retained n 0 X
  · exact threshold h
  rw [margin,ite_eq_right h]
  exact iff_of_false (not_le.mpr ht) (fun he => h (retained_mono he ht.le))

lemma margin_prefix (hn : 0 < n) (k X : ℕ) : margin (n+k) X ≤ margin n X := by
  rcases (margin_nn (n+k) X).eq_or_lt with he|he
  · exact he.ge.trans (margin_nn n X)
  rw [margin_iff he]
  exact retained_prefix hn ((margin_iff he).mp le_rfl)

lemma term_nn (n X : ℕ) : 0 ≤ term n X :=
  log_nonneg (le_add_of_nonneg_right (div_nonneg (margin_nn _ _) (Nat.cast_nonneg _)))

lemma term_prefix (hn : 0 < n) (k X : ℕ) : term (n+k) X ≤ term n X := by
  have := margin_nn (n+k) X
  exact log_le_log (by positivity) (add_le_add_right
    (div_le_div_of_nonneg_right (margin_prefix hn k X) (Nat.cast_nonneg _)) _)

lemma term_upper (n X : ℕ) : term n X ≤ margin n X/X := by
  have := margin_nn n X
  unfold term
  linarith only [log_le_sub_one_of_pos (show 0 < 1+margin n X/X by positivity)]

lemma term_zero (h : ¬ retained n 0 X) : term n X = 0 := by simp [term,margin,h]

lemma margin_zero (h : ¬ retained n 0 X) : margin n X = 0 := ite_eq_right h

end Energy

end
end Collatz.B2
