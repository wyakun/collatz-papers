module

public import Collatz.HigherProfile.Tail

/-!
# The explicit coefficient and summable excess factor
-/

@[expose] public section

namespace Collatz.HigherProfile

open Finset Classical Filter Topology Powers SquareProfile SquareProfile.Condition Fluctuations Real
open Rates hiding gap

noncomputable section

def coeff (d : ℕ) := cost d (qd d) * (1/((d:ℝ)*(1-qd d)))

def right (d : ℕ) (c : Condition) (t h : ℕ) :=
  Z (qd d)^h * cyclic (qd d) t * Reversal.restriction (qd d) c t h

variable {d : ℕ}

lemma coeff_pos (hd : 3 ≤ d) : 0 < coeff d := by
  have hq := tilt_qd hd
  exact mul_pos (cost_pos hq _) (div_pos zero_lt_one
    (mul_pos (by positivity) hq.bias.compl.1))

theorem coeff_eq (hd : 3 ≤ d) :
    coeff d = (2*(1-qd d))^(zeros d-1)/(d:ℝ) := by
  have hq := (tilt_qd hd).bias.compl.1
  have he : (2*(1-qd d))^zeros d =
      (2*(1-qd d))^(zeros d-1) * (2*(1-qd d)) := by
    rw [← pow_succ,Nat.sub_add_cancel (zeros_pos d)]
  rw [coeff,cost,B,div_pow,one_pow,he]
  have hh : 0 < 2*(1-qd d) := by positivity
  field_simp

theorem right_eq (hd : 3 ≤ d) (c : Condition) (t h : ℕ) :
    right d c t h = Z (qd d)^((h:ℝ)+phase t) * Reversal.restriction (qd d) c t h := by
  rw [right,cyclic,Real.rpow_add (tilt_qd hd).odds.1,Real.rpow_natCast]

lemma right_range (hd : 3 ≤ d) (c : Condition) (t h : ℕ) :
    0 ≤ right d c t h ∧ right d c t h ≤ Z (qd d)^h := by
  have hq := tilt_qd hd
  have h₁ := cyclic_bounds hq t
  have h₂ := Reversal.restriction_range hq.bias c t h
  have h₃ := pow_nonneg hq.odds.1.le h
  have h₄ := mul_nonneg h₃ (hq.odds.1.le.trans h₁.1)
  exact ⟨mul_nonneg h₄ h₂.1,(mul_le_of_le_one_right h₄ h₂.2).trans
    (mul_le_of_le_one_right h₃ h₁.2)⟩

lemma sum_right (hd : 3 ≤ d) (c : Condition) (t : ℕ) : Summable (right d c t) := by
  have hz := (tilt_qd hd).odds
  exact Summable.of_nonneg_of_le (fun _ => (right_range hd _ _ _).1)
    (fun _ => (right_range hd _ _ _).2) (summable_geometric_of_lt_one hz.1.le hz.2)

theorem right_upper (hd : 3 ≤ d) (c : Condition) (t : ℕ) :
    total (right d c t) ≤ (1-Z (qd d))⁻¹ := by
  have hz := (tilt_qd hd).odds
  exact ((sum_right hd c t).tsum_le_tsum (fun _ => (right_range hd _ _ _).2)
    (summable_geometric_of_lt_one hz.1.le hz.2)).trans_eq
      (tsum_geometric_of_lt_one hz.1.le hz.2)

end

end Collatz.HigherProfile
