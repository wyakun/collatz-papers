module

public import Collatz.Opportunities.Single

/-!
# Deduction of bounded-order decay from the positive sum
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Filter Matching Precision GapLaw Fourier Rees

variable {s n : ℕ} {A u γ v C : ℝ}

def shortRate := Fourier.rate (1/(R₀+1:ℝ))

lemma short_pos : 0 < shortRate := Fourier.rate_pos (by positivity) (R_enough.trans_lt δ_lt)

theorem frequency_one (hs : 0 < s) (hn : 0 ≤ v) (n : ℕ)
    (hb : SumBound hs n 0 0 v γ C) :
    ∃ J, DisjointPairs (s+n) J ∧
      charge hs (Nat.le_add_right s n) J (right (s+n) 0 0 1) δ γ ≤ C := by
  obtain ⟨J,hJ,h⟩ := hb
  have ht : 1 < cutoff v s :=
    Nat.lt_succ_of_le (Nat.le_floor (by simpa using radius_large hn s))
  have hk : (1:ℤ) ∈ band (cutoff v s) := by
    rw [band,mem_erase,mem_Ioo]
    omega
  refine ⟨J,hJ,?_⟩
  unfold positive at h
  exact le_trans (single_le_sum (fun k _ => charge_nonneg hs (Nat.le_add_right s n) J
    (right (s+n) 0 0 k) δ γ) hk) h

lemma balance (hs : 0 < s) (A C D : ℝ) :
    (s:ℝ)^(A+1) * (C * loss (A+(A+1)) s) + D / (s:ℝ)^(A+1) * (4*(s:ℝ)) =
      (C+4*D) * loss A s := by
  have h : 0 < (s:ℝ) := by positivity
  rw [GapLaw.loss,GapLaw.loss,Real.rpow_add h A (A+1),Real.rpow_add h A 1,Real.rpow_one]
  field_simp

/-- The fixed total can be arbitrarily large compared with s.
The one free constant c is chosen before the width in Exchange. -/
theorem from_exchange (hx : Exchange) : BriefEstimate := by
  intro u A hu ha
  have hr : 0 < gap u := lt_min (by norm_num) (by positivity)
  obtain ⟨d,c,hb⟩ := choose_budget hr (min_le_left _ _) short_pos
  have hγ : 0 < c / 30 := div_pos hb.gain (by norm_num)
  obtain ⟨v,C,hv,hC,h⟩ := hx u (A+(A+1)) (c/30) hu (by linarith) hγ
  refine ⟨C+4*exp (offset c),by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop 1] with s h' hs' hs n hn q l i hi hw
  have hf : Fits v s 0 0 := by
    change ((1:ℕ):ℝ) ≤ radius v s
    simpa only [Nat.cast_one] using radius_large hv.le s
  obtain ⟨J,hJ,h₁⟩ := frequency_one hs hv.le n (h' hs n hn _ _ hf)
  have ht : 0 < (s:ℝ)^(A+1) := by positivity
  apply (hb.one hu hs hs' hn hJ ht hi hw (by unfold R₀; decide) rfl).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left h₁ ht.le) le_rfl).trans_eq
    (balance hs A C (exp (offset c)))

end

end Collatz.Opportunities
