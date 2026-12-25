module

public import Collatz.RunCost.Labels

/-!
# Charging an actual separating interval
-/

@[expose] public section

namespace Collatz.RunCost

open Finset

noncomputable section

open Moment

variable {n t j : ℕ} {w : ℕ → Bool} {d : ℕ → ℤ}

lemma paid_at (hj : j < n) (hw : w j = true) :
    Real.log ((j:ℝ)+2) ≤ cost w n := by
  refine le_trans ?_ (mono w (show j+1 ≤ n by omega))
  have e := paid_length w (j+1)
  rw [gap,hw,ite_eq_left rfl,Nat.sub_zero,Nat.cast_succ,add_assoc,one_add_one_eq_two] at e
  exact e

lemma paid_carry (h : Valid n w d) (ht : t ≤ j) (hj : j+1 < n) (hd : d j ≠ 0) :
    Real.log ((t:ℝ)+2) ≤ cost w n := by
  by_cases e : w j = true
  · exact (Real.log_le_log (by positivity)
      (add_le_add (Nat.cast_le.mpr ht) le_rfl)).trans (paid_at (by omega) e)
  have e' : w (j+1) = true := by
    by_contra hf
    exact hd (h.black j hj (by simpa using e) (by simpa using hf))
  exact (Real.log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr
    (show t ≤ j+1 by omega)) le_rfl)).trans (paid_at hj e')

theorem block {K : Type*} (B : Finset K) (w : K → ℕ → Bool) (d : K → ℕ → ℤ)
    (hv : ∀ k ∈ B, Valid n (w k) (d k))
    (hs : ∀ k ∈ B, ∀ l ∈ B, (∀ j, t ≤ j → j+1 < n → d k j = d l j) → k = l)
    (hp : ∀ k ∈ B, ∃ j, t ≤ j ∧ j+1 < n ∧ d k j ≠ 0)
    {r : ℝ} (hr : 12 ≤ r) :
    (∀ k ∈ B, Real.log ((t:ℝ)+2) ≤ cost (w k) n) ∧
    ∑ k ∈ B, Real.exp (-r*cost (w k) n) ≤ 2 := by
  constructor
  · intro k hk
    obtain ⟨j,hj,hj',hd⟩ := hp k hk
    exact paid_carry (hv k hk) hj hj' hd
  · refine code_sum B univ (fun k => encode n (w k) (d k)) _
      (fun p => cost (marked p) n) (fun _ _ => mem_univ _) ?_ (fun k _ =>
        price_exact n (w k) (d k)) (record_sum hr n)
    intro k hk l hl he
    exact hs k hk l hl fun _ _ hj => recover (hv k hk) (hv l hl) he hj

end

end Collatz.RunCost
