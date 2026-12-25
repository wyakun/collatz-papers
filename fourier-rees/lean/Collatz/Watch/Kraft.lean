module

public import Collatz.Watch.Partial

/-!
# The exponential sum over distinct observations
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

variable {g : Grid} {H r : ℕ} {B : Finset ℤ}

lemma piece_mass (hr : r < 2*H) (hB : ∀ k ∈ B, cut g k H = r)
    (hm : ∀ a : Label r, ∑ k ∈ B with tag g k r = a,
      mass (segment g (length r)) (H-length r) k ≤ 2) :
    ∑ k ∈ B, mass g H k ≤ share r := by
  have he (k : ℤ) (hk : k ∈ B) :
      mass g H k = exp (-21*fee r) * mass (segment g (length r)) (H-length r) k := by
    rw [mass,mass,pay (hB k hk) hr,mul_add,exp_add]
  rw [sum_congr rfl he,← sum_fiberwise_of_maps_to (s := B)
    (t := univ) (g := fun k => tag g k r) (fun _ _ => mem_univ _)]
  have hb := sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_left
    (hm a) (exp_pos (-21*fee r)).le)
  simp_rw [mul_sum] at hb
  rw [sum_const,card_univ,nsmul_eq_mul] at hb
  exact hb.trans (step_price r)

theorem kraft (ha : Apart g H B) (hs : Short g (3*H))
    (hg : ∀ j < 3*H, g.gain j = 4) :
    ∑ k ∈ B, mass g H k ≤ 2 := by
  induction H using Nat.strong_induction_on generalizing g B with
  | ind H ih =>
    have hm (k : ℤ) (_ : k ∈ B) : cut g k H ∈ range (2*H+1) :=
      mem_range.mpr (Nat.lt_succ_of_le (cut_bound _ _ _))
    rw [← sum_fiberwise_of_maps_to (g := fun k => cut g k H) hm,sum_range_succ]
    refine (add_le_add (le_trans ?_ (share_sum (2*H)))
      (unfinished_mass ha hs)).trans (by norm_num)
    apply sum_le_sum
    intro r hr
    have hx := mem_range.mp hr
    apply piece_mass hx (fun k hk => (mem_filter.mp hk).2)
    intro a
    have hl := room hx
    have he : length r + 3*(H-length r) ≤ 3*H := by omega
    exact ih _ (less hx) (remaining ha hs hg hx a) (hs.segment he)
      (fun j hj => hg (length r+j) (by omega))

end

end Collatz.Watch
