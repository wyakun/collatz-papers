module

public import Collatz.Watch.Decomposition

/-!
# Iteration of a first-observation bound
-/

@[expose] public section

namespace Collatz.Watch

open Finset Filter Topology Function Real Classical Powers Rates Exchange
open Collatz.Subspace RunCost
open Precision (δ)

noncomputable section

variable {p β a C c : ℝ}

theorem iterate (hp : Bias p) (hb : 0 < β)
    (hi : InitialBound p β a c) (hC : 0 ≤ C) (hc : 1+C*c ≤ C) (H : ℕ) :
    Uniform p β a C H := by
  induction H using Nat.strong_induction_on with
  | ind H ih =>
    intro D ht n hn u e k
    apply (E_mono hp (range_whole hb a u e D H k)).trans
    rw [E_add,E_const]
    have h₁ := sum_le_sum (s := range (2*H))
      (fun r hr => radius_bound hp (mem_range.mp hr) ht hn
        (ih _ (less (mem_range.mp hr))) u e k)
    rw [← mul_sum,← E_sum,← E_sum] at h₁
    apply le_trans (add_le_add le_rfl h₁)
    apply le_trans _ hc
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hC
    simp_rw [range_initial]
    exact hi H D ht n hn u e k

lemma restart_bound (hp : Bias p) (hb : 0 < β)
    (hi : InitialBound p β a c) (hc : c < 1) (H : ℕ) :
    Uniform p β a (1/(1-c)) H := by
  have hu : 0 < 1-c := by linarith
  apply iterate hp hb hi (by positivity)
  apply le_of_eq
  field_simp
  ring

end

end Collatz.Watch
