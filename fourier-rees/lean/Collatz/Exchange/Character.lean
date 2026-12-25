module

public import Collatz.Exchange.Grid

/-!
# The centered phases and the actual changes of the characters
-/

@[expose] public section

namespace Collatz.Exchange

open Filter Topology Function Finset Powers Rates Real
open Opportunities (crop crop_left crop_right crop_ones crop_self)
open Classical

noncomputable section

open Collatz.Subspace Rees Precision

variable {g : Grid} {i l j : ℕ}

lemma integer_lift (hi : 0 < i) (k : ℤ)
    (ha : g.A j = ↑(M i)) (hc : g.C j = ↑(N (l+1))) :
    ∃ z : ℤ, k*deltaW i l = g.num k j + M i * z := by
  let x := g.num k j
  have hd : g.A j ∣ k-g.C j*x := (numerator_mod (g.powers j j) k).dvd
  rw [ha,hc] at hd
  obtain ⟨z,hz⟩ := hd
  refine ⟨deltaW i l*z + deltaZ i l*x,?_⟩
  change _ = x + _
  linarith only [congrArg (fun y => deltaW i l*y) hz,
    congrArg (fun y => y*x) (exchange_unit hi l)]

lemma real_lift (hi : 0 < i) (k : ℤ)
    (ha : g.A j = ↑(M i)) (hc : g.C j = ↑(N (l+1))) :
    ∃ z : ℤ, k * ((deltaW i l:ℝ) / M i) = RunCost.phase g k j + z := by
  obtain ⟨z,hz⟩ := integer_lift hi k ha hc
  refine ⟨z,?_⟩
  have he := congrArg (fun x : ℤ => (x:ℝ)) hz
  rw [RunCost.phase,ha]
  push_cast at *
  have hp := M_real i
  field_simp
  linarith

theorem away_center {x d : ℝ} (hx : |x| ≤ 1/2) :
    Away x d ↔ d < |x| := by
  constructor
  · intro h
    simpa using h 0
  intro h z
  rcases lt_trichotomy z 0 with h₁|rfl|h₁
  · have hh : (z:ℝ) ≤ -1 := by exact_mod_cast (by omega : z ≤ -1)
    linarith [(abs_le.mp hx).1,le_abs_self (x-z)]
  · simpa using h
  have hh : (1:ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
  linarith [(abs_le.mp hx).2,neg_le_abs (x-z)]

lemma away_period {x d : ℝ} (z : ℤ) :
    Away (x+z) d ↔ Away x d := by
  refine ⟨fun h => ?_,fun h => Matching.away_add h z⟩
  simpa using Matching.away_add h (-z)

theorem white_test (hi : 0 < i) (k : ℤ)
    (ha : g.A j = ↑(M i)) (hc : g.C j = ↑(N (l+1))) :
    Away (k * ((deltaW i l:ℝ) / M i)) δ ↔ RunCost.whiteAt g δ k j = true := by
  obtain ⟨z,hz⟩ := real_lift hi k ha hc
  rw [hz,away_period,away_center (RunCost.abs_phase _ _ _),RunCost.whiteAt,decide_eq_true_eq]

end

end Collatz.Exchange
