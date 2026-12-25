module

public import Collatz.Sliding.Price

/-!
# Convexity with unused mass
-/

@[expose] public section

namespace Collatz.Sliding

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks NearbyTotals

noncomputable section

theorem jensen {z C : ℝ} (hp : 0 < C) (T : Finset ℕ) (w f : ℕ → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hc : (∑ i ∈ T, w i) ≤ C)
    (hz : z ≤ ∑ i ∈ T, w i * f i) :
    C*exp (z/C) ≤ (C-∑ i ∈ T, w i) + ∑ i ∈ T, w i * exp (f i) := by
  let x := z/C
  have hx : x*C = z := div_mul_cancel₀ _ hp.ne'
  have ha := mul_le_mul_of_nonneg_left (Opportunities.exp_tangent x 0) (sub_nonneg.mpr hc)
  rw [exp_zero,mul_one] at ha
  have hb := sum_le_sum (s:=T) (fun i hi =>
    mul_le_mul_of_nonneg_left (Opportunities.exp_tangent x (f i)) (hw i hi))
  have he : ∑ i ∈ T, w i * (exp x * (f i - x + 1)) =
      exp x * ((∑ i ∈ T, w i * f i) - (∑ i ∈ T, w i)*x + ∑ i ∈ T, w i) := by
    rw [sum_mul,← sum_sub_distrib,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he] at hb
  refine le_trans ?_ (add_le_add ha hb)
  change C*exp x ≤ _
  linarith only [mul_le_mul_of_nonneg_left hz (exp_pos x).le,
    congrArg (fun y => exp x*y) hx]

end

end Collatz.Sliding
