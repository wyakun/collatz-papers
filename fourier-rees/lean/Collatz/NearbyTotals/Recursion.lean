module

public import Collatz.NearbyTotals.Atoms

/-!
# Neighboring weights by binomial integration by parts
-/

@[expose] public section

namespace Collatz.NearbyTotals

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks

noncomputable section

theorem ratio_identity (p : ℝ) (n a : ℕ) :
    ((a:ℝ)+1)*(1-p)*atom p n (a+1) = ((n:ℝ)-a)*p*atom p n a := by
  have h := stein p n (spike (a+1))
  have he (x : Bits (n+1)) :
      dev p x * spike (a+1) (count x) =
        (((a+1:ℕ):ℝ)-(n+1:ℕ)*p)*spike (a+1) (count x) := by
    by_cases he : count x = a+1 <;> simp [dev,spike,he]
  have hs (x : Bits n) : spike (a+1) (count x+1) = spike a (count x) := by simp [spike]
  rw [E_congr p he,E_mul,spike_mean,next_atom,E_sub,spike_mean,
    E_congr p hs,spike_mean,varBit] at h
  push_cast at h
  linarith only [h]

lemma weak_ratio {u v a b s : ℝ} (hu : 0 ≤ u)
    (hb : 0 < b) (he : b*v = a*u) (h : s*b ≤ s*a+b) :
    (s-1)*u ≤ s*v := by
  apply le_of_mul_le_mul_left _ hb
  linarith only [mul_le_mul_of_nonneg_right h hu,congrArg (fun x : ℝ => s*x) he]

end

end Collatz.NearbyTotals
