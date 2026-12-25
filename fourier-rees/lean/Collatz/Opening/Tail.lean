module

public import Collatz.Opening.Penalties

/-!
# Paying the initial charge and keeping the suffix
-/

@[expose] public section

namespace Collatz.Opening

open Finset Classical Filter Topology Real Rates Powers
open Collatz.Subspace (Grid)
open Watch (White seen)
open RunCost (segment whiteAt phase)
open Exchange (grid gain)
open Precision (δ)
open SparseBlocks Sliding
open NearbyTotals (score score_ge score_le score_of bonus)

noncomputable section

variable {u e L H M D N K t : ℕ} {k : ℤ} {x : Bits N} {p b : ℝ} {g : Grid}

lemma credit_paid (hl : L < H) (hm : H ≤ M) (p : ℝ) (hf : First (grid u e x) k L) :
    credit p L u e k x ≤ penalty p M (min (stop L) H) u e k x := by
  by_cases hc : Counted p L u e k x
  · have hi : index L ∈ scales p M :=
      scales_iff.mpr ⟨by have := index_bound L; omega,hc.1⟩
    apply le_trans _ (single_le_sum (s:=scales p M)
      (f:=fun K : ℕ => ((K:ℝ)+1)*number K (min (stop L) H) u e k x)
      (fun K _ => mul_nonneg (by positivity) (number_nn _ _ _ _ _ _)) hi)
    rw [credit,ite_eq_left hc]
    have hL := mem_range.mpr (show L < min (stop L) H by have := stop_lt L; omega)
    have h := single_le_sum (f:=fun t => score (Rare (index L) u e k x t))
      (fun _ _ => score_ge _) hL
    rw [score_of (hc.rare hf)] at h
    exact le_mul_of_one_le_right (units_pos _).le h
  rw [credit,ite_eq_right hc]
  exact penalty_nn _ _ _ _ _ _ _

theorem penalty_restart (hl : L < H) (hm : H ≤ M) (p : ℝ) (a : Bits (2*stop L)) (y : Bits N)
    (hf : First (grid u e (Fin.append a y)) k L) :
    credit p L u e k (Fin.append a y) +
      penalty p M (H-stop L) (u-count a) (e+2*stop L) k y ≤
      penalty p M H u e k (Fin.append a y) :=
  (add_le_add (credit_paid hl hm p hf) le_rfl).trans (penalty_cut p M H u e k a y)

end

end Collatz.Opening
