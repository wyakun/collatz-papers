module

public import Collatz.GapLaw.Error

/-!
# Averaging individual characters and the absolute sum
-/

@[expose] public section

namespace Collatz.GapLaw

open Filter Topology Function Finset Fourier Rees Matching Real
open Classical

noncomputable section

def coeff {s : ℕ} (hs : 0 < s) (n h p : ℕ) (i : Index) :=
  (uniform s hs n).coefficient (raw s (s+n) h p i.1 i.2)

def coeffLaw {s : ℕ} (hs : 0 < s) (d : Law) (h p : ℕ) (i : Index) :=
  ∑' n, (d.weight s n:ℂ) * coeff hs n h p i

def sigma {s : ℕ} (hs : 0 < s) (d : Law) (h p : ℕ) :=
  ∑ i ∈ nonzero h p, ‖coeffLaw hs d h p i‖

def localSum {s : ℕ} (hs : 0 < s) (n h p : ℕ) :=
  ∑ i ∈ nonzero h p, ‖coeff hs n h p i‖

variable {s : ℕ} {ε : ℝ} {d : Law}

theorem coeff_bound (hs : 0 < s) (n h p : ℕ) (i : Index) :
    ‖coeff hs n h p i‖ ≤ 1 := by
  unfold coeff Sample.coefficient
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum ?_).trans (uniform s hs n).mass.le
  intro w hw
  rw [norm_mul,phase_norm,mul_one,Complex.norm_of_nonneg ((uniform s hs n).nonneg w hw)]

theorem local_bound (hs : 0 < s) (n h p : ℕ) : localSum hs n h p ≤ K h p := by
  refine (sum_le_sum (fun i _ => coeff_bound hs n h p i) (s := nonzero h p)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  apply (card_le_card (erase_subset _ _)).trans
  simp [rect,K]

theorem coeff_norm (he : 0 < ε) (hs : 0 < s) (hd : d.Valid ε s) (h p : ℕ) (i : Index) :
    ‖coeffLaw hs d h p i‖ ≤ ∑' n, d.weight s n * ‖coeff hs n h p i‖ := by
  have ht := weighted_sum he hs hd (fun n => norm_nonneg (coeff hs n h p i))
    (fun n => coeff_bound hs n h p i)
  have hu : Summable (fun n => ‖(d.weight s n:ℂ) * coeff hs n h p i‖) := by
    simp_rw [norm_mul,Complex.norm_of_nonneg (weight_nn he hd _)]
    exact ht
  simpa only [coeffLaw,norm_mul,Complex.norm_of_nonneg (weight_nn he hd _)] using
    norm_tsum_le_tsum_norm hu

theorem sigma_bound (he : 0 < ε) (hs : 0 < s) (hd : d.Valid ε s) (h p : ℕ) :
    sigma hs d h p ≤ ∑' n, d.weight s n * localSum hs n h p := by
  have ht (i : Index) (_ : i ∈ nonzero h p) :=
    (weighted_sum he hs hd (fun n => norm_nonneg (coeff hs n h p i))
      (fun n => coeff_bound hs n h p i)).hasSum
  refine (sum_le_sum (s := nonzero h p) fun i _ => coeff_norm he hs hd h p i).trans_eq ?_
  exact ((hasSum_sum (f := fun i n => d.weight s n * ‖coeff hs n h p i‖) ht).congr_fun
    (g := fun n => d.weight s n * localSum hs n h p)
    (fun n => mul_sum _ _ _)).tsum_eq.symm

end

end Collatz.GapLaw
