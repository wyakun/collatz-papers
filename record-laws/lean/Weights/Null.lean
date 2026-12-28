module

public import Weights.Covers
public import Weights.Decay

/-! Hausdorff measure of the entire tree at the entropy exponent. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 Histories MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

lemma full_patch {z : Ω} (hz : z ∈ remains 0) {n : ℕ} (hn : 0 < n) :
    ∃ x ∈ selected n 0, z ∈ cyl (bits x (dur n x+1)) := by
  obtain _|n := n
  · omega
  have he := Set.mem_iInter.mp hz n
  rw [run_labels hn le_rfl] at he
  simpa using he

lemma selected_dur {n x : ℕ} {c : ℝ} (hn : 0 < n) (hx : x ∈ selected n c) :
    n ≤ dur n x ∧ dur n x < 3*n := by
  cases n with
  | zero => omega
  | succ n => exact (duration_bound (mem_labels.mp (mem_selected.mp hx).1).1).2

lemma null_of_Z {s : ℝ} (hs : 0 < s) (hZ : Summable (Z s 0)) :
    Measure.hausdorffMeasure s tree = 0 := by
  apply null_patches (α := fun _ => ℕ) (fun r => r^s) (Z s 0)
    hZ (fun n => selected n 0) (fun n x => dur n x+1) (fun n x => bits x (dur n x+1))
  · filter_upwards [eventually_gt_atTop 0] with n hn i hi
    exact Nat.le_succ_of_le (selected_dur hn hi).1
  · filter_upwards with n
    rw [Z, ENNReal.ofReal_sum_of_nonneg (fun i _ => price_nn _ _)]
    apply sum_le_sum
    intro i _
    rw [power_cost hs.le]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_of_le_one (price_pos _).le (price_lt hs).le (Nat.le_succ _))
  rintro _ ⟨z,hz,rfl⟩ m
  obtain ⟨x,hx,h⟩ := full_patch hz (Nat.succ_pos m)
  exact ⟨m+1,Nat.le_succ _,x,hx,z,h,rfl⟩

theorem Z_entropy (cert : Grid.Certificate) : Summable (Z theta 0) := by
  obtain ⟨_,_,C,_,_,_,h⟩ := Law.at_entropy cert
  apply Summable.of_norm_bounded_eventually_nat (Bridge.decay_sum.mul_left C)
  filter_upwards [h] with n hn
  have hu := hn.1.2.2
  rw [order_theta] at hu
  rw [Real.norm_of_nonneg (show 0 ≤ Z theta 0 n from sum_nonneg fun _ _ => price_nn _ _)]
  exact hu

theorem entropy_null (cert : Grid.Certificate) : hausdorffMeasure theta tree = 0 :=
  null_of_Z theta_pos (Z_entropy cert)

theorem dimension_upper (cert : Grid.Certificate) : dimH tree ≤ ENNReal.ofReal theta := by
  rw [ENNReal.ofReal,Real.toNNReal_of_nonneg theta_pos.le]
  exact (dimH_le_of_hausdorffMeasure_ne_top (s := tree) (d := ⟨theta,theta_pos.le⟩)
      ((entropy_null cert).trans_ne ENNReal.zero_ne_top))

end
end Collatz.Weights
