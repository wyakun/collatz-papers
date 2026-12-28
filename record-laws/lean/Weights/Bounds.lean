module

public import Weights.Wire

/-! Kernel bounds for the integer packet and the fixed-width sums. The remaining input consists only of the gap and cap tests. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

namespace Grid

lemma pre_step (n y : ℕ) :
    2^n * (cutoff + pre n y) ≤ 3^n * cutoff := by
  induction n generalizing y with
  | zero => simp [pre]
  | succ n ih =>
    rw [pre]
    obtain ⟨k,_,hk⟩ := exists_mem_eq_sup (range (n+3)) ⟨0,by simp⟩ (fun k =>
      let a := k+1
      if 2^a*y%3 = 1 then (cutoff + 3*pre n (((2^a*y-1)/3)%3^n)) / 2^a else 0)
    rw [hk]
    let z := ((2^(k+1)*y-1)/3)%3^n
    have hd : 2*((cutoff + 3*pre n z)/2^(k+1)) ≤ cutoff + 3*pre n z :=
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show 1 ≤ k+1 by omega))).trans (Nat.mul_div_le _ _)
    rw [pow_succ,pow_succ,mul_assoc,mul_right_comm _ 3]
    apply le_trans _ (Nat.mul_le_mul_right 3 (ih z))
    rw [mul_assoc]
    apply Nat.mul_le_mul_left
    dsimp only
    split
    · unfold z at *; omega
    · omega

theorem pre_limit {n : ℕ} (hn : n ≤ 13) (y : ℕ) : pre n y < 300 * cutoff := by
  have h : 3^n < 300 * 2^n := by interval_cases n <;> decide
  have he := Nat.mul_lt_mul_of_pos_right h (by decide : 0 < cutoff)
  rw [mul_comm 300,mul_assoc] at he
  exact lt_of_le_of_lt (Nat.le_add_left _ _) (lt_of_mul_lt_mul_left
    ((pre_step n y).trans_lt he) (Nat.zero_le _))

def coarse (k : ℕ) := den / 2^k

lemma packet_coeff {k : ℕ} (hk : k < 10) :
    (pu*gu^k)^84 * 7^41 ≤ coarse k ^84 * (den^k)^84 * 3^41 := by
  interval_cases k <;> decide

lemma coefficient_le (i : ℕ) {k : ℕ} (hk : k < 10) :
    coefficient i k ≤ coarse k := by
  have hm := mesh_pos_nat (i-1)
  have hd : 0 < den := by decide
  have hw : 3 * wall (i-1) ≤ 7*(3*mesh (i-1)) := by
    have hh := mesh_mono.monotone (Nat.zero_le (i-1))
    change 128 ≤ mesh (i-1) at hh
    unfold wall; omega
  apply (ceilRoot_iff (by positivity) (by decide : 84 ≠ 0)).mpr
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 3^41 by decide)
  calc
    _ = (pu*gu^k)^84 * (3*wall (i-1))^41 := by rw [mul_pow]; ring
    _ ≤ (pu*gu^k)^84 * (7*(3*mesh (i-1)))^41 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
    _ = (pu*gu^k)^84 * 7^41 * (3*mesh (i-1))^41 := by rw [mul_pow 7, mul_assoc]
    _ ≤ _ := by
      apply (Nat.mul_le_mul_right _ (packet_coeff hk)).trans
      exact le_of_eq (by ac_rfl)

lemma tailWeight_le {k : ℕ} (hk : k < 9) : tailWeight k ≤ coarse k := by
  have hd : 0 < den := by decide
  apply (ceilRoot_iff (by positivity) (by decide : 1 ≠ 0)).mpr
  interval_cases k <;> decide

lemma total_coarse : ∑ k ∈ range 10, coarse k < 2 * den := by
  simp only [sum_range_succ,sum_range_zero]
  decide

theorem multiplier_bounds (i : ℕ) :
    (∑ k ∈ range 10, coefficient i k) < 2 * den ∧
      (∑ k ∈ range 9, tailWeight k) < 2 * den := by
  constructor
  · exact lt_of_le_of_lt (sum_le_sum (fun _ h => coefficient_le i (mem_range.mp h))) total_coarse
  apply lt_of_le_of_lt _ total_coarse
  apply le_trans (sum_le_sum (s := range 9) fun _ h => tailWeight_le (mem_range.mp h))
  exact sum_le_sum_of_subset (range_mono (by decide))

lemma tip_le (i a : ℕ) : tip i a ≤ val := by
  have hw : 0 < wall i := by unfold wall; omega
  unfold tip
  split
  · apply (ceilRoot_iff (by positivity) (by decide : 1 ≠ 0)).mpr
    rw [pow_one,mul_comm val]
    exact Nat.mul_le_mul_right val (Nat.sub_le _ _)
  · exact Nat.zero_le _

lemma read_lt (v : Table) (i r : ℕ) : readV v i r < 3 * val := (v _ _).isLt

lemma bound_le (v : Table) (i r k : ℕ) : boundAt v i r k ≤ 3 * val := by
  unfold boundAt
  dsimp only
  split
  · apply max_le ((tip_le _ _).trans (by decide))
    refine Finset.sup_le_iff.mpr fun j _ => ?_
    split
    · exact (read_lt _ _ _).le
    · exact Nat.zero_le _
  · exact Nat.zero_le _

lemma sum_bound (s : Finset ℕ) (w f : ℕ → ℕ) (hw : ∑ k ∈ s, w k < 2 * den)
    (hf : ∀ k, f k ≤ 3 * val) :
    (∑ k ∈ s, w k * f k) < 6 * den * val := by
  apply lt_of_le_of_lt (sum_le_sum fun k _ => Nat.mul_le_mul_left (w k) (hf k))
  rw [← Finset.sum_mul]
  apply (Nat.mul_lt_mul_of_pos_right hw (by decide : 0 < 3 * val)).trans_le
  decide

theorem arithmetic_limits (v : Table) (i r : ℕ) :
    outlay v i r < 6*den*val ∧ bandSum v i r < 6*den*val ∧ 6*den*val < 2^63 :=
  ⟨sum_bound _ _ _ (multiplier_bounds i).1 (bound_le v i r),
    sum_bound _ _ _ (multiplier_bounds i).2 (fun _ => (read_lt _ _ _).le),by decide⟩

theorem cutoff_limits {i n : ℕ} (hi : i ≤ 1152) (hn : n ≤ 13) (y k : ℕ) :
    cutoff + 3*pre n y < 2^63 ∧ wall i*(cutoff/divAt (k+1)) < 2^63 := by
  constructor
  · have hp := pre_limit hn y
    change pre n y < 300 * 17592186044416 at hp
    change 17592186044416 + 3*pre n y < 9223372036854775808
    omega
  · have hm := mesh_mono.monotone hi
    apply lt_of_le_of_lt (Nat.mul_le_mul
      (show wall i ≤ 3*mesh 1152 + 512 from Nat.add_le_add_right (Nat.mul_le_mul_left 3 hm) _)
      (Nat.div_le_self cutoff (divAt (k+1))))
    decide

theorem Direct.positive (b : Bytes) (hd : Direct b) {i u : ℕ} (hi : cell i) (hu : u < nUnits) :
    0 < word b ((i-1)*nUnits+u) :=
  Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt (hd.gap i hi u hu))

end Grid

end
end Collatz.Weights
