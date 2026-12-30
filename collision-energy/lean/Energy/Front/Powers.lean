module

public import Energy.Front.Calibration

@[expose] public section

/-! Geometric summation below the critical moment. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

open Entropy Overlap

variable {p t : ℝ}

def costScale (p : ℝ) (k : ℕ) := exp (log 4*(k+1)*p)

lemma cost_pos (p : ℝ) (k : ℕ) : 0 < costScale p k := exp_pos _

lemma slicing (hp : 0 < p) {x : ℝ} (hx : 0 ≤ x) (N : ℕ)
    (hN : x ≤ exp (log 4*N)) :
    x^p ≤ 1 + ∑ j ∈ range N, costScale p j * min 1 (exp (-log 4*j)*x) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,exp_zero] at hN
    simpa using rpow_le_rpow hx hN hp.le
  | succ N ih =>
    rw [sum_range_succ,← add_assoc]
    rcases le_or_gt x (exp (log 4*N)) with h|h
    · exact (ih h).trans (le_add_of_nonneg_right (mul_nonneg (cost_pos _ _).le
        (le_min zero_le_one (mul_nonneg (exp_pos _).le hx))))
    have h1 : 1 ≤ exp (-log 4*N)*x := by
      rw [neg_mul,exp_neg,inv_mul_eq_div,one_le_div (exp_pos _)]
      exact h.le
    have h2 : x^p ≤ costScale p N := by
      push_cast at hN
      exact (rpow_le_rpow hx hN hp.le).trans_eq (by rw [costScale,exp_mul _ p])
    rw [min_eq_left h1,mul_one]
    exact h2.trans (le_add_of_nonneg_left (add_nonneg zero_le_one
      (sum_nonneg fun i _ => mul_nonneg (cost_pos _ _).le
        (le_min zero_le_one (mul_nonneg (exp_pos _).le hx)))))

lemma scale_slices (hp : 0 < p) (t : ℝ) (n : ℕ) :
    ∃ N : ℕ, scaleAt t n ^ p * rowMean n (tilted p n) ≤
      1 + ∑ j ∈ range N, costScale p j * trial (scaleAt t n * exp (-log 4*j)) n := by
  let H := scaleAt t n
  have hH : 0 < H := scaleAt_pos _ _
  have hl : 0 < log 4 := log_pos (by norm_num)
  obtain ⟨N,hN⟩ := exists_nat_gt (log (H*3^n)/log 4)
  have hb : H*3^n < exp (log 4*N) := by
    rw [← log_lt_log_iff (by positivity) (exp_pos _),log_exp,mul_comm (log 4)]
    exact (div_lt_iff₀ hl).mp hN
  let g (j : ℕ) (v : ℕ) := costScale p j * capRow (H * exp (-log 4*j)) n v
  have he (v : ℕ) : H^p * tilted p n v ≤ 1 + ∑ j ∈ range N, g j v := by
    have hn := tilt_nonneg n v
    have hu := point_norm (tilt_level n) v
    rw [normOne,abs_of_nonneg hn] at hu
    simp_rw [abs_of_nonneg (tilt_nonneg n _)] at hu
    rw [tilt_mean,one_mul] at hu
    have h := slicing hp (mul_nonneg hH.le hn) N
      ((mul_le_mul_of_nonneg_left hu hH.le).trans hb.le)
    rw [mul_rpow hH.le hn] at h
    simpa only [g,tilted,capRow,mul_assoc,mul_left_comm, mul_comm] using h
  have hh := mean_le n he
  rw [mean_mul,mean_add,mean_const,mean_of_sum n N g] at hh
  unfold g at hh
  simp_rw [mean_mul] at hh
  exact ⟨N,hh⟩

theorem moment_bound (h : Critical t) (hp : 0 < p) (hu : p < exponent t) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, scaleAt t n ^ p * rowMean n (tilted p n) ≤ C := by
  let d := speed t - p*log 4
  have hd : 0 < d := sub_pos.mpr ((lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<4))).mp hu)
  obtain ⟨B,hB,hb⟩ := cutoff h
  let D := B * exp (log 4*p)
  let q (k : ℕ) := D * (exp (-d)^k + k*exp (-d)^k)
  have hq : Summable q := (((geo_sum hd).summable).add (geo_linear hd)).mul_left D
  have hn (k : ℕ) : 0 ≤ q k := by unfold q D;positivity
  refine ⟨1+∑' k, q k, add_pos_of_pos_of_nonneg one_pos (tsum_nonneg hn), fun n => ?_⟩
  obtain ⟨N,hN⟩ := scale_slices hp t n
  refine hN.trans (add_le_add le_rfl (le_trans ?_ (hq.sum_le_tsum (range N) (fun k _ => hn k))))
  apply sum_le_sum
  intro k _
  apply (mul_le_mul_of_nonneg_left (hb n k (Nat.cast_nonneg _)) (cost_pos p k).le).trans_eq
  calc
    _ = B*(1+k) * exp (log 4*(k+1)*p + -speed t*k) := by rw [exp_add,costScale];ring
    _ = q k := by
      rw [show log 4*((k:ℝ)+1)*p + -speed t*k = log 4*p+k*(-d) by unfold d;ring,
        exp_add, exp_nat_mul]
      unfold q D
      ring

end
end Energy.Front
