module

public import Energy.Moment.Upgrade
public import Energy.Limits

@[expose] public section

/-!
# Individual gaps and the ordered cross term

The label j represents a gap of length j+1. Two distinct labels remain
distinct even when their affine maps agree modulo the working modulus.
-/

namespace Energy
noncomputable section
open Finset Filter Topology

def piece (r : ℝ) (f : Row) (v j : ℕ) := r^j * (3*(1-r)) * branch f (2^j*v)

theorem step_series {r : ℝ} {d : ℕ} {f g : Row} (hr : 0 ≤ r) (hu : r < 1)
    (hf : ∀ x, 0 ≤ f x) (hg : Level (d+1) g) (hs : Step r f g) (v : ℕ) :
    HasSum (piece r f v) (g v) := by
  have hn (j : ℕ) : 0 ≤ piece r f v j := by
    have hp := sub_pos.mpr hu
    unfold piece branch
    split
    · exact mul_nonneg (by positivity) (hf _)
    rw [mul_zero]
  have he (n : ℕ) : ∑ j ∈ range n, piece r f v j = g v - r^n * g (2^n*v) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,ih,piece,pow_succ,pow_succ',Nat.mul_assoc,hs (2^n*v)]
      ring
  have h : Tendsto (fun n => r^n*g (2^n*v)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have hb := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hu).mul_const
      (normOne (d+1) g * 3^(d+1))
    rw [zero_mul] at hb
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (Eventually.of_forall fun _ => abs_nonneg _)
    refine Eventually.of_forall fun n => ?_
    rw [abs_mul, abs_of_nonneg (pow_nonneg hr _)]
    exact mul_le_mul_of_nonneg_left (point_norm hg _) (pow_nonneg hr _)
  rw [hasSum_iff_tendsto_nat_of_nonneg hn]
  simpa only [he,sub_zero] using h.const_sub (g v)

theorem tilt_series (n v : ℕ) :
    HasSum (fun j : ℕ => 3 * (3 / (4:ℝ)^(j+1)) * branch (tilt n) (2^j*v))
      (tilt (n+1) v) := by
  convert step_series (by norm_num) (by norm_num) (tilt_nonneg n) (tilt_level (n+1))
    (tilt_step n) v using 1
  funext j
  rw [piece, div_pow, one_pow, pow_succ]
  ring

def part (n : ℕ) := piece (1/2) (rho n)

theorem part_series (n v : ℕ) : HasSum (part n v) (rho (n+1) v) :=
  step_series (by norm_num) (by norm_num) (rho_nonneg n) (rho_periodic (n+1)) (rho_step n) v

theorem diagonal_series (n v : ℕ) :
    HasSum (fun j => part n v j ^ 2) (send (1/4) n (densitySq n) v) := by
  convert step_series (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (fun i => sq_nonneg (rho n i)) (send_level _ (density_level n))
    (send_step (by norm_num) (by norm_num) (density_level n)) v using 1
  funext j
  unfold part piece branch
  rw [mul_pow,mul_pow,← pow_mul,Nat.mul_comm j 2,pow_mul,
    show (1/2:ℝ)^2=1/4 by norm_num]
  split <;> ring

theorem off_ordered (n v : ℕ) :
    HasSum (fun i => ∑' j, if i = j then 0 else part n v i * part n v j) (off n v) := by
  have h := part_series n v
  have hr (i : ℕ) :
      (∑' j, if i = j then 0 else part n v i * part n v j) =
        part n v i * rho (n+1) v - part n v i ^ 2 := by
    convert ((h.mul_left (part n v i)).sub (hasSum_ite_eq' i (part n v i ^ 2))).tsum_eq using 2
    funext j
    by_cases he : i = j
    · subst j
      simp [sq]
    simp [he]
  simp only [hr]
  rw [off,densitySq,sq]
  exact (h.mul_right _).sub (diagonal_series n v)

end
end Energy
