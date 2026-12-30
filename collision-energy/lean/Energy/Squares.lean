module

public import Energy.Inputs
public import Energy.Transfer

@[expose] public section

/-! Both positive and signed rows have the same pointwise quadratic recursion. -/

namespace Energy
open Finset Function
noncomputable section

def normOne (d : ℕ) (f : Row) := rowMean d (fun i => |f i|)

def gap (d : ℕ) (f g : Row) := rowMean d (fun i => |f i - g i|)

lemma gap_nn (d : ℕ) (f g : Row) : 0 ≤ gap d f g :=
  mean_nonneg _ fun _ => abs_nonneg _

lemma gap_tri (d : ℕ) (f g h : Row) : gap d f h ≤ gap d f g + gap d g h := by
  unfold gap
  rw [← mean_add]
  exact mean_le _ fun i => abs_sub_le _ _ _

lemma gap_symm (d : ℕ) (f g : Row) : gap d f g = gap d g f := by
  simp only [gap, abs_sub_comm (f _) (g _)]

@[simp] lemma gap_self (d : ℕ) (f : Row) : gap d f f = 0 := by simp [gap]

lemma gap_mean (d : ℕ) (f g : Row) :
    |rowMean d f - rowMean d g| ≤ gap d f g := by
  rw [← mean_sub]
  exact abs_mean _ _

lemma gap_coarse (D d : ℕ) (f g : Row) :
    gap d (coarse D d f) (coarse D d g) ≤ gap D f g := by
  simp only [gap, ← coarse_sub]
  exact coarse_contraction _ _ _

lemma gap_scale (d : ℕ) (a b : ℝ) :
    gap d (fun v => a * tilt d v) (fun v => b * tilt d v) = |a-b| := by
  simp only [gap, ← sub_mul, abs_mul, abs_of_nonneg (tilt_nonneg _ _),
    mean_mul, tilt_mean, mul_one]

def quadratic (f g : Row) (x : ℕ) := f x ^ 2 + (2/3)*(f x * g (3*x+1))

lemma quadratic_level {d : ℕ} {f g : Row} (hf : Level d f) (hg : Level (d+1) g) :
    Level d (quadratic f g) := by
  intro v
  rw [quadratic, quadratic, hf v, mul_add, ← pow_succ', add_right_comm, hg]

/-- Keeping the off-diagonal products inside the new transfer. -/
theorem quadratic_step {d : ℕ} {f g : Row} (hf : Level d f) (hg : Level (d+1) g)
    (h : Step (1/2) f g) :
    (fun x => g x ^ 2) = send (1/4) d (quadratic f g) := by
  have hq := quadratic_level hf hg
  apply step_unique (by norm_num) (by norm_num) (level_sq hg)
    (send_level _ hq) _ (send_step (by norm_num) (by norm_num) hq)
  intro v
  dsimp only
  rw [h v]
  by_cases hv : v%3 = 2
  · simp only [branch, ite_eq_left hv, quadratic, pre_eq hv]
    ring
  simp only [branch, ite_eq_right hv]
  ring

def densitySq (d : ℕ) (v : ℕ) := rho d v ^ 2
def wave (d : ℕ) (v : ℕ) := rowDiff d v ^ 2

lemma wave_level (n : ℕ) : Level (n+1) (wave n) :=
  level_sq (rowDiff_periodic _)

lemma density_level (n : ℕ) : Level n (densitySq n) :=
  level_sq (rho_periodic _)

lemma wave_mean (d : ℕ) : rowMean (d+1) (wave d) = increment d :=
  (increment_diff d).symm

theorem density_step (d : ℕ) : densitySq (d+1) =
    send (1/4) d (quadratic (rho d) (rho (d+1))) :=
  quadratic_step (rho_periodic _) (rho_periodic _) (rho_step d)

lemma difference_step (d : ℕ) : Step (1/2) (rowDiff d) (rowDiff (d+1)) := by
  intro v
  rw [rowDiff_step d v]
  ring

theorem wave_step (d : ℕ) : wave (d+1) =
    send (1/4) (d+1) (quadratic (rowDiff d) (rowDiff (d+1))) :=
  quadratic_step (rowDiff_periodic _) (rowDiff_periodic _) (difference_step _)

theorem wave_error (d : ℕ) :
    gap (d+2) (wave (d+1)) (send (1/4) (d+1) (wave d)) ≤ defectCost d := by
  rw [wave_step]
  apply (send_contraction (by norm_num) (by norm_num)
    (quadratic_level (rowDiff_periodic _) (rowDiff_periodic _)) (wave_level d)).trans
  simp only [quadratic, wave, add_sub_cancel_left, abs_mul (2/3 : ℝ),
    abs_of_pos (by norm_num : (0:ℝ) < 2/3), mean_mul, defectCost]
  exact le_rfl

theorem increment_error (d : ℕ) :
    |increment (d+1) - increment d| ≤ defectCost d := by
  have h := (gap_mean _ _ _).trans (wave_error d)
  rwa [mean_send (by norm_num) (by norm_num) (wave_level d), wave_mean, wave_mean] at h

theorem density_walk (d k v : ℕ) :
    walk (1/4) d k (densitySq d) v ≤ densitySq (d+k) v := by
  induction k generalizing v with
  | zero => exact le_rfl
  | succ k ih =>
    rw [walk, ← Nat.add_assoc, density_step]
    apply send_mono (by norm_num) (by norm_num)
    intro x
    exact (ih x).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (pair_nonneg (d+k) x)))

end
end Energy

/-! Signed differences and the cost of separating the first gaps. -/

namespace Energy
open Finset Function Real Filter Topology
noncomputable section

lemma power_cut {x R δ : ℝ} (hx : 0 ≤ x) (hR : 1 ≤ R) (hd : 0 < δ)
    (he : R ≤ x) : x ≤ (1/R^δ) * x^(1+δ) := by
  have hR' := zero_lt_one.trans_le hR
  rw [rpow_add (hR'.trans_le he), Real.rpow_one, one_div, inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hR'.le he hd.le) hx

lemma product_cut {x y u w R δ : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : |u| ≤ 2*x) (hw : |w| ≤ 2*y) (hR : 1 ≤ R) (hd : 0 < δ) :
    |u*w| ≤ 2*R*(|u|+|w|) + 4*(1/R^δ)*(x*y)^(1+δ) := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  rw [abs_mul]
  by_cases h : R ≤ x*y
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    apply (mul_le_mul hu hw (abs_nonneg _) (by positivity)).trans
    linarith [power_cut (mul_nonneg hx hy) hR hd h]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  by_cases xx : x ≤ R
  · have hz : |u| ≤ 2*R := by linarith
    exact mul_le_mul hz (le_add_of_nonneg_left (abs_nonneg _))
      (abs_nonneg _) (by positivity)
  have yy : y ≤ R := by
    by_contra! hh
    exact h ((le_mul_of_one_le_left hp.le (hR.trans (le_of_not_ge xx))).trans
      (mul_le_mul_of_nonneg_left hh.le hx))
  rw [mul_comm |u|]
  exact mul_le_mul (hw.trans (by linarith)) (le_add_of_nonneg_right (abs_nonneg _))
    (abs_nonneg _) (by positivity)

lemma oscill_nonneg (n : ℕ) : 0 ≤ oscill n :=
  mean_nonneg _ fun _ => abs_nonneg _

lemma cost_estimate {R δ B : ℝ} (hR : 1 ≤ R) (hd : 0 < δ) (n : ℕ)
    (hB : rowMean n (fun v => pair n v ^ (1+δ)) ≤ B) :
    defectCost n ≤ 2*R*(oscill n+3*oscill (n+1)) + 4*(1/R^δ)*B := by
  have hp : 0 < R := zero_lt_one.trans_le hR
  have he (v : ℕ) :=
    product_cut (rho_nonneg n v) (rho_nonneg (n+1) (3*v+1))
      (diff_bound n v) (diff_bound (n+1) (3*v+1)) hR hd
  rw [defectCost]
  refine (mul_le_of_le_one_left (mean_nonneg _ fun _ => abs_nonneg _)
    (by norm_num : (2:ℝ)/3 ≤ 1)).trans ((mean_le _ he).trans ?_)
  rw [mean_add, mean_mul, mean_add, mean_mul]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mean_odd (fun v => |rowDiff (n+1) v|) _ fun _ => abs_nonneg _)) (by positivity)
  have h : Level n (fun v => pair n v ^ (1+δ)) :=
    fun v => congrArg (fun x : ℝ => x ^ (1+δ)) (pair_level n v)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (rowMean_stable n.le_succ h).le.trans hB

theorem cost_rapid (hm : Mixing) (hp : PairMoment) : Rapid defectCost := by
  obtain ⟨δ,hd,B,hB,hbound⟩ := hp
  intro k
  obtain ⟨l,hl⟩ := exists_nat_gt (k/δ : ℝ)
  have hδ : (k:ℝ) ≤ l * δ := (div_lt_iff₀ hd).mp hl |>.le
  have hs : Rapid (fun n => oscill n + 3*oscill (n+1)) :=
    Rapid.add hm ((Rapid.shift hm 1).mul_left 3)
  obtain ⟨A,hA,ha⟩ := hs (k+l)
  refine ⟨2*A+4*B,by positivity,fun n => ?_⟩
  have hn := scale_pos n
  have hR : 1 ≤ scale n ^ l := one_le_pow₀ (scale_one n)
  have hv : scale n ^ k ≤ (scale n ^ l) ^ δ := by
    rw [← rpow_natCast_mul hn.le, ← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (scale_one n) hδ
  rw [abs_of_nonneg (cost_nonneg n)]
  apply (mul_le_mul_of_nonneg_right (cost_estimate hR hd n (hbound n)) (by positivity)).trans
  rw [add_mul]
  apply add_le_add
  · have c := ha n
    rw [abs_of_nonneg (add_nonneg (oscill_nonneg _) (mul_nonneg (by norm_num)
      (oscill_nonneg _))), pow_add] at c
    linarith
  apply (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 4*(1/(scale n ^ l)^δ)*B)).trans
  exact le_of_eq (by field_simp)

end
end Energy
