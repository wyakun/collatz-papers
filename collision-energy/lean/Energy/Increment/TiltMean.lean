module

public import Energy.Increment.Formula
public import Energy.Increment.Stabilize
public import Energy.Small

@[expose] public section

/-! The tilted law has positive excess log height. Each term in the
tilted recursion can be estimated using the corresponding positive
term of the recurrence for the ordinary density. -/

namespace Energy.Increment.Grid
open Height Edge Gaussian Real Finset Filter Topology
noncomputable section

def centeredRow (m : ℕ) (c : ℝ) (v : ℕ) := tilt m v * (value m v + c)

lemma centeredRow_level (m : ℕ) (c : ℝ) : Level m (centeredRow m c) := by
  intro v
  rw [centeredRow,tilt_level m v,value,rho_periodic]
  rfl

lemma centeredRow_mean (m : ℕ) (c : ℝ) : rowMean m (centeredRow m c) = shiftAt tilt m + c := by
  unfold centeredRow
  simp only [mul_add,mean_add,mean_mul_right,tilt_mean,one_mul]
  rfl

lemma rho_of_tilt {m v : ℕ} (h : 0 < tilt m v) : 0 < rho m v :=
  (sqrt_pos.mpr h).trans_le (root_le_rho m v)

lemma tilted_point (m v : ℕ) :
    centeredRow (m+1) (-3/2) (2*v) + 9*branch (centeredRow m (1/2)) v ≤
      4*centeredRow (m+1) 0 v := by
  have h := rho_eq m v
  have ht := tilt_step m v
  have hp : 0 ≤ branch (rho m) v := by
    unfold branch
    split
    · exact rho_nonneg _ _
    exact le_rfl
  have h1 : centeredRow (m+1) (-3/2) (2*v) ≤ tilt (m+1) (2*v) * value (m+1) v := by
    unfold centeredRow
    rcases (tilt_nonneg (m+1) (2*v)).eq_or_lt with he|he
    · rw [← he,zero_mul,zero_mul]
    have he' := rho_of_tilt he
    have hy := log_le_log (div_pos he' (by norm_num : (0:ℝ)<2))
      (show rho (m+1) (2*v)/2 ≤ rho (m+1) v by linarith)
    rw [log_div he'.ne' (by norm_num)] at hy
    apply mul_le_mul_of_nonneg_left _ he.le
    rw [value,value,loc,loc]
    have hx := sigma_pos
    field_simp
    unfold sigma a
    linarith
  have h2 : branch (centeredRow m (1/2)) v ≤ branch (tilt m) v * value (m+1) v := by
    unfold branch at h ⊢
    by_cases hv : v%3 = 2
    · simp only [ite_eq_left hv] at h ⊢
      unfold centeredRow
      rcases (tilt_nonneg m (pre v)).eq_or_lt with he|he
      · rw [← he,zero_mul,zero_mul]
      have he' := rho_of_tilt he
      have hy := log_le_log (mul_pos (by norm_num : (0:ℝ)<3/2) he')
        (show 3/2*rho m (pre v) ≤ rho (m+1) v by linarith [rho_nonneg (m+1) (2*v)])
      rw [log_mul (by norm_num) he'.ne'] at hy
      apply mul_le_mul_of_nonneg_left _ he.le
      rw [value,value,loc,loc]
      push_cast
      have hx := sigma_pos
      field_simp
      rw [drift_eq,sigma,b]
      linarith
    simp [hv]
  have h3 : 4*tilt (m+1) v = tilt (m+1) (2*v)+9*branch (tilt m) v := by linarith
  rw [show 4*centeredRow (m+1) 0 v = (4*tilt (m+1) v) * value (m+1) v by
    rw [centeredRow,add_zero,mul_assoc],h3,add_mul,mul_assoc 9]
  linarith only [h1,h2]

theorem tilt_mono : Monotone (shiftAt tilt) := by
  apply monotone_nat_of_le_succ
  intro m
  have h := mean_le (m+1) (tilted_point m)
  rw [mean_add,mean_double (centeredRow_level _ _),mean_mul,
    mean_branch (centeredRow_level _ _),mean_mul,
    centeredRow_mean,centeredRow_mean,centeredRow_mean] at h
  linarith

lemma tilt_base : 4/5 < shiftAt tilt 1 := by
  have hp : shiftAt tilt 1 = (4/5*a-drift)/sigma := by
    norm_num [shiftAt,statistic,value,loc,Small.first_rows.1,Small.first_rows.2,
      Small.first,rowMean,Finset.sum_range_succ,a]
    ring
  have h := log_lt_log (by norm_num : (0:ℝ) < (3/2)^5)
    (by norm_num : (3/2:ℝ)^5 < 2^3)
  rw [log_pow,log_pow] at h
  push_cast at h
  rw [hp,lt_div_iff₀ sigma_pos,drift_eq,sigma,a,b]
  linarith

lemma converge_mean (hm : Mixing) (hP : PairMoment) {p : ℕ → Row} (hp : Family p) :
    Tendsto (shiftAt p) atTop (𝓝 (shift p)) := by
  obtain ⟨e,he,h⟩ := stabilized hm hP
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by
    rw [Real.norm_eq_abs];exact (h _ hp).2 k) he.tends

theorem tilt_shift (hm : Mixing) (hP : PairMoment) : 4/5 < shift tilt := by
  apply tilt_base.trans_le
  apply ge_of_tendsto (converge_mean hm hP (.inl rfl))
  exact (eventually_ge_atTop 1).mono fun _ h => tilt_mono h

end
end Energy.Increment.Grid
