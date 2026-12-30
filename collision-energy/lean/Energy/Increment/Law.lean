module

public import Energy.Increment.Probe
public import Energy.Increment.Kernel

@[expose] public section

/-! The strict height tail for a squared increment and its tilted limit.
The projection estimate is uniform in the observation level. -/

namespace Energy.Increment
open Height Edge Gaussian Real Filter Topology
noncomputable section

def cut (m : ℕ) (x : ℝ) (v : ℕ) := flag (exp x) (rho m v)

lemma cut_level (m : ℕ) (x : ℝ) : Level m (cut m x) := by
  intro v
  rw [cut,rho_periodic]
  rfl

def waveTail (d m : ℕ) (x : ℝ) :=
  rowMean (d+m+1) (fun i => if exp x < rho m i then wave (d+m) i else 0) /
    increment (d+m)

def tiltedTail (m : ℕ) (x : ℝ) :=
  rowMean m (fun i => if exp x < rho m i then tilt m i else 0)

lemma cut_mul (m : ℕ) (x : ℝ) (f : Row) :
    (fun i => if exp x < rho m i then f i else 0) = fun i => cut m x i * f i := by
  funext i
  simp only [cut,flag,ite_mul,one_mul,zero_mul]

lemma tail_eq (d m : ℕ) (x : ℝ) :
    waveTail d m x = rowMean m (fun i => cut m x i * weight d m i) := by
  rw [waveTail,cut_mul,coarse_test _ (cut_level _ _),div_eq_inv_mul,← mean_mul]
  congr 1
  funext v
  exact mul_left_comm _ _ _

theorem weight_error (hm : Mixing) (hp : PairMoment) {K : ℝ} (hK : Uniform K)
    (d m : ℕ) : gap m (weight d m) (tilt m) ≤ 2*K*projectionError d := by
  have hu : gap m (unscaled d m) (fun v => slope * tilt m v) ≤ projectionError d :=
    projected_wave hm hp d m
  have hh := (gap_mean _ _ _).trans hu
  rw [unscaled_mean,mean_mul,tilt_mean,mul_one,abs_sub_comm] at hh
  have he := (gap_tri m (unscaled d m) (fun v => slope * tilt m v)
    (fun v => increment (d+m) * tilt m v)).trans (add_le_add hu ((gap_scale _ _ _).le.trans hh))
  have hi := increment_pos (d+m)
  have he' : gap m (weight d m) (tilt m) =
      (increment (d+m))⁻¹ * gap m (unscaled d m) (fun v => increment (d+m) * tilt m v) := by
    rw [gap,gap,← mean_mul]
    congr 1
    funext v
    rw [weight,← abs_of_pos (inv_pos.mpr hi),← abs_mul,abs_of_pos (inv_pos.mpr hi),
      mul_sub,inv_mul_cancel_left₀ hi.ne']
  rw [he']
  exact (mul_le_mul (hK.2.2 _) he (gap_nn _ _ _) (zero_le_one.trans hK.1)).trans_eq (by ring)

lemma uniform_tail (hm : Mixing) (hp : PairMoment) {K : ℝ} (hK : Uniform K)
    (d m : ℕ) (x : ℝ) :
    |waveTail d m x - tiltedTail m x| ≤ 2*K*projectionError d := by
  rw [tail_eq,tiltedTail,cut_mul]
  apply (gap_mean _ _ _).trans
  apply le_trans _ (weight_error hm hp hK d m)
  apply mean_le
  intro i
  change |cut m x i * weight d m i - cut m x i * tilt m i| ≤ |weight d m i - tilt m i|
  unfold cut flag
  split <;> simp

theorem tail_limit (hm : Mixing) (hp : PairMoment) (m : ℕ) (x : ℝ) :
    Tendsto (fun d => waveTail d m x) atTop (𝓝 (tiltedTail m x)) := by
  obtain ⟨K,hK⟩ := uniform hm hp
  have h := (projection_rapid hm hp).tends.const_mul (2*K)
  rw [mul_zero] at h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ h
  intro d
  rw [Real.norm_eq_abs]
  exact uniform_tail hm hp hK d m x

end
end Energy.Increment
