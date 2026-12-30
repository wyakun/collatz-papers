module

public import Energy.Front.Mixed
public import Energy.Front.Powers

@[expose] public section

/-! Prefix and suffix estimates at the critical multiplier. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

open Entropy Overlap

lemma fractional {H : ℝ} (hH : 0 ≤ H) (n l : ℕ) :
    overlap H (n+l) ≤ collision (n+l) - collision l +
      2 * (H^p * rowMean n (tilted p n)) * psi l := by
  let f (v : ℕ) := rho l v ^ p
  have hf : Level l f := fun v => by simp only [f,rho_periodic l v]
  have hn (v : ℕ) : 0 ≤ f v := rpow_nonneg (rho_nonneg _ _) _
  have he (v : ℕ) : meetRow H (n+l) v ≤ (rho (n+l) v-rho l v)^2 +
      (2*H^p)*(f v*tilted p (n+l) v) := by
    apply (split_power (x := rho (n+l) v) ph pu (rho_nonneg l v)
      (mul_nonneg hH (tilt_nonneg (n+l) v))).trans
    rw [mul_rpow hH (tilt_nonneg _ _),tilted,← rpow_natCast_mul (rho_nonneg l v),
      show ((2:ℕ):ℝ)*(1-p) = p by norm_num [p]]
    unfold f
    exact le_of_eq (by ring)
  apply (mean_le _ he).trans
  rw [mean_add,mean_mul,collision_difference (Nat.le_add_left l n),coarse_test _ hf,
    ← mul_assoc 2, mul_assoc (2*H^p)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [psi,← mean_mul]
  apply mean_le
  intro v
  apply (mul_le_mul_of_nonneg_left (exact_coarse n l v) (hn v)).trans
  rw [joint];unfold f
  exact le_of_eq (by ring)

lemma scaled_estimate (hm : Mixing) (hp : PairMoment) {t : ℝ} (h : Critical t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, overlapLimit (scaleAt t n) ≤ slope * n + C := by
  obtain ⟨A,hA,ha⟩ := scalar_uniform hm hp
  obtain ⟨B,hB,hb⟩ := psi_bound hm hp
  obtain ⟨C,hC,hc⟩ := moment_bound h pp (exponent_range h).1
  refine ⟨2*A+2*C*B,by positivity,fun n => ?_⟩
  have hh := scaleAt_pos t n
  have hu : Tendsto (fun l : ℕ => n+l) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left i n) tendsto_id
  have ht := (overlap_converges hh.le).comp hu
  refine le_of_tendsto' ht (fun l => ?_)
  have hk := mul_le_mul (mul_le_mul_of_nonneg_left (hc n) (show (0:ℝ) ≤ 2 by norm_num))
    (hb l) (psi_nn l) (by positivity)
  apply (fractional hh.le n l).trans
  have he := (abs_le.mp (ha (n+l))).2
  rw [Nat.cast_add] at he
  change 2*(scaleAt t n ^ p * rowMean n (tilted p n))*psi l ≤ 2*C*B at hk
  linarith only [he,(abs_le.mp (ha l)).1,hk]

end
end Energy.Front

/-! From a sequence of critical multipliers to every multiplier and observed depth. -/

namespace Energy.Front
open Real Finset Filter Topology
noncomputable section

open Entropy Overlap

variable {t : ℝ}

def center (t H : ℝ) := (log H - correction t * log (log H)) / divergence t

/-- Take the first critical multiplier that reaches H. -/
lemma pick_index (h : Critical t) {H : ℝ} (hH : 1 < H) :
    ∃ n : ℕ, H ≤ scaleAt t (n+1) ∧ scaleAt t n < H := by
  have hd := divergence_pos (critical_range h)
  have hp := correction_pos h
  obtain ⟨m,hm⟩ := exists_nat_gt (log H/divergence t)
  have he : ∃ k : ℕ, H ≤ scaleAt t k := by
    refine ⟨m,?_⟩
    rw [← log_le_log_iff (zero_lt_one.trans hH) (scaleAt_pos _ _),scaleAt,log_exp]
    exact (((div_lt_iff₀ hd).mp hm).le.trans_eq (mul_comm _ _)).trans
      (le_add_of_nonneg_right (mul_nonneg hp.le (log_nonneg (by simp))))
  let k := Nat.find he
  have hk : H ≤ scaleAt t k := Nat.find_spec he
  have hn : 0 < k := by
    by_contra! hz
    have h0 : k = 0 := by omega
    rw [h0] at hk
    exact hH.not_ge (by simpa [scaleAt] using hk)
  exact ⟨k-1, by rwa [Nat.sub_add_cancel hn], lt_of_not_ge (Nat.find_min he
    (show k-1 < k by omega))⟩

lemma index_bound (h : Critical t) {H : ℝ} (hH : 1 < H) {n : ℕ}
    (ha : H ≤ scaleAt t (n+1)) (hb : scaleAt t n < H) :
    ((n+1:ℕ):ℝ) ≤ center t H +
      (1 + correction t * log (divergence t + correction t) / divergence t) := by
  have hd := divergence_pos (critical_range h)
  have hp := correction_pos h
  have hh := log_pos hH
  have h1 := log_le_log (zero_lt_one.trans hH) ha
  have h2 := log_lt_log (scaleAt_pos _ _) hb
  rw [scaleAt,log_exp,Nat.cast_succ] at h1
  rw [scaleAt,log_exp] at h2
  have h3 := log_le_sub_one_of_pos (show (0:ℝ)<n+1+1 by positivity)
  have h4 : log H ≤ (divergence t+correction t)*(n+1) := by
    linarith only [h1,mul_le_mul_of_nonneg_left h3 hp.le]
  have h5 := log_le_log hh h4
  rw [log_mul (by positivity) (by positivity)] at h5
  rw [center,Nat.cast_succ,← sub_le_iff_le_add,sub_add_eq_sub_sub,
    le_div_iff₀ hd,sub_mul,div_mul_cancel₀ _ hd.ne']
  linarith only [h2,mul_le_mul_of_nonneg_left h5 hp.le]

theorem sharp_overlap (hm : Mixing) (hp : PairMoment) (h : Critical t) :
    ∃ C : ℝ, ∀ H : ℝ, 1 < H → overlapLimit H ≤ slope * center t H + C := by
  obtain ⟨C,_,hC⟩ := scaled_estimate hm hp h
  refine ⟨C+slope*(1+correction t*log (divergence t+correction t)/divergence t),
    fun H hH => ?_⟩
  obtain ⟨n,h1,h2⟩ := pick_index h hH
  have hu := (limit_mono h1).trans (hC (n+1))
  linarith only [hu,mul_le_mul_of_nonneg_left (index_bound h hH h1 h2) (slope_pos hm hp).le]

lemma center_mul (h : Critical t) {H L : ℝ} (hH : 1 < H) (hL : 1 ≤ L) :
    center t (L*H) ≤ center t H + log L / divergence t := by
  have hp := zero_lt_one.trans_le hL
  have hq := zero_lt_one.trans hH
  have ht := log_le_log (log_pos hH) (log_le_log hq (le_mul_of_one_le_left hq.le hL))
  rw [center,center,← add_div]
  apply div_le_div_of_nonneg_right _ (divergence_pos (critical_range h)).le
  have hz := mul_le_mul_of_nonneg_left ht (correction_pos h).le
  linarith only [hz,log_mul hp.ne' hq.ne']

theorem sharp_deficit (hm : Mixing) (hp : PairMoment) (h : Critical t) :
    ∃ C : ℝ, ∀ m n : ℕ, 2 ≤ m → m ≤ n →
      (m:ℝ) - n*totalVariation m (n-m) ≤ center t m + C := by
  obtain ⟨A,hA,ha⟩ := scalar_uniform hm hp
  obtain ⟨B,_,hb⟩ := comparison_scaled hm hp
  obtain ⟨C,hc⟩ := sharp_overlap hm hp h
  have hD := slope_pos hm hp
  let L := 1+A+slope
  have hL : 1 ≤ L := by unfold L;linarith
  refine ⟨log L / divergence t + (B+C)/slope,fun m n h₁ h₂ => ?_⟩
  have hM : 1 < (m:ℝ) := by exact_mod_cast (show 1 < m by omega)
  have hU : (m:ℝ) ≤ L*m := le_mul_of_one_le_left (by positivity) hL
  have hl : collision m ≤ L*m := by
    unfold L
    nlinarith only [(abs_le.mp (ha m)).2,hM,hA]
  have h₃ : shared m ≤ slope * center t (L*m) + C :=
    ((overlap_le_limit (collision m) m).trans (limit_mono hl)).trans
      (hc (L*m) (hM.trans_le hU))
  have h₄ := mul_le_mul_of_nonneg_left (center_mul h hM hL) hD.le
  have h₅ := (abs_le.mp (hb m (n-m))).2
  rw [Nat.sub_add_cancel h₂] at h₅
  apply le_of_mul_le_mul_left _ hD
  linarith only [h₃,h₄,h₅,div_mul_cancel₀ (B+C) hD.ne']

end
end Energy.Front
