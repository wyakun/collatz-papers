module

public import Energy.Increment.Cost
public import Energy.Edge.Operator

@[expose] public section

/-! Bounded Lipschitz tests on the range of a single transfer step.
All constants here are independent of the unobserved depth. -/

namespace Energy.Increment
open Height Edge Real
noncomputable section

lemma cell_log (m v : ℕ) : |log (rho m v)| ≤ 5*m := by
  by_cases h : rho m v = 0
  · rw [h,log_zero,abs_zero]
    positivity
  have hr := (rho_nonneg _ _).lt_of_ne (Ne.symm h)
  have hf : (3/16:ℝ)^m ≤ rho m v := by
    cases m with
    | zero => simp [rho,table]
    | succ m =>
      have hv : v%3 ≠ 0 := fun he => h (rho_zero_nonunit _ he)
      apply le_trans _ (root_le_rho _ _)
      apply le_sqrt_of_sq_le
      rw [← pow_mul,Nat.mul_comm,pow_mul,show (3/16:ℝ)^2 = 9/256 by norm_num]
      exact tilt_floor _ hv
  have h1 := log_le_log (by positivity) hf
  have h2 := log_le_log hr (rho_le m v)
  rw [log_pow,show (3/16:ℝ) = (16/3:ℝ)⁻¹ by norm_num,log_inv] at h1
  rw [log_pow] at h2
  have h3 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16/3)
  have h4 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  rw [abs_le]
  constructor <;> nlinarith [(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]

def radius (m : ℕ) := (5+a+b)*scale m

lemma radius_pos (m : ℕ) : 0 < radius m :=
  mul_pos (by linarith [a_pos,b_pos]) (scale_pos m)

lemma radius_ge (m : ℕ) : 5*((m:ℝ)+1)+a+b ≤ radius m := by
  unfold radius scale
  nlinarith [a_pos,b_pos,(Nat.cast_nonneg m : 0 ≤ (m:ℝ))]

lemma cell_in (m v : ℕ) : |log (rho (m+1) v)| ≤ radius m := by
  apply (cell_log _ _).trans
  push_cast
  linarith [radius_ge m,a_pos,b_pos]

lemma cell_left (m v : ℕ) : |log (rho (m+1) v) - a| ≤ radius m := by
  apply (abs_sub _ _).trans
  rw [abs_of_pos a_pos]
  have h := cell_log (m+1) v
  push_cast at h
  linarith [radius_ge m,b_pos]

lemma cell_right (m v : ℕ) : |log (rho m v) + b| ≤ radius m := by
  apply (abs_add_le _ _).trans
  rw [abs_of_pos b_pos]
  linarith [cell_log m v,radius_ge m,a_pos]

structure Control (f : ℝ → ℝ) (m : ℕ) (R : ℝ) : Prop where
  nn : 0 ≤ R
  size : ∀ y, |y| ≤ radius m → |f y| ≤ R
  lip : ∀ y z, |y| ≤ radius m → |z| ≤ radius m → |f y - f z| ≤ R * |y-z|

theorem branch_cost {u v z c K t w R : ℝ} {m : ℕ} {f : ℝ → ℝ}
    (hf : Control f m R) (hc : 0 < c) (h : c*z = u+v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hk : 1 ≤ K) (ht : u*v ≤ 3*t) (hw : 0 ≤ w)
    (hs : w ≤ K^2*u^2) (hz' : |log z| ≤ radius m)
    (hu' : |log u - log c| ≤ radius m) :
    |w * (f (log z) - f (log u - log c))| ≤ 3*K^2*R * min w t := by
  have ht' : 0 ≤ t := by linarith [mul_nonneg hu hv]
  have hr := hf.nn
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ 3*K^2*R)]
  apply le_min
  · rw [abs_mul,abs_of_nonneg hw,mul_comm w]
    apply mul_le_mul_of_nonneg_right _ hw
    apply (abs_sub _ _).trans
    apply (add_le_add (hf.size _ hz') (hf.size _ hu')).trans
    nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ 3*K^2 by nlinarith) hr]
  rcases hu.eq_or_lt with he|hu
  · have : w = 0 := le_antisymm (hs.trans (by rw [← he];simp)) hw
    rw [this,zero_mul,abs_zero]
    positivity
  have hp : 0 < u+v := by positivity
  have hz : 0 < z := pos_of_mul_pos_right (h.symm ▸ hp : 0 < c*z) hc.le
  have he : log z - (log u - log c) = log ((u+v)/u) := by
    rw [log_div hp.ne' hu.ne',← h,log_mul hc.ne' hz.ne'];ring
  have h0 : 0 ≤ log ((u+v)/u) := log_nonneg ((le_div_iff₀ hu).mpr (by linarith))
  have hh : log ((u+v)/u) ≤ v/u := by
    apply (log_le_sub_one_of_pos (div_pos hp hu)).trans
    field_simp;linarith
  rw [abs_mul,abs_of_nonneg hw]
  have hf' := hf.lip _ _ hz' hu'
  rw [he,abs_of_nonneg h0] at hf'
  apply (mul_le_mul hs (hf'.trans (mul_le_mul_of_nonneg_left hh hr))
    (abs_nonneg _) (by positivity)).trans
  calc
    K^2*u^2*(R*(v/u)) = (K^2*R)*(u*v) := by field_simp
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left ht (show 0 ≤ K^2*R by positivity)]

def observedAt (d m : ℕ) (f : ℝ → ℝ) (v : ℕ) := weight d m v * f (log (rho m v))
def probe (d m : ℕ) (f : ℝ → ℝ) := rowMean m (observedAt d m f)

lemma observed_level (d m : ℕ) (f : ℝ → ℝ) : Level m (observedAt d m f) := by
  intro v
  rw [observedAt,weight_level d m v,rho_periodic]
  rfl

def leftShift (f : ℝ → ℝ) (y : ℝ) := f (y-a)
def rightShift (f : ℝ → ℝ) (y : ℝ) := f (y+b)

lemma merged {K : ℝ} (hK : Uniform K) (d m v : ℕ)
    {f : ℝ → ℝ} {R : ℝ} (hf : Control f m R) :
    |(weight d (m+1) (2*v) + 9*branch (weight d m) v) * f (log (rho (m+1) v)) -
      observedAt d (m+1) (leftShift f) (2*v) - 9*branch (observedAt d m (rightShift f)) v| ≤
      (27*K^2*R) * branch (loss d m) v := by
  have hR := hf.nn
  have h := rho_eq m v
  unfold branch at *
  by_cases hv : v%3 = 2
  · simp only [ite_eq_left hv] at h ⊢
    have he : 2*v=3*pre v+1 := (pre_eq hv).symm
    rw [he] at h ⊢
    have hy := rho_nonneg (m+1) (3*pre v+1)
    have hx := rho_nonneg m (pre v)
    have hb : log (2/3) = -b := by
      rw [b,show (2/3:ℝ) = (3/2:ℝ)⁻¹ by norm_num,log_inv]
    have h1 := branch_cost (z := rho (m+1) v) (v := 3*rho m (pre v)) (t := pair m (pre v))
      hf (show (0:ℝ) < 2 by norm_num) (by linarith) hy (by positivity)
      hK.1 (by unfold pair; exact le_of_eq (by ring)) (weight_nn d _ _) (weight_bound hK d _ _)
      (cell_in _ _) (cell_left _ _)
    have h2 := branch_cost (z := rho (m+1) v) (v := rho (m+1) (3*pre v+1)/3) (t := pair m (pre v))
      hf (show (0:ℝ) < 2/3 by norm_num) (by linarith) hx (by positivity)
      hK.1 (by unfold pair; nlinarith) (weight_nn d _ _) (weight_bound hK d _ _)
      (cell_in _ _) (by rw [hb,sub_neg_eq_add]; exact cell_right _ _)
    rw [hb,sub_neg_eq_add] at h2
    have h3 : 0 ≤ K^2 * R * min (weight d (m+1) (3*pre v+1)) (pair m (pre v)) :=
      mul_nonneg (by positivity) (le_min (weight_nn _ _ _) (pair_nn _ _))
    rw [abs_le] at h1 h2 ⊢
    unfold observedAt loss leftShift rightShift a
    constructor <;> linarith
  simp only [ite_eq_right hv,mul_zero,add_zero,sub_zero] at h ⊢
  have h1 := branch_cost (z := rho (m+1) v) (v := 0) (t := 0)
    hf (show (0:ℝ) < 2 by norm_num) (by linarith) (rho_nonneg (m+1) (2*v)) le_rfl
    hK.1 (by norm_num) (weight_nn d _ _) (weight_bound hK d _ _)
    (cell_in _ _) (cell_left _ _)
  rw [min_eq_right (weight_nn _ _ _),mul_zero,mul_sub] at h1
  exact h1

def remainder (d m v : ℕ) := weight d (m+1) v - send (1/4) m (weight d m) v

lemma remainder_level (d m : ℕ) : Level (m+1) (fun v => |remainder d m v|) :=
  level_abs (level_sub (weight_level _ _) (send_level _ (weight_level _ _)))

lemma recurrence_point {K : ℝ} (hK : Uniform K) (d m v : ℕ)
    {f : ℝ → ℝ} {R : ℝ} (hf : Control f m R) :
    |4*observedAt d (m+1) f v - observedAt d (m+1) (leftShift f) (2*v) -
        9*branch (observedAt d m (rightShift f)) v| ≤
      R * (4*|remainder d m v| + |remainder d m (2*v)|) +
        (27*K^2*R) * branch (loss d m) v := by
  have hr := send_step (r := 1/4) (by norm_num) (by norm_num) (weight_level d m) v
  have he : 4*observedAt d (m+1) f v =
      (4*remainder d m v - remainder d m (2*v)) * f (log (rho (m+1) v)) +
      (weight d (m+1) (2*v) + 9*branch (weight d m) v) * f (log (rho (m+1) v)) := by
    unfold observedAt remainder
    linarith [congrArg (fun z => z * f (log (rho (m+1) v))) hr]
  rw [he,add_sub_assoc,add_sub_assoc]
  apply (abs_add_le _ _).trans
  apply add_le_add _ (merged hK d m v hf)
  rw [abs_mul,mul_comm]
  apply mul_le_mul (hf.size _ (cell_in m v)) _ (abs_nonneg _) hf.nn
  simpa only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)] using
    abs_sub (4*remainder d m v) (remainder d m (2*v))

def budget (K : ℝ) (m : ℕ) := 10*K*tail defectCost m + (9*K^2)*fee m

lemma budget_rapid (hm : Mixing) (hp : PairMoment) (K : ℝ) : Rapid (budget K) :=
  ((cost_rapid hm hp).absoluteTail.mul_left _).add ((fee_rapid hm hp).mul_left _)

theorem probe_step (hm : Mixing) (hp : PairMoment) {K : ℝ} (hK : Uniform K)
    (d m : ℕ) {f : ℝ → ℝ} {R : ℝ} (hf : Control f m R) :
    |4*probe d (m+1) f - probe d (m+1) (leftShift f) - 3*probe d m (rightShift f)| ≤
      R * budget K m := by
  have h := (abs_mean _ _).trans (mean_le (m+1) (fun v => recurrence_point hK d m v hf))
  rw [mean_sub,mean_sub,mean_mul,mean_double (observed_level _ _ _),
    mean_mul,mean_branch (observed_level _ _ _),mean_add,mean_mul,mean_add,mean_mul,
    mean_double (remainder_level _ _),mean_mul,mean_branch (loss_level _ _)] at h
  have hu : rowMean (m+1) (fun i => |remainder d m i|) ≤ 2*K*tail defectCost m :=
    (weight_step hK d m).trans (mul_le_mul_of_nonneg_left
      (below_tail (cost_rapid hm hp) (Nat.le_add_left m d))
      (mul_nonneg (by norm_num) (zero_le_one.trans hK.1)))
  unfold probe
  rw [show 3*rowMean m (observedAt d m (rightShift f)) =
    9*(rowMean m (observedAt d m (rightShift f))/3) by ring]
  apply h.trans
  unfold budget
  have hR := hf.nn
  linarith only [mul_le_mul_of_nonneg_left hu hR,
    mul_le_mul_of_nonneg_left (loss_le d m) (show 0 ≤ K^2*R by positivity)]

end
end Energy.Increment
