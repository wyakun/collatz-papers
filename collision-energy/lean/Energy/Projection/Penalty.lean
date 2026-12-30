module

public import Energy.Projection.Overlap
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section

/-! The ratio of the ordinary density to the tilted density.
Take its u-th moment under the ordinary law. -/

namespace Energy.Overlap
open Real
noncomputable section

def cost (u x z : ℝ) := x * (x/z)^u
def weight (u : ℝ) (n v : ℕ) := cost u (rho n v) (tilt n v)
def growth (u : ℝ) := (2/3:ℝ)^u / (2-(2:ℝ)^u)

lemma cost_nonneg (u : ℝ) {x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) : 0 ≤ cost u x z :=
  mul_nonneg hx (rpow_nonneg (div_nonneg hx hz) u)

lemma cost_eq {u x z : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (he : z = 0 → x = 0) : cost u x z = z*(x/z)^(1+u) := by
  rw [cost,rpow_add_of_nonneg (div_nonneg hx hz) zero_le_one hu.le,rpow_one,← mul_assoc]
  rcases hz.eq_or_lt with h|h
  · rw [he h.symm,zero_div,mul_zero]
  rw [mul_div_cancel₀ _ h.ne']

lemma cost_add {u x y z w : ℝ} (hu : 0 < u)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (hx' : z = 0 → x = 0) (hy' : w = 0 → y = 0) :
    cost u (x+y) (z+w) ≤ cost u x z + cost u y w := by
  rcases hz.eq_or_lt with h|h
  · rw [hx' h.symm,← h,zero_add,zero_add,show cost u 0 0=0 by simp [cost],zero_add]
  rcases hw.eq_or_lt with k|k
  · rw [hy' k.symm,← k,add_zero,add_zero,show cost u 0 0=0 by simp [cost],add_zero]
  have hp := add_pos h k
  have H := (convexOn_rpow (by linarith : 1 ≤ 1+u)).2
    (Set.mem_Ici.mpr (div_nonneg hx hz)) (Set.mem_Ici.mpr (div_nonneg hy hw))
    (div_nonneg hz hp.le) (div_nonneg hw hp.le) (by field_simp)
  simp only [smul_eq_mul] at H
  rw [show z/(z+w)*(x/z)+w/(z+w)*(y/w)=(x+y)/(z+w) by field_simp] at H
  rw [cost_eq hu (add_nonneg hx hy) hp.le (by simp [hp.ne']), cost_eq hu hx hz hx',
    cost_eq hu hy hw hy']
  apply (mul_le_mul_of_nonneg_left H hp.le).trans
  exact le_of_eq (by field_simp)

lemma cost_scale (u : ℝ) {x z c : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    cost u (c*x) (c^2*z) = (c*(1/c)^u) * cost u x z := by
  rw [cost,cost,show c*x/(c^2*z)=(1/c)*(x/z) by field_simp,
    mul_rpow (by positivity) (div_nonneg hx hz)]
  ring

lemma rho_of_tilt_zero {n v : ℕ} (h : tilt n v = 0) : rho n v = 0 := by
  have h1 := tilt_domination n v
  rw [h,mul_zero,densitySq] at h1
  exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))

lemma weight_level (u : ℝ) (n : ℕ) : Level n (weight u n) := by
  intro v
  rw [weight,weight,rho_periodic,tilt_level]

lemma weight_step {u : ℝ} (hu : 0 < u) (n v : ℕ) :
    weight u (n+1) v ≤ 1/2*2^u*weight u (n+1) (2*v) +
      3/2*(2/3)^u*branch (weight u n) v := by
  have hx := rho_nonneg (n+1) (2*v)
  have hz := tilt_nonneg (n+1) (2*v)
  have hy : 0 ≤ branch (rho n) v := by
    unfold branch
    split
    · exact rho_nonneg _ _
    exact le_rfl
  have hw : 0 ≤ branch (tilt n) v := by
    unfold branch
    split
    · exact tilt_nonneg _ _
    exact le_rfl
  have he : branch (tilt n) v = 0 → branch (rho n) v = 0 := by
    unfold branch
    split
    · exact fun h => rho_of_tilt_zero h
    simp
  rw [weight,rho_step n v,tilt_step n v,
    show (3:ℝ)*(1-1/2)=3/2 by norm_num,show (3:ℝ)*(1-1/4)=(3/2)^2 by norm_num,
    show (1/4:ℝ)=(1/2)^2 by norm_num]
  apply (cost_add hu (by positivity) (by positivity) (by positivity) (by positivity)
    (by simp only [mul_eq_zero]; intro h; right; apply rho_of_tilt_zero; exact h.resolve_left (by norm_num))
    (by simp only [mul_eq_zero]; intro h; right; exact he (h.resolve_left (by norm_num)))).trans
  rw [cost_scale u (by norm_num) hx hz,cost_scale u (by norm_num) hy hw,
    show 1/(1/2:ℝ)=2 by norm_num,show 1/(3/2:ℝ)=2/3 by norm_num]
  have hb : cost u (branch (rho n) v) (branch (tilt n) v) = branch (weight u n) v := by
    unfold branch
    split
    · rfl
    simp [cost]
  rw [hb]
  exact le_rfl

lemma growth_pos {u : ℝ} (hu : u < 1) : 0 < growth u := by
  have h : (2:ℝ)^u < 2 := by
    simpa using rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) hu
  exact div_pos (by positivity) (sub_pos.mpr h)

theorem weight_mean {u : ℝ} (hu : 0 < u) (ht : u < 1) (n : ℕ) :
    rowMean n (weight u n) ≤ growth u ^ n := by
  have h : (2:ℝ)^u < 2 := by
    simpa using rpow_lt_rpow_of_exponent_lt (show (1:ℝ)<2 by norm_num) ht
  induction n with
  | zero => simp [rowMean,weight,cost,tilt_zero]
  | succ n ih =>
    have he := mean_le (n+1) (weight_step hu n)
    rw [mean_add,mean_mul,mean_mul,mean_double (weight_level _ _),
      mean_branch (weight_level _ _)] at he
    rw [pow_succ',growth,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr h)]
    unfold growth at ih
    linarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ (2/3:ℝ)^u by positivity)]

end
end Energy.Overlap

/-! Only the new, off-diagonal contribution has to be clipped at each step. -/

namespace Energy.Overlap
noncomputable section
open Real

lemma off_cap {j x z H R u δ : ℝ} (hj : 0 ≤ j) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hjx : j ≤ x^2) (hzx : z = 0 → x = 0) (hH : 0 < H) (hR : 1 ≤ R)
    (hu : 0 < u) (ht : u < 1) (hd : 0 < δ) :
    j - min j (H*z) ≤ (R^2/H^u)*cost u x z + (1/R^δ)*j^(1+δ) := by
  have hR0 := zero_lt_one.trans_le hR
  have h1 : 0 ≤ R^2/H^u*cost u x z :=
    mul_nonneg (by positivity) (cost_nonneg u hx hz)
  have h2 : 0 ≤ 1/R^δ*j^(1+δ) := by positivity
  by_cases h : R ≤ j
  · apply le_add_of_nonneg_of_le h1
    exact (sub_le_self _ (le_min hj (by positivity))).trans (power_cut hj hR hd h)
  apply le_add_of_le_of_nonneg _ h2
  rcases le_total j (H*z) with h3|h3
  · rwa [min_eq_left h3,sub_self]
  rw [min_eq_right h3]
  rcases hz.eq_or_lt with he | he
  · rw [hzx he.symm] at hjx
    nlinarith
  have h4 : j ≤ R*x := by
    rcases le_total x 1 with h4|h4
    · nlinarith
    exact (not_le.mp h).le.trans (le_mul_of_one_le_right hR0.le h4)
  have h5 : H ≤ R*(x/z) := by
    rw [← mul_div_assoc,le_div_iff₀ he]
    exact h3.trans h4
  have h6 : H^u ≤ R*(x/z)^u := by
    apply (rpow_le_rpow hH.le h5 hu.le).trans
    rw [mul_rpow hR0.le (by positivity)]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le hR ht.le) (by positivity)
  apply (sub_le_self _ (mul_nonneg hH.le hz)).trans
  rw [cost,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul h4 h6 (by positivity) (by positivity)).trans (le_of_eq (by ring))

def loss (H : ℝ) (n v : ℕ) := off n v - min (off n v) (H*tilt (n+1) v)

lemma loss_mean {H R u δ B : ℝ} (hH : 0 < H) (hR : 1 ≤ R) (hu : 0 < u)
    (ht : u < 1) (hd : 0 < δ) (n : ℕ)
    (hb : rowMean (n+1) (fun v => off n v ^ (1+δ)) ≤ B) :
    rowMean (n+1) (loss H n) ≤ R^2/H^u * growth u ^ (n+1) + 1/R^δ * B := by
  have h (v : ℕ) : off n v ≤ rho (n+1) v ^ 2 :=
    sub_le_self _ (send_nonneg (by norm_num) (by norm_num) _ (fun _ => sq_nonneg _) v)
  apply (mean_le _ (fun v => off_cap (off_nonneg n v) (rho_nonneg (n+1) v)
    (tilt_nonneg (n+1) v) (h v) rho_of_tilt_zero hH hR hu ht hd)).trans
  rw [mean_add,mean_mul,mean_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (weight_mean hu ht _) (by positivity))
    (mul_le_mul_of_nonneg_left hb (by have := zero_lt_one.trans_le hR; positivity))

lemma loss_step (A H : ℝ) (n : ℕ) :
    collision (n+1) - overlap (A+H) (n+1) ≤
      collision n - overlap A n + rowMean (n+1) (loss H n) := by
  have h (v : ℕ) : send (1/4) n (meetRow A n) v + (off n v - loss H n v) ≤
      meetRow (A+H) (n+1) v := by
    rw [loss,sub_sub_cancel]
    apply le_min
    · have hx := send_mono (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) n
        (fun i => min_le_left (densitySq n i) (A*tilt n i)) v
      change send (1/4) n (meetRow A n) v ≤ _ at hx
      linarith [min_le_left (off n v) (H * tilt (n+1) v),show
        off n v = densitySq (n+1) v - send (1/4) n (densitySq n) v from rfl]
    rw [add_mul]
    refine add_le_add ?_ (min_le_right _ _)
    apply (send_mono (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) n
      (fun i => min_le_right (densitySq n i) (A*tilt n i)) v).trans
    rw [send_mul,tilt_succ]
  have he := mean_le (n+1) h
  rw [mean_add,mean_sub,mean_send (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)
    (meet_level A n),off_mean,increment] at he
  unfold overlap
  linarith

theorem total_loss {H E : ℝ} (n : ℕ)
    (he : ∀ i < n, rowMean (i+1) (loss H i) ≤ E) :
    collision n - overlap (1+n*H) n ≤ n*E := by
  induction n with
  | zero => simp [overlap,rowMean,meetRow,densitySq,tilt_zero]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,add_mul,one_mul]
    exact (loss_step _ _ _).trans (add_le_add
      (ih (fun i hi => he i (by omega))) (he n n.lt_succ_self))

end
end Energy.Overlap
