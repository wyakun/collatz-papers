module

public import Energy.Projection.Overlap
public import Mathlib.Analysis.MeanInequalitiesPow

@[expose] public section

/-! A fractional moment bound that retains the ordinary
density on all the observed digits. -/

namespace Energy.Overlap
open Real
noncomputable section

def a (s : ℝ) := (1/4:ℝ)^s
def b (s : ℝ) := (9/4:ℝ)^s
def rate (s : ℝ) := b s / (3*(1-a s))
def tilted (s : ℝ) (n v : ℕ) := tilt n v ^ s
def ordinary (s : ℝ) (n v : ℕ) := rho n v ^ (2*s)

variable {s : ℝ}
lemma a_pos (s : ℝ) : 0 < a s := by unfold a; positivity
lemma a_lt (hs : 0 < s) : a s < 1 := rpow_lt_one (by norm_num) (by norm_num) hs
lemma b_pos (s : ℝ) : 0 < b s := by unfold b; positivity
lemma rate_pos (hs : 0 < s) : 0 < rate s :=
  div_pos (b_pos _) (mul_pos (by norm_num) (sub_pos.mpr (a_lt hs)))

lemma rate_eq (hs : 0 < s) : 3*(1-a s)*rate s = b s :=
  mul_div_cancel₀ _ (by have := a_lt hs; positivity)

lemma rate_formula (hs : 0 < s) : rate s = 3^(2*s-1)/((4:ℝ)^s-1) := by
  have hu : 1 < (4:ℝ)^s := one_lt_rpow (by norm_num) hs
  rw [rate,a,b,div_rpow (by norm_num) (by norm_num),
    div_rpow (by norm_num) (by norm_num),one_rpow,rpow_sub_one (by norm_num),
    rpow_mul (by norm_num),show (3:ℝ)^(2:ℝ)=9 by norm_num]
  have h4 : 0 < (4:ℝ)^s-1 := sub_pos.mpr hu
  have hd : 0 < 1-1/(4:ℝ)^s := sub_pos.mpr ((div_lt_one (by positivity)).mpr hu)
  field_simp

lemma tilted_level (s : ℝ) (n : ℕ) : Level n (tilted s n) :=
  fun v => congrArg (fun x => x^s) (tilt_level n v)
lemma ordinary_level (s : ℝ) (n : ℕ) : Level n (ordinary s n) :=
  fun v => congrArg (fun x => x^(2*s)) (rho_periodic n v)

lemma tilt_step_le (hs : 0 < s) (hu : s ≤ 1) (n v : ℕ) :
    tilted s (n+1) v ≤ a s * tilted s (n+1) (2*v) + b s * branch (tilted s n) v := by
  have hx := tilt_nonneg (n+1) (2*v)
  have hy : 0 ≤ branch (tilt n) v := by
    unfold branch
    split
    · exact tilt_nonneg _ _
    exact le_rfl
  have he : branch (tilt n) v ^ s = branch (tilted s n) v := by
    unfold branch
    split
    · rfl
    exact zero_rpow hs.ne'
  rw [tilted,tilt_step n v,show (3:ℝ)*(1-1/4)=9/4 by norm_num]
  apply (rpow_add_le_add_rpow (by positivity) (by positivity) hs.le hu).trans
  rw [mul_rpow (by norm_num) hx,mul_rpow (by norm_num) hy,he]
  exact le_rfl

lemma ordinary_step_ge (hs : 1/2 ≤ s) (n v : ℕ) :
    a s * ordinary s (n+1) (2*v) + b s * branch (ordinary s n) v ≤
      ordinary s (n+1) v := by
  have hx := rho_nonneg (n+1) (2*v)
  have hy : 0 ≤ branch (rho n) v := by
    unfold branch
    split
    · exact rho_nonneg _ _
    exact le_rfl
  have he : branch (ordinary s n) v = branch (rho n) v ^ (2*s) := by
    unfold branch
    split
    · rfl
    exact (zero_rpow (by linarith : 2*s ≠ 0)).symm
  have ha : (1/2:ℝ)^(2*s) = a s := by
    rw [rpow_mul (by norm_num), rpow_two, show (1/2:ℝ)^2=1/4 by norm_num]; rfl
  have hb : (3/2:ℝ)^(2*s) = b s := by
    rw [rpow_mul (by norm_num), rpow_two, show (3/2:ℝ)^2=9/4 by norm_num]; rfl
  rw [he,ordinary,ordinary,rho_step n v,show (3:ℝ)*(1-1/2)=3/2 by norm_num]
  apply le_trans _ (add_rpow_le_rpow_add (by positivity) (by positivity) (by linarith))
  rw [mul_rpow (by norm_num) hx,mul_rpow (by norm_num) hy,ha,hb]

lemma tilted_envelope (hs : 0 < s) (hu : s ≤ 1) (n v : ℕ) :
    tilted s (n+1) v ≤ rate s * send (a s) n (tilted s n) v := by
  have hL : Level (n+1) (fun x => rate s * send (a s) n (tilted s n) x) :=
    fun x => congrArg (rate s * ·) (send_level _ (tilted_level s n) x)
  apply doubling_compare (a_pos s).le (a_lt hs) (tilted_level _ _) hL _ v
  intro x
  rw [send_step (a_pos s).le (a_lt hs) (tilted_level s n) x]
  linarith [tilt_step_le hs hu n x,congrArg (· * branch (tilted s n) x) (rate_eq hs)]

lemma ordinary_envelope (hs : 1/2 ≤ s) (n v : ℕ) :
    rate s * send (a s) n (ordinary s n) v ≤ ordinary s (n+1) v := by
  have hp : 0 < s := by linarith
  have hL : Level (n+1) (fun x => rate s * send (a s) n (ordinary s n) x) :=
    fun x => congrArg (rate s * ·) (send_level _ (ordinary_level s n) x)
  apply doubling_compare (a_pos s).le (a_lt hp) hL (ordinary_level _ _) _ v
  intro x
  rw [send_step (a_pos s).le (a_lt hp) (ordinary_level s n) x]
  linarith [ordinary_step_ge hs n x,congrArg (· * branch (ordinary s n) x) (rate_eq hp)]

theorem tilted_mean (hs : 0 < s) (hu : s ≤ 1) (n : ℕ) :
    rowMean n (tilted s n) ≤ rate s ^ n := by
  induction n with
  | zero => simp [rowMean,tilted,tilt_zero]
  | succ n ih =>
    apply (mean_le (n+1) (tilted_envelope hs hu n)).trans
    rw [mean_mul,mean_send (a_pos s).le (a_lt hs) (tilted_level _ _),pow_succ']
    exact mul_le_mul_of_nonneg_left ih (rate_pos hs).le

theorem tilted_coarse (hs : 1/2 ≤ s) (hu : s ≤ 1) (t l v : ℕ) :
    coarse (t+l) l (tilted s (t+l)) v ≤ (rate s)^t * ordinary s l v := by
  have hp : 0 < s := by linarith
  have hb := rate_pos hp
  induction l generalizing v with
  | zero => simpa [ordinary] using tilted_mean hp hu t
  | succ l ih =>
    rw [← Nat.add_assoc]
    apply (coarse_order _ _ (tilted_envelope hp hu _) v).trans
    rw [coarse_mul,coarse_send (a_pos s).le (a_lt hp) (Nat.le_add_left l t) (tilted_level _ _)]
    apply (mul_le_mul_of_nonneg_left (send_mono (a_pos s).le (a_lt hp) l ih v) hb.le).trans
    rw [send_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ordinary_envelope hs l v) (by positivity)

end
end Energy.Overlap

namespace Energy.Overlap
noncomputable section
open Real

lemma split_power {s x y z : ℝ} (hs : 1/2 ≤ s) (hu : s ≤ 1)
    (hy : 0 ≤ y) (hz : 0 ≤ z) :
    min (x^2) z ≤ (x-y)^2 + 2*((y^2)^(1-s)*z^s) := by
  have hp : 0 ≤ s := by linarith
  have ht := sub_nonneg.mpr hu
  rcases le_total z (y^2) with h|h
  · apply (min_le_right _ _).trans
    have e : z^(1-s)*z^s=z := by
      rw [← rpow_add_of_nonneg hz ht hp,sub_add_cancel,rpow_one]
    have he := mul_le_mul_of_nonneg_right (rpow_le_rpow hz h ht) (rpow_nonneg hz s)
    linarith [sq_nonneg (x-y)]
  have ha : 0 ≤ s - 1/2 := by linarith
  have h1 : (y^2)^(1-s)*(y^2)^(s-1/2) = y := by
    rw [← rpow_add_of_nonneg (sq_nonneg _) ht ha,
      show 1-s+(s-1/2)=(1:ℝ)/2 by ring, ← sqrt_eq_rpow,sqrt_sq hy]
  have h2 : z^(s-1/2)*√z = z^s := by
    rw [sqrt_eq_rpow,← rpow_add_of_nonneg hz ha (by norm_num),sub_add_cancel]
  have h3 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (rpow_le_rpow (sq_nonneg _) h ha)
      (rpow_nonneg (sq_nonneg y) (1-s))) (sqrt_nonneg z)
  rw [h1,mul_assoc,h2] at h3
  have he := split_point (x:=x) hy (sqrt_nonneg z)
  rw [sq_sqrt hz] at he
  linarith

theorem fractional_bound {s H : ℝ} (hs : 1/2 ≤ s) (hu : s ≤ 1) (hH : 0 ≤ H)
    (t l : ℕ) :
    overlap H (t+l) ≤ collision (t+l) - collision l + 2*H^s * (rate s)^t * collision l := by
  let f : Row := fun v => (rho l v ^ 2)^(1-s)
  have hf : Level l f := fun v => by simp only [f,rho_periodic l v]
  have hn (v : ℕ) : 0 ≤ f v := rpow_nonneg (sq_nonneg _) _
  have e (v : ℕ) : meetRow H (t+l) v ≤ (rho (t+l) v-rho l v)^2 +
      (2*H^s)*(f v*tilted s (t+l) v) := by
    apply (split_power (x:=rho (t+l) v) hs hu (rho_nonneg l v)
      (mul_nonneg hH (tilt_nonneg (t+l) v))).trans
    rw [mul_rpow hH (tilt_nonneg _ _),tilted]
    unfold f
    exact le_of_eq (by ring)
  apply (mean_le _ e).trans
  rw [mean_add,mean_mul,collision_difference (Nat.le_add_left l t),coarse_test _ hf,mul_assoc
    (2*H^s)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [collision,← mean_mul]
  apply mean_le
  intro v
  apply (mul_le_mul_of_nonneg_left (tilted_coarse hs hu t l v) (hn v)).trans
  rw [mul_left_comm]
  have hx : f v*ordinary s l v = rho l v^2 := by
    have hp : 0 < s := by linarith
    unfold f ordinary
    rw [rpow_mul (rho_nonneg _ _) 2, rpow_two,
      ← rpow_add_of_nonneg (sq_nonneg _) (sub_nonneg.mpr hu) hp.le,sub_add_cancel,rpow_one]
  rw [hx]

end
end Energy.Overlap
