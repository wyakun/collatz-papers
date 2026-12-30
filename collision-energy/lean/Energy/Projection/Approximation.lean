module

public import Energy.Projection.Deficit
public import Energy.Projection.Overlap

@[expose] public section

/-! Replacing a fixed initial segment of the projected squares by
nonnegative rows with controlled density relative to the tilted law. -/

namespace Energy
noncomputable section

theorem coarse_tilt {m n : ℕ} (h : m ≤ n) : coarse n m (tilt n) = tilt m := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm m k, ← walk_tilt k m, walk_project m (tilt_level k), tilt_mean]
  simp

lemma wave_domination (l v : ℕ) :
    wave (l+1) v ≤ (256:ℝ)^(l+2) * tilt (l+1+1) v := by
  by_cases h : v%3 = 0
  · rw [wave,rowDiff,rho_zero_nonunit _ h,rho_zero_nonunit _ h,sub_zero,zero_pow (by decide)]
    exact mul_nonneg (by positivity) (tilt_nonneg _ _)
  have hx := (diff_bound (l+1) v).trans
    (mul_le_mul_of_nonneg_left (rho_le _ _) (by norm_num))
  apply le_trans _ (mul_le_mul_of_nonneg_left (tilt_floor (l+1+1) h) (by positivity))
  change rowDiff (l+1) v ^ 2 ≤ (256:ℝ)^(l+2)*(9/256)^(l+2)
  rw [← mul_pow, show (256:ℝ)*(9/256)=3^2 by norm_num,pow_right_comm,← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hx.trans (by
    rw [pow_succ _ (l+1)]
    linarith [show (0:ℝ) ≤ 3^(l+1) by positivity])) _

lemma short_step (hm : Mixing) (hp : PairMoment) {m l : ℕ} (hl : l+1 ≤ m) (j : ℕ) :
    ∃ f : Row, (∀ v, 0 ≤ f v) ∧ (∀ v, f v ≤ (256:ℝ)^(l+2)*tilt m v) ∧
      gap m (coarse (j+m+1) m (wave (j+m))) f ≤ transportError (l+1) := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (hl.trans (Nat.le_add_left m j))
  let g := walk (1/4) (l+1+1) k (wave (l+1))
  refine ⟨coarse (j+m+1) m g,fun v => coarse_nonneg _ _
    (walk_nonneg (by norm_num) (by norm_num) _ _ (fun _ => sq_nonneg _)) _,?_,?_⟩
  · have h (v : ℕ) : g v ≤ (256:ℝ)^(l+2)*tilt (j+m+1) v := by
      apply (walk_mono (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (l+1+1) k
        (wave_domination l) v).trans
      rw [walk_mul,walk_tilt,show l+1+1+k=j+m+1 by omega]
    intro v
    apply (coarse_order _ _ h v).trans
    rw [coarse_mul,coarse_tilt (show m ≤ j+m+1 by omega)]
  apply (gap_coarse _ _ _ _).trans
  rw [show j+m+1=l+1+1+k by omega,hk]
  exact transport hm hp _ _

theorem short_row (hm : Mixing) (hp : PairMoment) {m l : ℕ} (hl : l+1 ≤ m) (d : ℕ) :
    ∃ f : Row, (∀ v, 0 ≤ f v) ∧ (∀ v, f v ≤ (d:ℝ)*256^(l+2)*tilt m v) ∧
      gap m (observed m d) (fun v => densitySq m v + f v) ≤ (d:ℝ)*transportError (l+1) := by
  induction d with
  | zero =>
    refine ⟨fun _ => 0,fun _ => le_rfl,fun _ => by simp,?_⟩
    simp [observed_zero,gap]
  | succ d ih =>
    obtain ⟨f,hf,hb,hd⟩ := ih
    obtain ⟨g,hg,hc,he⟩ := short_step hm hp hl d
    refine ⟨fun v => f v+g v,fun v => add_nonneg (hf v) (hg v),fun v => ?_,?_⟩
    · rw [Nat.cast_succ,add_mul,one_mul,add_mul]
      exact add_le_add (hb v) (hc v)
    rw [Nat.cast_succ,add_mul,one_mul]
    apply le_trans _ (add_le_add hd he)
    rw [gap,gap,gap,← mean_add]
    apply mean_le
    intro v
    dsimp only
    have h := observed_step m d v
    rw [localChange,sub_add_cancel] at h
    convert abs_add_le (observed m d v-(densitySq m v+f v))
      (coarse (d+m+1) m (wave (d+m)) v-g v) using 2
    linarith

end
end Energy

/-! A small perturbation relative to the comparison density can change
the positive part appreciably only where the two densities overlap. -/

namespace Energy
noncomputable section

lemma centered_pos (m : ℕ) (f : Row) :
    centered m f = rowMean m (fun i => max (f i - rowMean m f * tilt m i) 0) := by
  have he (x : ℝ) : max x 0 = (1/2)*(|x|+x) := by
    rcases le_total x 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h]; ring
    rw [max_eq_left h,abs_of_nonneg h]; ring
  simp only [he,centered,gap]
  rw [mean_mul,mean_add,mean_sub,mean_mul,tilt_mean]
  ring

lemma perturb_point {x z c b y r : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hc : 0 < c) (hb : 0 ≤ b) (hs : 2*b ≤ c)
    (hy : 0 ≤ y) (hu : y ≤ b*z) (hr : 0 ≤ r) (hl : r ≤ b) :
    |max (x+y-(c+r)*z) 0 - max (x-c*z) 0| ≤ (2*b/c) * min x (c*z) := by
  rcases le_total (c*z) (2*x) with h|h
  · have he : b*z ≤ 2*b/c * min x (c*z) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hc]
      have hh : c*z ≤ 2*min x (c*z) := by
        rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
        exact le_min h (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left hh hb]
    apply le_trans _ he
    rw [abs_le]
    have h1 := mul_nonneg hr hz
    have h2 := mul_le_mul_of_nonneg_right hl hz
    constructor
    · have hlo : max (x-c*z) 0 ≤ b*z + max (x+y-(c+r)*z) 0 := by
        apply max_le
        · linarith [le_max_left (x+y-(c+r)*z) 0]
        exact add_nonneg (by positivity) (le_max_right _ _)
      linarith
    rw [sub_le_iff_le_add]
    apply max_le
    · linarith [le_max_left (x-c*z) 0]
    exact add_nonneg (by positivity) (le_max_right _ _)
  rw [max_eq_right (show x+y-(c+r)*z ≤ 0 by
    nlinarith [mul_le_mul_of_nonneg_right hs hz,mul_nonneg hr hz]),
    max_eq_right (show x-c*z ≤ 0 by linarith),sub_zero,abs_zero]
  exact mul_nonneg (by positivity) (le_min hx (mul_nonneg hc.le hz))

theorem perturb_centered {m : ℕ} {b : ℝ} {f : Row} (hb : 0 ≤ b)
    (hs : 2*b ≤ collision m) (hy : ∀ v, 0 ≤ f v) (hu : ∀ v, f v ≤ b*tilt m v) :
    |centered m (fun v => densitySq m v + f v) - centered m (densitySq m)| ≤
      (2*b/collision m)*shared m := by
  have hr := mean_le m hu
  rw [mean_mul,tilt_mean,mul_one] at hr
  rw [centered_pos,centered_pos,mean_add,← mean_sub,shared,← mean_mul]
  apply (abs_mean _ _).trans
  exact mean_le m fun v => perturb_point (sq_nonneg _) (tilt_nonneg m v)
    (zero_lt_one.trans_le (collision_one_le m)) hb hs (hy v) (hu v) (mean_nonneg m hy) hr

def allowance (l : ℕ) : ℝ := l * 256^(l+2)

lemma shared_nonneg (m : ℕ) : 0 ≤ shared m :=
  overlap_nonneg (zero_le_one.trans (collision_one_le m)) m

theorem short_error (hm : Mixing) (hp : PairMoment) {m l d : ℕ}
    (hl : l+1 ≤ m) (hd : d ≤ l) (hc : 2*allowance l ≤ collision m) :
    |centered m (observed m d) - centered m (densitySq m)| ≤
      (l:ℝ)*transportError (l+1) + (2*allowance l/collision m)*shared m := by
  obtain ⟨f,hf,hg,he⟩ := short_row hm hp hl d
  have hd' : (d:ℝ) ≤ l := by exact_mod_cast hd
  have ht : 0 ≤ transportError (l+1) := tail_nonneg _ _
  apply (abs_sub_le _ (centered m (fun v => densitySq m v + f v)) _).trans
  apply add_le_add ((centered_bound m _ _).trans (he.trans (mul_le_mul_of_nonneg_right hd' ht)))
  apply perturb_centered (by unfold allowance; positivity) hc hf
  intro v
  exact (hg v).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd'
    (by positivity)) (tilt_nonneg _ _))

theorem finite_error (hm : Mixing) (hp : PairMoment) {m l : ℕ}
    (hl : l+1 ≤ m) (hc : 2*allowance l ≤ collision m) (d : ℕ) :
    |collision (d+m)*totalVariation m d - (collision m - shared m)| ≤
      2*tail projectionError l + (l:ℝ)*transportError (l+1) +
        (2*allowance l/collision m)*shared m := by
  rw [← centered_density,add_assoc]
  apply (abs_sub_le _ (centered m (observed m (min d l))) _).trans
  apply add_le_add _ (short_error hm hp hl (min_le_right d l) hc)
  rcases le_total d l with h|h
  · rw [min_eq_left h,variation_mass,sub_self,abs_zero]
    exact mul_nonneg (by norm_num) (tail_nonneg _ _)
  rw [min_eq_right h,← variation_mass,two_mul]
  apply (abs_sub_le _ (profile m) _).trans
  rw [abs_sub_comm (profile m)]
  apply add_le_add ((profile_estimate hm hp _ _).trans _) (profile_estimate hm hp _ _)
  induction d,h using Nat.le_induction with
  | base => exact le_rfl
  | succ d hd ih =>
    linarith [(projection_rapid hm hp).tail_split d, abs_nonneg (projectionError d)]

end
end Energy
