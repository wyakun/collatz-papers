module

public import Energy.Moment.Shells
public import Energy.Squares
public import Energy.Inputs
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-! Mixing controls the square root of the mixed product without
any higher moment. -/

namespace Energy.Binary
noncomputable section
open Real

def bridge (n x : ℕ) : ℝ := √(pair n x)
def bridgeCost (n : ℕ) := rowMean (n+1) (fun x => |bridge (n+1) x - bridge n x|)

lemma sqrt_diff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |√x-√y| ≤ √|x-y| := by
  apply le_sqrt_of_sq_le
  rw [sq_abs]
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith [sq_sqrt hx,sq_sqrt hy,mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt h) (sqrt_nonneg x)]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  nlinarith [sq_sqrt hx,sq_sqrt hy,mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt h) (sqrt_nonneg y)]

lemma half_step (n x : ℕ) :
    |bridge (n+1) x - bridge n x| ≤
      √|rowDiff n x| * √(rho (n+1) (3*x+1)) +
      √(rho (n+1) x) * √|rowDiff (n+1) (3*x+1)| := by
  rw [bridge,bridge,pair,pair,Real.sqrt_mul (rho_nonneg _ _),Real.sqrt_mul (rho_nonneg _ _)]
  have he := abs_sub_le (√(rho (n+2) (3*x+1))*√(rho (n+1) x))
    (√(rho (n+1) (3*x+1))*√(rho (n+1) x)) (√(rho (n+1) (3*x+1))*√(rho n x))
  rw [← sub_mul,← mul_sub,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _),
    abs_of_nonneg (sqrt_nonneg _)] at he
  rw [mul_comm (√(rho (n+1) x)), mul_comm (√(rho n x))]
  apply he.trans
  rw [add_comm,mul_comm (√(rho (n+1) (3*x+1))),mul_comm _ (√(rho (n+1) x))]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (sqrt_diff (rho_nonneg _ _) (rho_nonneg _ _)) (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left (sqrt_diff (rho_nonneg _ _) (rho_nonneg _ _)) (sqrt_nonneg _))

theorem half_mean (n : ℕ) :
    bridgeCost n ≤ √(3*oscill n) + √(3*oscill (n+1)) := by
  apply (mean_le _ (half_step n)).trans
  rw [mean_add]
  apply add_le_add
  · apply (mean_roots _ (fun x => abs_nonneg (rowDiff n x))
      (fun x => rho_nonneg (n+1) (3*x+1))).trans
    have he := mean_odd (rho (n+1)) n (rho_nonneg _)
    rw [mean_rho,mul_one] at he
    have hl : Level n (fun x => rho (n+1) (3*x+1)) := by
      intro x
      dsimp only
      rw [mul_add, ← pow_succ',add_right_comm,rho_periodic]
    rw [rowMean_stable n.le_succ hl]
    exact sqrt_le_sqrt ((mul_le_mul_of_nonneg_left he (oscill_nonneg n)).trans_eq (mul_comm _ _))
  apply (mean_roots _ (rho_nonneg (n+1))
    (fun x => abs_nonneg (rowDiff (n+1) (3*x+1)))).trans
  rw [mean_rho,one_mul]
  exact sqrt_le_sqrt (mean_odd (fun x => |rowDiff (n+1) x|) _ fun _ => abs_nonneg _)

lemma rapid_half (hm : Mixing) : Rapid (fun n => √(3*oscill n)) := by
  intro k
  obtain ⟨C,hC,h⟩ := hm (k*2)
  refine ⟨√(3*C),sqrt_nonneg _,fun n => ?_⟩
  rw [abs_of_nonneg (sqrt_nonneg _)]
  apply le_sqrt_of_sq_le
  rw [mul_pow,sq_sqrt (mul_nonneg (by norm_num) (oscill_nonneg n)),← pow_mul]
  have he := h n
  rw [abs_of_nonneg (oscill_nonneg n)] at he
  linarith

theorem bridge_rapid (hm : Mixing) : Rapid bridgeCost := by
  apply ((rapid_half hm).add ((rapid_half hm).shift 1)).of_le
  intro n
  rw [abs_of_nonneg (show 0 ≤ bridgeCost n from mean_nonneg _ fun _ => abs_nonneg _),
    abs_of_nonneg (by positivity : 0 ≤ √(3*oscill n) + √(3*oscill (n+1)))]
  exact half_mean n

end
end Energy.Binary

/-! Real powers between 1 and 3. The low part needs only a cubic
difference, and the high part uses the spare moment. -/

namespace Energy.Binary
noncomputable section
open Real

lemma cubic {x y : ℝ} (hy : 0 ≤ y) (h : y ≤ x) :
    x^3-y^3 ≤ 3*x^2*(x-y) := by
  have he : 0 ≤ (x-y)^2 * (2*x+y) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

lemma low_power {p x y R : ℝ} (hp : 1 ≤ p) (hu : p ≤ 3)
    (hy : 0 ≤ y) (h : y < x) (hR : 1 ≤ R) (he : x ≤ R) :
    x^p-y^p ≤ 3*R^2*(x-y) := by
  have hx := hy.trans_lt h
  have h0 : 0 ≤ p := by linarith
  have ht : 0 ≤ 3-p := by linarith
  have h1 := mul_le_mul_of_nonneg_left (rpow_le_rpow hy h.le ht) (rpow_nonneg hy p)
  rw [← rpow_add_of_nonneg hy h0 ht,add_sub_cancel, rpow_ofNat] at h1
  have h2 : x^(p-1) ≤ R^2 := by
    apply (rpow_le_rpow hx.le he (by linarith : 0 ≤ p-1)).trans
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_le hR (by push_cast; linarith)
  have h3 := mul_le_mul_of_nonneg_right h2 (rpow_nonneg hx.le (3-p))
  rw [← rpow_add hx,show p-1+(3-p) = 2 by ring,rpow_two] at h3
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hx (3-p))
  rw [sub_mul,← rpow_add hx,add_sub_cancel,rpow_ofNat]
  linarith [mul_le_mul_of_nonneg_right h3 (sub_nonneg.mpr h.le),cubic hy h.le]

lemma power_perturb {p u x y R : ℝ} (hp : 1 ≤ p) (hu : p ≤ 3) (hgap : p < u)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hR : 1 ≤ R) :
    |x^p-y^p| ≤ 3*R^2*|x-y| + (1/R^(u-p))*(x^u+y^u) := by
  have hr := zero_lt_one.trans_le hR
  have aux (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      a^p-b^p ≤ 3*R^2*|a-b| + (1/R^(u-p))*(a^u+b^u) := by
    rcases le_or_gt a b with h|h
    · exact (sub_nonpos.mpr (rpow_le_rpow ha h (by linarith : 0 ≤ p))).trans (by positivity)
    rw [abs_of_pos (sub_pos.mpr h)]
    rcases le_or_gt a R with he|he
    · exact le_add_of_le_of_nonneg (low_power hp hu hb h hR he) (by positivity)
    apply le_add_of_nonneg_of_le (mul_nonneg (by positivity) (sub_nonneg.mpr h.le))
    apply (sub_le_self _ (rpow_nonneg hb _)).trans
    rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left (rpow_le_rpow hr.le he.le (sub_nonneg.mpr hgap.le))
      (rpow_nonneg ha p)).trans
    rw [← rpow_add (hr.trans he),add_sub_cancel]
    exact le_add_of_nonneg_right (rpow_nonneg hb _)
  rw [abs_le]
  constructor
  · have he := aux y x hy hx
    rw [abs_sub_comm y x,add_comm (y^u)] at he
    linarith
  exact aux x y hx hy

end
end Energy.Binary

/-! Improving the polynomial estimate by taking differences at two
different moment orders. The only input here is adjacent mixing. -/

namespace Energy.Binary
noncomputable section
open Real

def changeCost (a : ℝ) (n : ℕ) :=
  rowMean (n+1) (fun x => |pair (n+1) x ^ a - pair n x ^ a|)

lemma change_nn (a : ℝ) (n : ℕ) : 0 ≤ changeCost a n :=
  mean_nonneg _ fun _ => abs_nonneg _

lemma bridge_power (a : ℝ) (n x : ℕ) : bridge n x ^ (2*a) = pair n x ^ a := by
  rw [Real.rpow_mul (by unfold bridge; positivity),rpow_two,bridge,sq_sqrt (pair_nonneg n x)]

lemma change_estimate {a p R : ℝ} (ha : 1 ≤ a) (hu : 2*a ≤ 3) (hp : a < 1+p)
    (hR : 1 ≤ R) (n : ℕ) : changeCost a n ≤ 3*R^2*bridgeCost n +
      (1/R^(2*(1+p)-2*a)) * (higher p (n+1) + higher p n) := by
  have he (x : ℕ) := power_perturb (by linarith : 1 ≤ 2*a) hu
    (by linarith : 2*a < 2*(1+p)) (show 0 ≤ bridge (n+1) x from sqrt_nonneg _)
    (show 0 ≤ bridge n x from sqrt_nonneg _) hR
  simp only [bridge_power] at he
  have hl : Level n (fun x => pair n x ^ (1+p)) :=
    fun x => congrArg (fun t : ℝ => t^(1+p)) (pair_level n x)
  apply (mean_le (n+1) he).trans_eq
  rw [mean_add,mean_mul,mean_mul,mean_add,rowMean_stable n.le_succ hl]
  rfl

lemma scale_four (n j : ℕ) (hj : j ≤ 2) : scale (n+j) ^ 4 ≤ 81*scale n ^ 4 := by
  have h : scale (n+j) ≤ 3*scale n := by
    have ht : (j:ℝ) ≤ 2 := by exact_mod_cast hj
    simp only [scale,Nat.cast_add]
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  apply (pow_le_pow_left₀ (scale_pos _).le h 4).trans_eq
  ring

theorem change_rapid (hm : Mixing) {p C a : ℝ} (hC : 0 ≤ C)
    (hb : ∀ n, higher p n ≤ C * scale (n+1)^4)
    (ha : 1 ≤ a) (hu : 2*a ≤ 3) (hp : a < 1+p) :
    Rapid (changeCost a) := by
  intro k
  let δ := 2*(1+p)-2*a
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨l,hl⟩ := exists_nat_gt (((k:ℝ)+4)/δ)
  have hδ : (k:ℝ)+4 ≤ l*δ := ((div_lt_iff₀ hd).mp hl).le
  obtain ⟨A,hA,hg⟩ := bridge_rapid hm (k+l*2)
  refine ⟨3*A+162*C,by positivity,fun n => ?_⟩
  have hn := scale_pos n
  have hR : 1 ≤ scale n ^ l := one_le_pow₀ (scale_one _)
  have ht : scale n ^ (k+4) ≤ (scale n ^ l)^δ := by
    rw [← rpow_natCast_mul hn.le, ← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (scale_one n)
    push_cast
    exact hδ
  have hH : higher p (n+1)+higher p n ≤ 162*C*scale n^4 := by
    have h1 := (hb n).trans (mul_le_mul_of_nonneg_left (scale_four n 1 (by decide)) hC)
    have h2 := (hb (n+1)).trans (mul_le_mul_of_nonneg_left (scale_four n 2 (by decide)) hC)
    linarith
  rw [abs_of_nonneg (change_nn a n)]
  apply (mul_le_mul_of_nonneg_right (change_estimate ha hu hp hR n) (by positivity)).trans
  rw [add_mul]
  apply add_le_add
  · have h := hg n
    rw [abs_of_nonneg (show 0 ≤ bridgeCost n from mean_nonneg _ (fun _ => abs_nonneg _)),
      pow_add,pow_mul] at h
    linarith
  change 1/(scale n ^ l)^δ * _ * _ ≤ _
  rw [one_div,inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right hH (by positivity : (0:ℝ) ≤ scale n ^ k)).trans
  have he := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 162*C)
  rw [pow_add] at he
  linarith

end
end Energy.Binary

/-! A uniform higher moment and a quantitative Cauchy bound on
the mixed product at any two finite resolutions. -/

namespace Energy
noncomputable section
open Binary Finset Real

def powerGap (a : ℝ) (n m : ℕ) := rowMean m
  (fun x => |pair m x ^ a - pair n x ^ a|)

lemma pair_power_level (a : ℝ) (n : ℕ) : Level n (fun x => pair n x ^ a) :=
  fun x => congrArg (fun t : ℝ => t^a) (pair_level n x)

lemma telescope_change {a : ℝ} (h : Rapid (changeCost a)) (n m : ℕ) (hm : n ≤ m) :
    powerGap a n m ≤ tail (changeCost a) n := by
  have he (k : ℕ) (hk : k ≤ m) :
      powerGap a k m ≤ tail (changeCost a) k := by
    induction hk using Nat.decreasingInduction with
    | self =>
      simp only [powerGap,sub_self,abs_zero,mean_const]
      exact tail_nonneg _ _
    | of_succ k hk ih =>
      have hu : Level (k+1) (fun x => |pair (k+1) x ^ a - pair k x ^ a|) :=
        level_abs (level_sub (pair_power_level a (k+1)) (periodic_upgrade (pair_power_level a k)
          (pow_dvd_pow _ k.le_succ)))
      apply (mean_le m (fun x => abs_sub_le (pair m x ^ a) (pair (k+1) x ^ a)
        (pair k x ^ a))).trans
      rw [mean_add,rowMean_stable hk hu,← h.tail_split k,add_comm |changeCost a k|]
      exact add_le_add ih (le_abs_self _)
  exact he n hm

lemma higher_uniform {p : ℝ} (h : Rapid (changeCost (1+p))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, higher p n ≤ B := by
  have h0 : 0 ≤ higher p 0 := mean_nonneg _ fun x => rpow_nonneg (pair_nonneg _ _) _
  refine ⟨higher p 0 + tail (changeCost (1+p)) 0,add_nonneg h0 (tail_nonneg _ _),fun n => ?_⟩
  have he := telescope_change h 0 n (Nat.zero_le _)
  have ha := (mean_le n (fun x => le_abs_self
    (pair n x ^ (1+p) - pair 0 x ^ (1+p)))).trans he
  rw [mean_sub,rowMean_stable (Nat.zero_le n) (pair_power_level (1+p) 0)] at ha
  unfold higher
  linarith

theorem mixed_powers (hm : Mixing) :
    ∃ δ : ℝ, 0 < δ ∧ Rapid (changeCost (1+δ)) ∧ Rapid (changeCost 1) := by
  obtain ⟨p,hp,hu,C,hC,h⟩ := polynomial
  refine ⟨p/2,by positivity,?_,?_⟩ <;>
    exact change_rapid hm hC h (by linarith) (by linarith) (by linarith)

/-- Tao's adjacent mixing is the only analytic hypothesis. -/
theorem pairMoment_of_mixing (hm : Mixing) : PairMoment := by
  obtain ⟨δ,hδ,h,_⟩ := mixed_powers hm
  exact ⟨δ,hδ,higher_uniform h⟩

lemma diff_power {a x y : ℝ} (ha : 1 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x-y|^a ≤ |x^a-y^a| := by
  have he (u v : ℝ) (hv : 0 ≤ v) (h : v ≤ u) : (u-v)^a ≤ |u^a-v^a| := by
    have hl := Real.add_rpow_le_rpow_add (sub_nonneg.mpr h) hv ha
    rw [sub_add_cancel] at hl
    exact (le_sub_iff_add_le.mpr hl).trans (le_abs_self _)
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact he _ _ hy h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (x^a)]
  exact he _ _ hx h

theorem mixed_cauchy (hm : Mixing) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ e : ℕ → ℝ, Rapid e ∧ ∀ n m, n ≤ m →
      rowMean m (fun x => |pair m x - pair n x| ^ (1+δ)) ≤ e n := by
  obtain ⟨δ,hδ,h,_⟩ := mixed_powers hm
  refine ⟨δ,hδ,_,h.absoluteTail,fun n m hnm => ?_⟩
  apply le_trans _ (telescope_change h n m hnm)
  exact mean_le m (fun _ => diff_power (by linarith) (pair_nonneg _ _) (pair_nonneg _ _))

end
end Energy

/-! The off-diagonal square (ordered pairs of distinct first gaps).
Use the doubling recurrence to transfer the higher moment. -/

namespace Energy
noncomputable section
open Real

def off (n : ℕ) (v : ℕ) := densitySq (n+1) v - send (1/4) n (densitySq n) v

lemma off_level (n : ℕ) : Level (n+1) (off n) :=
  level_sub (density_level _) (send_level _ (density_level _))

theorem off_eq (n v : ℕ) : off n v = (2/3) * send (1/4) n (pair n) v := by
  rw [off,density_step,← send_sub,← send_mul]
  simp only [quadratic,densitySq,pair,add_sub_cancel_left]

lemma off_nonneg (n v : ℕ) : 0 ≤ off n v := by
  rw [off_eq]
  exact mul_nonneg (by norm_num) (send_nonneg (by norm_num) (by norm_num) _ (pair_nonneg n) v)

theorem off_mean (n : ℕ) : rowMean (n+1) (off n) = increment n := by
  simp only [funext (off_eq n),mean_mul,mean_send (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num) (pair_level n),increment_pair]

lemma off_step (n v : ℕ) :
    off n v = (1/4)*off n (2*v)+(3/4)*(2*branch (pair n) v) := by
  rw [off_eq,off_eq,send_step (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num) (pair_level _) v]
  ring

lemma quarter_bound {p : ℝ} (hp : 1 ≤ p) (x y : ℝ) :
    |(1/4)*x + (3/4)*y|^p ≤ (1/4)*|x|^p + (3/4)*|y|^p := by
  have hv := (convexOn_rpow hp).2 (Set.mem_Ici.mpr (abs_nonneg x))
    (Set.mem_Ici.mpr (abs_nonneg y)) (by norm_num : (0:ℝ) ≤ 1/4)
    (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
  simp only [smul_eq_mul] at hv
  apply le_trans _ hv
  apply rpow_le_rpow (abs_nonneg _) _ (zero_le_one.trans hp)
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/4),
    abs_of_pos (by norm_num : (0:ℝ) < 3/4)]

lemma signed_power {n : ℕ} {g f : Row} {p : ℝ} (hp : 1 ≤ p)
    (hf : Level n f) (hg : Level (n+1) g)
    (he : ∀ v, g v = (1/4)*g (2*v)+(3/4)*(2*branch f v)) :
    rowMean (n+1) (fun v => |g v| ^ p) ≤ 2^p/3 * rowMean n (fun v => |f v|^p) := by
  have hg' : Level (n+1) (fun v => |g v|^p) :=
    fun x => congrArg (fun z : ℝ => |z|^p) (hg x)
  have hf' : Level n (fun v => |f v|^p) :=
    fun x => congrArg (fun z : ℝ => |z|^p) (hf x)
  have hh (v : ℕ) : |g v|^p ≤ 1/4*|g (2*v)|^p +
      3/4 * (2^p * branch (fun y => |f y|^p) v) := by
    rw [he v]
    apply (quarter_bound hp _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),mul_rpow (by norm_num) (abs_nonneg _)]
    unfold branch
    split
    · exact le_rfl
    simp [zero_rpow (by linarith : p ≠ 0)]
  have hu := mean_le (n+1) hh
  rw [mean_add,mean_mul,mean_mul,mean_mul,mean_double hg',mean_branch hf'] at hu
  linarith

theorem off_power {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    rowMean (n+1) (fun v => off n v ^ p) ≤
      2^p/3 * rowMean n (fun v => pair n v ^ p) := by
  simpa only [abs_of_nonneg (off_nonneg _ _),abs_of_nonneg (pair_nonneg _ _)] using
    signed_power hp (pair_level n) (off_level n) (off_step n)

theorem off_diff {p : ℝ} (hp : 1 ≤ p) {n m : ℕ} (hle : n ≤ m) :
    rowMean (m+1) (fun v => |off m v - off n v| ^ p) ≤
      2^p/3 * rowMean m (fun v => |pair m v - pair n v| ^ p) := by
  apply signed_power hp
    (level_sub (pair_level m) (periodic_upgrade (pair_level n) (pow_dvd_pow _ hle)))
    (level_sub (off_level m) (periodic_upgrade (off_level n) (pow_dvd_pow _ (Nat.succ_le_succ hle))))
  intro v
  rw [off_step m v,off_step n v]
  unfold branch
  split <;> ring

end
end Energy
