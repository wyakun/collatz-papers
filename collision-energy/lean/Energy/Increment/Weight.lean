module

public import Energy.Projection.Deficit

@[expose] public section

/-! Projecting the square of a signed difference. The pointwise estimate is
Cauchy--Schwarz for the nonnegative transfer, followed by projection. -/

namespace Energy.Increment
open Filter Topology
noncomputable section

lemma walk_sub (q : ℝ) (d m : ℕ) (f g : Row) :
    walk q d m (fun x => f x - g x) = fun v => walk q d m f v - walk q d m g v := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext v
    simp only [walk,ih,send_sub]

lemma walk_one (d m : ℕ) : walk (1/2) d m (fun _ => 1) = rho m := by
  induction m with
  | zero => funext x; simp [walk,rho,table]
  | succ m ih =>
    rw [walk,ih]
    exact step_unique (by norm_num) (by norm_num) (send_level _ (rho_upgrade (Nat.le_add_left m d)))
      (rho_upgrade (by omega)) (send_step (by norm_num) (by norm_num)
        (rho_upgrade (Nat.le_add_left _ _))) (rho_step _)

lemma discriminant {R X Y : ℝ} (hR : 0 ≤ R)
    (h : ∀ t : ℝ, 0 ≤ Y - (2*t*X - t^2*R)) : X^2 ≤ R*Y := by
  rcases hR.eq_or_lt with h0|hR
  · rw [← h0,zero_mul]
    by_cases hx : X = 0
    · simp [hx]
    have hu := h ((Y+1)/(2*X))
    rw [← h0,mul_zero,sub_zero,show 2*((Y+1)/(2*X))*X = Y+1 by field_simp] at hu
    linarith
  have hu := h (X/R)
  field_simp at hu
  linarith

theorem walk_squares (d m : ℕ) (f : Row) (v : ℕ) :
    walk (1/2) d m f v ^ 2 ≤ rho m v * walk (1/2) d m (fun z => f z ^ 2) v := by
  apply discriminant (rho_nonneg _ _)
  intro t
  have hu (z : ℕ) : 0 ≤ f z ^ 2 - (2*t*f z - t^2*1) := by nlinarith [sq_nonneg (f z-t)]
  have hb := walk_nonneg (r := 1/2) (by norm_num) (by norm_num) d m hu v
  rw [walk_sub,walk_sub,funext (walk_mul (1/2) d m (2*t) f),
      funext (walk_mul (1/2) d m (t^2) (fun _ => 1)),walk_one] at hb
  exact hb

lemma walk_diff (d m : ℕ) : walk (1/2) (d+1) m (rowDiff d) = rowDiff (d+m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [walk,ih,show d+1+m=d+m+1 by omega]
    exact step_unique (by norm_num) (by norm_num) (send_level _ (rowDiff_periodic _))
      (rowDiff_periodic _) (send_step (by norm_num) (by norm_num)
        (rowDiff_periodic _)) (difference_step _)

lemma walk_trits {d : ℕ} {f : Row} (m : ℕ) (hf : Level d f) :
    coarse (d+m) m (walk (1/2) d m f) = fun v => rowMean d f * rho m v := by
  induction m with
  | zero => funext v; simp [walk,rho,table]
  | succ m ih =>
    rw [walk, ← Nat.add_assoc,coarse_send (by norm_num) (by norm_num)
      (Nat.le_add_left _ _) (walk_level _ _ hf),ih, ← send_rho m]
    exact funext (send_mul _ _ _ _)

lemma pull_out {m : ℕ} {f : Row} (D : ℕ) (hf : Level m f) (g : Row) (v : ℕ) :
    coarse D m (fun z => f z * g z) v = f v * coarse D m g v := by
  have he : slice m v (fun z => f z * g z) = fun z => f v * slice m v g z := by
    funext z
    unfold slice
    by_cases h : z%3^m = v%3^m
    · rw [ite_eq_left h,ite_eq_left h]
      exact congrArg (fun t => t * g z) (congr_periodic hf (show z ≡ v [MOD 3^m] from h))
    rw [ite_eq_right h,ite_eq_right h,mul_zero]
  rw [coarse,he,mean_mul,coarse,mul_assoc]

def unscaled (d m : ℕ) := coarse (d+m+1) m (wave (d+m))

lemma unscaled_nn (d m v : ℕ) : 0 ≤ unscaled d m v :=
  coarse_nonneg _ _ (fun _ => sq_nonneg _) v

lemma unscaled_mean (d m : ℕ) : rowMean m (unscaled d m) = increment (d+m) :=
  (coarse_mean _ _ _).trans (wave_mean _)

theorem unscaled_bound (d m v : ℕ) : unscaled d m v ≤ increment d * rho m v ^ 2 := by
  have hh (i : ℕ) : wave (d+m) i ≤ rho m i * walk (1/2) (d+1) m (wave d) i := by
    have h := walk_squares (d+1) m (rowDiff d) i
    rw [walk_diff] at h
    exact h
  apply (coarse_order _ _ hh v).trans
  rw [pull_out _ (rho_periodic _),show d+m+1=d+1+m by omega,
    walk_trits _ (wave_level d),wave_mean]
  exact le_of_eq (by ring)

def weight (d m v : ℕ) := (increment (d+m))⁻¹ * unscaled d m v

lemma weight_nn (d m v : ℕ) : 0 ≤ weight d m v :=
  mul_nonneg (inv_nonneg.mpr (increment_nonneg _)) (unscaled_nn _ _ _)

lemma weight_level (d m : ℕ) : Level m (weight d m) :=
  fun x => congrArg (fun t => (increment (d+m))⁻¹ * t) (coarse_periodic _ _ _ x)

lemma weight_mean (d m : ℕ) : rowMean m (weight d m) = 1 := by
  unfold weight
  rw [mean_mul,unscaled_mean,inv_mul_cancel₀ (increment_pos _).ne']

def Uniform (K : ℝ) : Prop :=
  1 ≤ K ∧ (∀ n, increment n ≤ K) ∧ ∀ n, (increment n)⁻¹ ≤ K

theorem uniform (hm : Mixing) (hp : PairMoment) : ∃ K, Uniform K := by
  have ht := increments_limit hm hp
  obtain ⟨A,hA⟩ := ht.bddAbove_range
  obtain ⟨B,hB⟩ := (ht.inv₀ (slope_pos hm hp).ne').bddAbove_range
  refine ⟨max 1 (max A B),le_max_left _ _,fun i => ?_,fun i => ?_⟩
  · exact (hA ⟨i,rfl⟩).trans ((le_max_left _ B).trans (le_max_right 1 _))
  exact (hB ⟨i,rfl⟩).trans ((le_max_right A _).trans (le_max_right 1 _))

theorem weight_bound {K : ℝ} (hk : Uniform K) (d m v : ℕ) :
    weight d m v ≤ K^2 * rho m v ^ 2 := by
  have hK := zero_le_one.trans hk.1
  calc
    _ ≤ K * (increment d * rho m v ^ 2) :=
      mul_le_mul (hk.2.2 _) (unscaled_bound d m v) (unscaled_nn _ _ _) hK
    _ ≤ K * (K * rho m v ^ 2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hk.2.1 _) (sq_nonneg _)) hK
    _ = _ := by ring

theorem mass_step (d m : ℕ) :
    gap (m+1) (unscaled d (m+1)) (send (1/4) m (unscaled d m)) ≤ defectCost (d+m) := by
  have h := (gap_coarse _ (m+1) _ _).trans (wave_error (d+m))
  rw [coarse_send (by norm_num) (by norm_num) (by omega : m ≤ d+m+1) (wave_level _)] at h
  exact h

theorem weight_step {K : ℝ} (hk : Uniform K) (d m : ℕ) :
    gap (m+1) (weight d (m+1)) (send (1/4) m (weight d m)) ≤ 2*K*defectCost (d+m) := by
  let g := send (1/4) m (unscaled d m)
  let u := increment (d+m+1)
  let v := increment (d+m)
  have hu : 0 < u := increment_pos _
  have hv : 0 < v := increment_pos _
  have hg (x : ℕ) : 0 ≤ g x :=
    send_nonneg (by norm_num) (by norm_num) _ (unscaled_nn d m) x
  have he : rowMean (m+1) g = v := (mean_send (by norm_num) (by norm_num)
    (coarse_periodic _ _ _)).trans (unscaled_mean d m)
  have hr : send (1/4) m (weight d m) = fun i => v⁻¹*g i :=
    funext (send_mul _ _ _ _)
  have hn : weight d (m+1) = fun i => u⁻¹ * unscaled d (m+1) i := rfl
  rw [hr,hn]
  apply (gap_tri _ _ (fun i => u⁻¹*g i) _).trans
  have hp : 0 ≤ u⁻¹ := inv_nonneg.mpr hu.le
  have h1 : gap (m+1) (fun i => u⁻¹ * unscaled d (m+1) i) (fun i => u⁻¹*g i) =
      u⁻¹ * gap (m+1) (unscaled d (m+1)) g := by
    unfold gap
    simp only [← mul_sub,abs_mul,abs_of_nonneg hp,mean_mul]
  have h2 : gap (m+1) (fun i => u⁻¹*g i) (fun i => v⁻¹*g i) = u⁻¹ * |u-v| := by
    unfold gap
    simp only [← sub_mul,abs_mul,abs_of_nonneg (hg _),mean_mul,he]
    calc
      |u⁻¹ - v⁻¹| * v = |(u⁻¹ - v⁻¹) * v| := by rw [abs_mul,abs_of_pos hv]
      _ = |u⁻¹ * (v-u)| := by congr 1; field_simp
      _ = _ := by rw [abs_mul,abs_of_pos (inv_pos.mpr hu),abs_sub_comm]
  rw [h1,h2]
  have ha : u⁻¹ ≤ K := hk.2.2 _
  have hb : gap (m+1) (unscaled d (m+1)) g ≤ defectCost (d+m) := mass_step d m
  have hc : |u-v| ≤ defectCost (d+m) := increment_error _
  linarith [mul_le_mul ha hb (gap_nn _ _ _) (zero_le_one.trans hk.1),
    mul_le_mul ha hc (abs_nonneg _) (zero_le_one.trans hk.1)]

end
end Energy.Increment
