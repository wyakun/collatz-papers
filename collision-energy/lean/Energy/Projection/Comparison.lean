module

public import Energy.Squares
public import Energy.Limits

@[expose] public section

/-! Exponential separation of the tilted residue law from Haar measure. -/

namespace Energy
open Real Function
noncomputable section

def threeQuarters (x : ℝ) := x ^ (3/4 : ℝ)

lemma qtr_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ threeQuarters x := rpow_nonneg hx _

lemma qtr_factor {x : ℝ} (hx : 0 ≤ x) :
    threeQuarters x * x^(1/4:ℝ) = x := by
  rw [threeQuarters, ← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
  norm_num

lemma qtr_subadd {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    threeQuarters (x+y) ≤ threeQuarters x + threeQuarters y := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · rw [← h, threeQuarters, zero_rpow (by norm_num)]
    exact add_nonneg (qtr_nn hx) (qtr_nn hy)
  apply le_of_mul_le_mul_right _ (rpow_pos_of_pos h (1/4 : ℝ))
  rw [qtr_factor h.le, add_mul]
  apply add_le_add
  · exact (qtr_factor hx).symm.le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx (le_add_of_nonneg_right hy) (by norm_num)) (qtr_nn hx))
  exact (qtr_factor hy).symm.le.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hy (le_add_of_nonneg_left hx) (by norm_num)) (qtr_nn hy))

lemma qtr_fourth {x : ℝ} (hx : 0 ≤ x) : threeQuarters x ^ 4 = x ^ 3 := by
  rw [threeQuarters, ← Real.rpow_mul_natCast hx]
  norm_num

lemma qtr_upper {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x^3 ≤ y^4) :
    threeQuarters x ≤ y := by
  by_contra! e
  have ht := pow_lt_pow_left₀ e hy (by decide : (4:ℕ) ≠ 0)
  rw [qtr_fourth hx] at ht
  exact h.not_gt ht

lemma qtr_product {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    threeQuarters (x*y) = threeQuarters x * threeQuarters y := Real.mul_rpow hx hy

lemma qtr_step (n v : ℕ) : threeQuarters (tilt (n+1) v) ≤
    9/25*threeQuarters (tilt (n+1) (2*v)) +
    37/20*branch (fun i => threeQuarters (tilt n i)) v := by
  rw [tilt_step n v, show (3:ℝ)*(1-1/4)=9/4 by norm_num]
  have hx := tilt_nonneg (n+1) (2*v)
  have hy : 0 ≤ branch (tilt n) v := by
    unfold branch
    split
    · exact tilt_nonneg _ _
    exact le_rfl
  apply (qtr_subadd (mul_nonneg (by norm_num) hx)
    (mul_nonneg (by norm_num) hy)).trans
  rw [qtr_product (by norm_num) hx, qtr_product (by norm_num) hy]
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (qtr_upper (by norm_num) (by norm_num)
      (by norm_num)) (qtr_nn hx)
  have e : branch (fun i => threeQuarters (tilt n i)) v =
      threeQuarters (branch (tilt n) v) := by
    unfold branch threeQuarters
    split
    · rfl
    rw [Real.zero_rpow (by norm_num)]
  rw [e]
  exact mul_le_mul_of_nonneg_right (qtr_upper (by norm_num) (by norm_num)
      (by norm_num)) (qtr_nn hy)

lemma qtr_moment (n : ℕ) :
    rowMean n (fun i => threeQuarters (tilt n i)) ≤ ((99/100:ℝ)^n)^2 := by
  have hlev (d : ℕ) : Level d (fun x => threeQuarters (tilt d x)) :=
    fun x => congrArg threeQuarters (tilt_level _ x)
  induction n with
  | zero => simp [tilt_zero, threeQuarters]
  | succ n ih =>
    have h := mean_le (n+1) (qtr_step n)
    rw [mean_add, mean_mul, mean_mul, mean_double (hlev _), mean_branch (hlev _)] at h
    rw [pow_succ (99/100:ℝ) n]
    linarith [sq_nonneg ((99/100:ℝ)^n)]

lemma sqrt_bound {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (ht1 : t ≤ 1) :
    t * √x ≤ t^2 + threeQuarters x := by
  have h1 : √x = (x^(1/4:ℝ))^2 := by
    rw [sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
    norm_num
  have h2 : threeQuarters x = √x * x^(1/4:ℝ) := by
    rw [threeQuarters, sqrt_eq_rpow,
      ← Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)]
    norm_num
  by_cases h : √x ≤ t
  · apply le_add_of_le_of_nonneg _ (qtr_nn hx)
    simpa only [sq] using mul_le_mul_of_nonneg_left h ht.le
  have h3 : t ≤ x^(1/4:ℝ) ∨ 1 ≤ x^(1/4:ℝ) := by
    by_contra! e
    rw [h1] at h
    nlinarith [Real.rpow_nonneg hx (1/4:ℝ)]
  apply le_add_of_nonneg_of_le (sq_nonneg t)
  rw [h2, mul_comm t]
  exact mul_le_mul_of_nonneg_left (h3.elim id ht1.trans) (sqrt_nonneg _)

def affinity (n : ℕ) := rowMean n (fun x => √(tilt n x))

theorem affinity_decay (n : ℕ) : affinity n ≤ 2 * (99/100:ℝ)^n := by
  let t := (99/100:ℝ)^n
  have ht : 0 < t := by unfold t; positivity
  have h := mean_le n fun v => sqrt_bound (tilt_nonneg n v) ht
    (pow_le_one₀ (by norm_num) (by norm_num))
  rw [mean_mul, mean_add, mean_const] at h
  apply le_of_mul_le_mul_left _ ht
  unfold affinity
  have hq : rowMean n (fun i => threeQuarters (tilt n i)) ≤ t^2 := qtr_moment n
  change _ ≤ t * (2*t)
  linarith

end
end Energy

/-! Finite upper and lower bounds for the common mass. -/

namespace Energy
open Finset Function Real
noncomputable section

lemma coarse_order {f g : Row} (D d : ℕ) (h : ∀ x, f x ≤ g x) (v : ℕ) :
    coarse D d f v ≤ coarse D d g v := by
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply mean_le
  intro x
  unfold slice
  split
  · exact h _
  exact le_rfl

lemma coarse_test {m : ℕ} (D : ℕ) {f : Row} (hf : Level m f) (g : Row) :
    rowMean D (fun i => f i * g i) = rowMean m (fun i => f i * coarse D m g i) := by
  rw [← coarse_mean D m (fun x => f x * g x)]
  apply congrArg (rowMean m)
  funext v
  rw [← coarse_mul]
  unfold coarse
  congr 2
  funext x
  unfold slice
  split
  · rename_i h
    dsimp only
    rw [congr_periodic hf (show x ≡ v [MOD 3^m] from h)]
  rfl

lemma sqrt_step (n v : ℕ) :
    √(tilt (n+1) v) ≤ (1/2)*√(tilt (n+1) (2*v)) +
      3*(1-1/2)*branch (fun x => √(tilt n x)) v := by
  have hb : 0 ≤ branch (fun x => √(tilt n x)) v := by
    unfold branch
    split
    · exact sqrt_nonneg _
    exact le_rfl
  have he : branch (fun x => √(tilt n x)) v ^ 2 = branch (tilt n) v := by
    unfold branch
    split
    · exact sq_sqrt (tilt_nonneg _ _)
    simp
  rw [sqrt_le_iff]
  constructor
  · positivity
  rw [tilt_step n v]
  nlinarith [sq_sqrt (tilt_nonneg (n+1) (2*v)), mul_nonneg
    (sqrt_nonneg (tilt (n+1) (2*v))) hb]

lemma root_level (n : ℕ) : Level n (fun x => √(tilt n x)) :=
  fun x => congrArg Real.sqrt (tilt_level n x)

lemma sqrt_subsolution (n v : ℕ) :
    √(tilt (n+1) v) ≤ send (1/2) n (fun i => √(tilt n i)) v := by
  apply doubling_compare (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (root_level (n+1)) (send_level _ (root_level n)) _ v
  intro x
  rw [send_step (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (root_level n) x]
  linarith [sqrt_step n x]

lemma send_rho (d : ℕ) : send (1/2) d (rho d) = rho (d+1) :=
  step_unique (by norm_num) (by norm_num) (send_level _ (rho_periodic d))
    (rho_periodic _) (send_step (by norm_num) (by norm_num) (rho_periodic d)) (rho_step d)

lemma coarse_root (t l v : ℕ) :
    coarse (t+l) l (fun i => √(tilt (t+l) i)) v ≤ affinity t * rho l v := by
  induction l generalizing v with
  | zero => simp [affinity]
  | succ l ih =>
    rw [← Nat.add_assoc]
    apply (coarse_order _ _ (sqrt_subsolution _) v).trans
    rw [coarse_send (by norm_num) (by norm_num) (Nat.le_add_left l t) (root_level _)]
    apply (send_mono (by norm_num) (by norm_num) l ih v).trans
    rw [send_mul, send_rho]

lemma mixed_root (t l : ℕ) :
    rowMean (t+l) (fun v => rho l v * √(tilt (t+l) v)) ≤ affinity t * collision l := by
  rw [coarse_test _ (rho_periodic l)]
  unfold collision
  rw [← mean_mul]
  apply mean_le
  intro v
  rw [sq, mul_left_comm (affinity t)]
  exact mul_le_mul_of_nonneg_left (coarse_root t l v) (rho_nonneg _ _)

def shared (m : ℕ) :=
  rowMean m (fun v => min (densitySq m v) (collision m * tilt m v))

lemma split_point {x y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) :
    min (x^2) (z^2) ≤ (x-y)^2 + 2*z*y := by
  rcases le_total x z with h|h
  · exact (min_le_left _ _).trans (by nlinarith)
  apply (min_le_right _ _).trans
  rcases le_total y z with a|a
  · nlinarith
  nlinarith [sq_nonneg (x-y)]

theorem shared_upper (t l : ℕ) :
    shared (t+l) ≤ collision (t+l) - collision l +
      4*√(collision (t+l))*collision l*(99/100)^t := by
  have hc := zero_le_one.trans (collision_one_le (t+l))
  have e (v : ℕ) : min (densitySq (t+l) v) (collision (t+l) * tilt (t+l) v) ≤
      (rho (t+l) v - rho l v)^2 +
         (2*√(collision (t+l)))*(rho l v * √(tilt (t+l) v)) := by
    have h := split_point (x := rho (t+l) v) (rho_nonneg l v)
      (mul_nonneg (sqrt_nonneg (collision (t+l))) (sqrt_nonneg (tilt (t+l) v)))
    rw [mul_pow, sq_sqrt hc, sq_sqrt (tilt_nonneg _ _)] at h
    apply h.trans
    exact le_of_eq (by ring)
  apply (mean_le _ e).trans
  rw [mean_add, mean_mul, collision_difference (Nat.le_add_left l t)]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (mixed_root t l) (by positivity :
    0 ≤ 2*√(collision (t+l)))).trans
  have h := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (affinity_decay t) (zero_le_one.trans (collision_one_le l)))
    (by positivity : 0 ≤ 2*√(collision (t+l)))
  linarith

lemma tilt_double (n v : ℕ) : tilt (n+1) (2*v) ≤ 4 * tilt (n+1) v := by
  have h := tilt_step n v
  have h0 : 0 ≤ branch (tilt n) v := by
    unfold branch
    split
    · exact tilt_nonneg _ _
    exact le_rfl
  linarith

lemma tilt_branch (n : ℕ) {v : ℕ} (hv : v%3 = 2) :
    9 * tilt n (pre v) ≤ 4 * tilt (n+1) v := by
  have h := tilt_step n v
  rw [branch, ite_eq_left hv] at h
  linarith [tilt_nonneg (n+1) (2*v)]

lemma tilt_floor (t : ℕ) {v : ℕ} (hv : v%3 ≠ 0) :
    (9/256:ℝ)^t ≤ tilt t v := by
  induction t generalizing v with
  | zero => simp [tilt_zero]
  | succ t ih =>
    have step (u : ℕ) (hu : u%3 = 2) :
        (9/256:ℝ)^t * (9/64) ≤ tilt (t+1) u := by
      by_cases h : pre u % 3 = 0
      · have h' : pre (2*(2*u)) % 3 ≠ 0 := by unfold pre at *; omega
        have ht := tilt_branch t (v := 2*(2*u)) (by omega)
        linarith [ih h', tilt_double t u, tilt_double t (2*u)]
      linarith [ih h, tilt_branch t hu, tilt_nonneg (t+1) u]
    rw [pow_succ]
    by_cases h : v%3 = 2
    · linarith [step v h, tilt_nonneg (t+1) v]
    linarith [step (2*v) (by omega), tilt_double t v]

lemma rho_zero_nonunit (t : ℕ) {v : ℕ} (hv : v%3 = 0) : rho (t+1) v = 0 := by
  have h (k x : ℕ) (hx : x%3=0) :
      rho (t+1) x = (1/2:ℝ)^k * rho (t+1) (2^k*x) := by
    induction k generalizing x with
    | zero => simp
    | succ k ih =>
      rw [rho_eq t x, branch, ite_eq_right (by omega), ih (2*x) (by omega),
        pow_succ, pow_succ, Nat.mul_assoc]
      ring
  have ht := h (cycleLength t) v hv
  rw [congr_periodic (rho_periodic _) (cycle_close t v)] at ht
  have hp := pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (length_pos t).ne'
  exact le_antisymm (by nlinarith [rho_nonneg (t+1) v]) (rho_nonneg _ _)

lemma tilt_domination (t v : ℕ) :
    densitySq t v ≤ (256:ℝ)^t * tilt t v := by
  by_cases h : v%3 = 0
  · cases t with
    | zero => simp [densitySq, tilt_zero]
    | succ t =>
      rw [densitySq, rho_zero_nonunit _ h, zero_pow (by decide)]
      exact mul_nonneg (by positivity) (tilt_nonneg _ _)
  apply le_trans _ (mul_le_mul_of_nonneg_left (tilt_floor t h)
    (by positivity : 0 ≤ (256:ℝ)^t))
  rw [densitySq, ← mul_pow]
  apply (pow_le_pow_left₀ (rho_nonneg t v) (rho_le t v) 2).trans
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  norm_num

theorem walk_tilt (t l : ℕ) : walk (1/4) t l (tilt t) = tilt (t+l) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [walk, ih, ← Nat.add_assoc, ← tilt_succ]

theorem shared_lower (t l : ℕ) (h : (256:ℝ)^t ≤ collision (t+l)) :
    collision t ≤ shared (t+l) := by
  rw [show collision t = rowMean (t+l) (walk (1/4) t l (densitySq t)) from
    (mean_walk (by norm_num) (by norm_num) l (density_level t)).symm]
  apply mean_le
  intro v
  apply le_min (density_walk t l v)
  apply (walk_mono (by norm_num) (by norm_num) t l (tilt_domination t) v).trans
  rw [walk_mul, walk_tilt]
  exact mul_le_mul_of_nonneg_right h (tilt_nonneg _ _)

end
end Energy
