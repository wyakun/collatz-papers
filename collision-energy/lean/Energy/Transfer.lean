module

public import Energy.Averages

@[expose] public section

/-! Geometric transfer on finite rows.  A gap e ≥ 1 has mass
(1-r) r^(e-1).  Both parameters r = 1/2 and r = 1/4 occur. -/

namespace Energy
open Finset Function
noncomputable section

def send (r : ℝ) (d : ℕ) (f : Row) (v : ℕ) : ℝ :=
  (∑ j ∈ range (cycleLength d), r^j * (3*(1-r)) * branch f (2^j*v)) /
    (1-r^cycleLength d)

def Step (r : ℝ) (f g : Row) : Prop :=
  ∀ v, g v = r * g (2*v) + 3*(1-r) * branch f v

variable {r : ℝ} {d D : ℕ} {f g a b : Row}

lemma send_level (r : ℝ) (hf : Level d f) : Level (d+1) (send r d f) := by
  intro v
  unfold send
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [show branch f (2^j*(v+3^(d+1))) = branch f (2^j*v) from
    periodic_mul (periodic_branch hf) (2^j) v]

lemma send_step (hr : 0 ≤ r) (hu : r < 1) (hf : Level d f) :
    Step r f (send r d f) := by
  intro v
  let term (x j : ℕ) := r^j * (3*(1-r)) * branch f (2^j*x)
  have h := sum_range_sub (term v) (cycleLength d)
  have ht (j : ℕ) : term v (j+1) = r * term (2*v) j := by
    dsimp [term]
    rw [pow_succ, pow_succ, Nat.mul_assoc]
    ring
  have hc : term v (cycleLength d) =
      r^cycleLength d * (3*(1-r)) * branch f v := by
    dsimp only [term]
    rw [closed_branch hf]
  have h0 : term v 0 = 3*(1-r) * branch f v := by simp [term]
  simp only [sum_sub_distrib, ht, ← mul_sum, hc, h0] at h
  have hd := sub_pos.mpr (pow_lt_one₀ hr hu (length_pos d).ne')
  change (∑ j ∈ range (cycleLength d), term v j) / _ =
    r * ((∑ j ∈ range (cycleLength d), term (2*v) j) / _) + _
  field_simp
  linarith

lemma rho_step (d : ℕ) : Step (1/2) (rho d) (rho (d+1)) := by
  intro v
  rw [rho_eq d v]
  ring

lemma send_nonneg (hr : 0 ≤ r) (hu : r < 1) (d : ℕ) (hf : ∀ x, 0 ≤ f x) (v : ℕ) :
    0 ≤ send r d f v := by
  apply div_nonneg _ (sub_nonneg.mpr (pow_le_one₀ hr hu.le))
  apply sum_nonneg
  intro j _
  have ha := sub_pos.mpr hu
  unfold branch
  split
  · exact mul_nonneg (by positivity) (hf _)
  rw [mul_zero]

/-- A subsolution of the homogeneous doubling recurrence is nonpositive. -/
lemma doubling_bound (hr : 0 ≤ r) (hu : r < 1) (hf : Level (d+1) f)
    (he : ∀ v, f v ≤ r * f (2*v)) (v : ℕ) : f v ≤ 0 := by
  have h (i : ℕ) : f v ≤ r^i * f (2^i*v) := by
    induction i with
    | zero => simp
    | succ i ih =>
      refine ih.trans ?_
      rw [pow_succ, pow_succ' (2:ℕ), Nat.mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (he _) (pow_nonneg hr _)
  have hp := h (cycleLength d)
  rw [congr_periodic hf (cycle_close _ _)] at hp
  by_contra! hh
  exact (mul_lt_of_lt_one_left hh (pow_lt_one₀ hr hu (length_pos d).ne')).not_ge hp

lemma doubling_compare (hr : 0 ≤ r) (hu : r < 1) (hf : Level (d+1) f)
    (hg : Level (d+1) g) (he : ∀ v, f v - g v ≤ r * (f (2*v) - g (2*v)))
    (v : ℕ) : f v ≤ g v :=
  sub_nonpos.mp (doubling_bound hr hu (level_sub hf hg) he v)

lemma step_unique (hr : 0 ≤ r) (hu : r < 1) (hf : Level (d+1) f)
    (hg : Level (d+1) g) (he : Step r a f) (hj : Step r a g) : f = g := by
  funext v
  apply le_antisymm
  · apply doubling_compare hr hu hf hg _ v
    intro x
    rw [he x, hj x]
    exact le_of_eq (by ring)
  apply doubling_compare hr hu hg hf _ v
  intro x
  rw [he x, hj x]
  exact le_of_eq (by ring)

lemma send_mono (hr : 0 ≤ r) (hu : r < 1) (d : ℕ) (h : ∀ x, f x ≤ g x)
    (v : ℕ) : send r d f v ≤ send r d g v := by
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (pow_le_one₀ hr hu.le))
  apply sum_le_sum
  intro j _
  have ha := sub_pos.mpr hu
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold branch
  split
  · exact h _
  exact le_rfl

lemma send_mul (r : ℝ) (d : ℕ) (c : ℝ) (f : Row) (v : ℕ) :
    send r d (fun x => c * f x) v = c * send r d f v := by
  unfold send
  rw [← mul_div_assoc, mul_sum]
  apply congrArg (· / _)
  refine sum_congr rfl fun i _ => ?_
  unfold branch
  split <;> ring

lemma mean_send (hr : 0 ≤ r) (hu : r < 1) (hf : Level d f) :
    rowMean (d+1) (send r d f) = rowMean d f := by
  have h := congrArg (rowMean (d+1)) (funext (send_step hr hu hf))
  rw [mean_add, mean_mul, mean_mul, mean_double (send_level r hf), mean_branch hf] at h
  apply mul_left_cancel₀ (sub_pos.mpr hu).ne'
  linarith

lemma send_sub (r : ℝ) (d : ℕ) (f g : Row) (v : ℕ) :
    send r d (fun x => f x - g x) v = send r d f v - send r d g v := by
  unfold send
  rw [← sub_div, ← sum_sub_distrib]
  apply congrArg (· / _)
  refine sum_congr rfl fun i _ => ?_
  unfold branch
  split <;> ring

lemma send_abs (hr : 0 ≤ r) (hu : r < 1) (d : ℕ) (f : Row) (v : ℕ) :
    |send r d f v| ≤ send r d (fun x => |f x|) v := by
  have h := sub_pos.mpr hu
  unfold send
  rw [abs_div, abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ hr hu.le : r^cycleLength d ≤ 1))]
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr (pow_le_one₀ hr hu.le))
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r^j * (3*(1-r)))]
  unfold branch
  split <;> simp

lemma send_contraction (hr : 0 ≤ r) (hu : r < 1) (hf : Level d f) (hg : Level d g) :
    rowMean (d+1) (fun v => |send r d f v - send r d g v|) ≤
      rowMean d (fun v => |f v - g v|) := by
  simp only [← send_sub]
  exact (mean_le _ (send_abs hr hu _ _)).trans_eq
    (mean_send hr hu (level_abs (level_sub hf hg)))

lemma coarse_send (hr : 0 ≤ r) (hu : r < 1) (h : d ≤ D) (hf : Level D f) :
    coarse (D+1) (d+1) (send r D f) = send r d (coarse D d f) := by
  have eq (v : ℕ) :
      coarse (D+1) (d+1) (branch f) v = branch (coarse D d f) v := by
    rw [coarse, slice_branch]
    by_cases hv : v%3 = 2
    · rw [ite_eq_left hv, branch, ite_eq_left hv,
        mean_branch (slice_periodic h hf _), coarse, pow_succ]
      ring
    simp [branch, hv]
  have hd (v : ℕ) :
      coarse (D+1) (d+1) (fun i => send r D f (2*i)) v =
        coarse (D+1) (d+1) (send r D f) (2*v) := by
    simp only [coarse, show slice (d+1) v (fun i => send r D f (2*i)) =
      (fun i => slice (d+1) (2*v) (send r D f) (2*i)) from funext (fun i => slice_double _ _ i _),
      mean_double (slice_periodic (Nat.succ_le_succ h) (send_level r hf) _)]
  apply step_unique hr hu (coarse_periodic _ _ _) (send_level r (coarse_periodic _ _ _))
    _ (send_step hr hu (coarse_periodic _ _ _))
  intro v
  conv_lhs => rw [funext (send_step hr hu hf)]
  rw [coarse_add, coarse_mul, coarse_mul, hd, eq]

def walk (r : ℝ) (d : ℕ) : ℕ → Row → Row
  | 0, f => f
  | k+1, f => send r (d+k) (walk r d k f)

lemma walk_level (r : ℝ) (k : ℕ) (hf : Level d f) : Level (d+k) (walk r d k f) := by
  induction k with
  | zero => exact hf
  | succ k ih => exact send_level _ ih

lemma mean_walk (hr : 0 ≤ r) (hu : r < 1) (k : ℕ) (hf : Level d f) :
    rowMean (d+k) (walk r d k f) = rowMean d f := by
  induction k with
  | zero => rfl
  | succ k ih => exact (mean_send hr hu (walk_level _ k hf)).trans ih

lemma walk_nonneg (hr : 0 ≤ r) (hu : r < 1) (d k : ℕ) (hf : ∀ x, 0 ≤ f x)
    (v : ℕ) : 0 ≤ walk r d k f v := by
  induction k generalizing v with
  | zero => exact hf v
  | succ k ih => exact send_nonneg hr hu _ ih v

lemma walk_mono (hr : 0 ≤ r) (hu : r < 1) (d k : ℕ) (h : ∀ x, f x ≤ g x)
    (v : ℕ) : walk r d k f v ≤ walk r d k g v := by
  induction k generalizing v with
  | zero => exact h v
  | succ k ih => exact send_mono hr hu _ ih v

lemma walk_mul (r : ℝ) (d k : ℕ) (c : ℝ) (f : Row) (v : ℕ) :
    walk r d k (fun x => c * f x) v = c * walk r d k f v := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => rw [walk, walk, funext ih, send_mul]

def tilt (d : ℕ) : Row := walk (1/4) 0 d (fun _ => 1)

lemma tilt_zero (v : ℕ) : tilt 0 v = 1 := rfl

lemma tilt_succ (d : ℕ) : tilt (d+1) = send (1/4) d (tilt d) := by
  rw [tilt, walk, Nat.zero_add, tilt]

theorem tilt_level (d : ℕ) : Level d (tilt d) := by
  induction d with
  | zero => intro v; rfl
  | succ d ih => rw [tilt_succ]; exact send_level _ ih

theorem tilt_nonneg (d v : ℕ) : 0 ≤ tilt d v :=
  walk_nonneg (by norm_num) (by norm_num) 0 d (fun _ => zero_le_one) v

theorem tilt_mean (d : ℕ) : rowMean d (tilt d) = 1 := by
  induction d with
  | zero => simp [rowMean,tilt_zero]
  | succ d ih => rw [tilt_succ,mean_send (by norm_num) (by norm_num) (tilt_level _),ih]

theorem tilt_step (d : ℕ) : Step (1/4) (tilt d) (tilt (d+1)) := by
  rw [tilt_succ]
  exact send_step (by norm_num) (by norm_num) (tilt_level _)

/-- The first k trits depend only on the k new gaps. -/
theorem walk_project (k : ℕ) (hf : Level d f) :
    coarse (d+k) k (walk (1/4) d k f) = fun v => rowMean d f * tilt k v := by
  induction k with
  | zero => funext v; simp [walk, tilt_zero]
  | succ k ih =>
    rw [walk, ← Nat.add_assoc, coarse_send (by norm_num) (by norm_num) (Nat.le_add_left _ _)
      (walk_level _ _ hf), ih, tilt_succ]
    exact funext (send_mul _ _ _ _)

end
end Energy
