module

public import Energy.Entropy.Tangent

@[expose] public section

/-! Small tilted weights at typical units. A fixed depth is chosen
before taking the long row limit. -/

namespace Energy.Entropy
open Real Finset Filter Topology
noncomputable section

variable {θ : ℝ}

def rare (x M : ℝ) (j v : ℕ) : ℝ :=
  if v%3 ≠ 0 ∧ x^j * tilt j v ≤ M then 1 else 0

lemma rare_bounds (x M : ℝ) (j v : ℕ) : 0 ≤ rare x M j v ∧ rare x M j v ≤ 1 := by
  unfold rare; split <;> norm_num

lemma rare_zero (x M : ℝ) (j v : ℕ) (h : v%3 = 0) : rare x M j v = 0 := by
  simp [rare,h]

lemma tilt_scale {n : ℕ} (hn : 0 < n) (i v : ℕ) :
    tilt n (2^i*v) ≤ (4:ℝ)^i * tilt n v := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  induction i with
  | zero => simp
  | succ i ih =>
    have hb : 0 ≤ branch (tilt j) (2^i*v) := by
      unfold branch
      split
      · exact tilt_nonneg _ _
      exact le_rfl
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    linarith only [tilt_step j (2^i*v),ih,hb]

lemma charge_cut {u x z t ε : ℝ} (hu : 0 < u) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (he : z = 0 → x = 0) (ht : 0 < t) (ha : 0 < ε) (hb : z ≤ t) :
    x ≤ ε + (t/ε)^u*Overlap.cost u x z := by
  rcases le_or_gt x ε with h|h
  · exact h.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (Overlap.cost_nonneg u hx hz)))
  have hz' : 0 < z := hz.lt_of_ne (fun h0 => (ha.trans h).ne (he h0.symm).symm)
  have h1 : 1 ≤ t/ε*(x/z) := by
    rw [div_mul_div_comm,le_div_iff₀ (by positivity),one_mul]
    rw [mul_comm ε];exact mul_le_mul hb h.le ha.le ht.le
  have h2 := one_le_rpow h1 hu.le
  rw [mul_rpow (by positivity) (by positivity)] at h2
  rw [Overlap.cost]
  linarith only [ha,mul_le_mul_of_nonneg_left h2 hx]

lemma rare_shift (hθ : θ ∈ Set.Ioo (0:ℝ) 1) {x M u ε : ℝ} (hx : 0 < x)
    (hM : 0 < M) (hu : 0 < u) (hw : waitFactor θ u < 1) (ha : 0 < ε)
    {k j i : ℕ} (hk : k+1 ≤ j) (hi : i < cycleLength k) :
    rowMean j (fun v => rare x M j v * row θ (k+1) (2^i*v)) ≤
      rowMean j (fun v => |row θ (k+1) v - row θ j v|) + ε +
        (4^cycleLength k*M/ε)^u * (factor θ u/x^u)^j := by
  let t := (4:ℝ)^cycleLength k * M / x^j
  have ht : 0 < t := by unfold t; positivity
  have hb (v : ℕ) :
      rare x M j v * row θ (k+1) (2^i*v) ≤
        |row θ (k+1) (2^i*v) - row θ j (2^i*v)| + ε +
          (t/ε)^u * charge θ u j (2^i*v) := by
    unfold rare
    split
    next h =>
      have hz : tilt j (2^i*v) ≤ t := by
        apply (tilt_scale (by omega : 0 < j) i v).trans
        unfold t
        rw [le_div_iff₀ (by positivity : 0 < x^j),mul_assoc,
          mul_comm (tilt j v)]
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hi.le) h.2
          (mul_nonneg (pow_pos hx _).le (tilt_nonneg _ _)) (by positivity)
      have hh := charge_cut hu (row_nn hθ j (2^i*v)) (tilt_nonneg _ _) row_of_zero ht ha hz
      rw [one_mul]
      unfold charge
      linarith only [hh,le_abs_self (row θ (k+1) (2^i*v) - row θ j (2^i*v))]
    rw [zero_mul]
    exact add_nonneg (add_nonneg (abs_nonneg _) ha.le)
      (mul_nonneg (by positivity) (charge_nn hθ _ _ _))
  have hl : Level j (row θ (k+1)) :=
    periodic_upgrade (row_level θ (k+1)) (pow_dvd_pow 3 hk)
  apply (mean_le j hb).trans
  rw [mean_add,mean_add,mean_const,mean_mul,
      mean_power (level_abs (level_sub hl (row_level θ j))) i,
      mean_power (charge_level θ u j) i]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_left (charge_mean hθ hu hw j)
    (show 0 ≤ (t/ε)^u by positivity)).trans_eq
  have ht' : t/ε = (4^cycleLength k*M/ε)/x^j := div_right_comm _ _ _
  rw [ht',div_rpow (by positivity) (by positivity),div_pow,
    ← Real.rpow_natCast_mul hx.le,mul_comm (j:ℝ) u,Real.rpow_mul_natCast hx.le]
  ring

theorem rare_small (hθ : θ ∈ Set.Ioo (0:ℝ) 1) (hf : Regular θ)
    {x M ε : ℝ} (hx : 0 < x) (hd : divergence θ < log x) (hM : 0 < M) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, rowMean j (rare x M j) ≤ ε := by
  let a := ε/3
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨u,hu,hw,hl⟩ := tangent hθ hx hd
  obtain ⟨k,hk⟩ := hf a ha
  have hz : Tendsto (fun j : ℕ => (4^cycleLength k*M/a)^u*(factor θ u/x^u)^j)
      atTop (𝓝 0) := by
    have hp := factor_pos hθ hw
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ factor θ u/x^u)
      ((div_lt_one (by positivity)).mpr hl)).const_mul ((4^cycleLength k*M/a)^u)
  filter_upwards [eventually_ge_atTop (k+1),hz.eventually_lt_const ha] with j hj hj'
  refine cover_mean (row_level θ (k+1)) (row_nn hθ _)
    (fun v h => row_nonunit θ k h) (row_mean hθ _) (fun v => (rare_bounds _ _ _ v).1)
    (rare_zero _ _ _) (fun i hi => ?_)
  apply (rare_shift hθ hx hM hu hw ha hj hi).trans
  linarith only [hk (k+1) k.le_succ j hj,hj',show 3*a = ε by unfold a;ring]

end
end Energy.Entropy
