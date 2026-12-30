module

public import Energy.Squares

@[expose] public section

/-! The constants are specified by absolutely convergent series.
The estimates are uniform in both the number of steps and the projection depth. -/

namespace Energy
open Filter Topology Finset
noncomputable section

def changeInEnergy (n : ℕ) := increment (n+1) - increment n

def slope : ℝ := increment 0 + ∑' n, changeInEnergy n

def intercept : ℝ := 1 + ∑' n, (increment n - slope)

theorem changes_rapid (hm : Mixing) (hp : PairMoment) : Rapid changeInEnergy := by
  apply (cost_rapid hm hp).of_le
  intro n
  rw [abs_of_nonneg (cost_nonneg n)]
  exact increment_error n

theorem increments_rapid (hm : Mixing) (hp : PairMoment) :
    Rapid (fun n => increment n - slope) := by
  have h := (changes_rapid hm hp).remainder
  apply h.of_le
  intro n
  rw [show ∑ i ∈ range n, changeInEnergy i = increment n - increment 0 from
      sum_range_sub increment n, slope, sub_sub]

theorem increments_limit (hm : Mixing) (hp : PairMoment) :
    Tendsto increment atTop (𝓝 slope) :=
  by simpa using (increments_rapid hm hp).tends.add_const slope

theorem energy_rapid (hm : Mixing) (hp : PairMoment) :
    Rapid (fun n => collision n - (slope*n + intercept)) := by
  apply (increments_rapid hm hp).remainder.of_le
  intro n
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    show ∑ i ∈ range n, increment i = collision n - collision 0 from
      sum_range_sub collision n, collision_zero, intercept]
  apply le_of_eq
  congr 1
  ring

theorem energy_limit (hm : Mixing) (hp : PairMoment) :
    Tendsto (fun n : ℕ => collision n / n) atTop (𝓝 slope) := by
  have he := (energy_rapid hm hp).tends
  have hg : Tendsto (fun n : ℕ => (collision n - (slope*n + intercept) + intercept) / n)
      atTop (𝓝 0) :=
    (he.add_const intercept).div_atTop tendsto_natCast_atTop_atTop
  have hh := hg.const_add slope
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  field_simp
  ring

theorem slope_nonneg (hm : Mixing) (hp : PairMoment) : 0 ≤ slope :=
  ge_of_tendsto (increments_limit hm hp) (Eventually.of_forall increment_nonneg)

def transportError (d : ℕ) := tail defectCost d

theorem transport_rapid (hm : Mixing) (hp : PairMoment) : Rapid transportError :=
  (cost_rapid hm hp).absoluteTail

theorem transport_block (d k : ℕ) :
    gap (d+1+k) (wave (d+k)) (walk (1/4) (d+1) k (wave d)) ≤
      ∑ i ∈ range k, |defectCost (d+i)| := by
  induction k with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk, sum_range_succ, add_comm (∑ i ∈ range k, _), abs_of_nonneg (cost_nonneg _)]
    have e : d+1+k = d+k+1 := by omega
    have h : Level (d+1+k) (wave (d+k)) := e.symm ▸ wave_level (d+k)
    apply (gap_tri _ _ (send (1/4) (d+1+k) (wave (d+k))) _).trans
    refine add_le_add ?_ ((send_contraction (by norm_num) (by norm_num) h
      (walk_level _ _ (wave_level d))).trans ih)
    rw [← Nat.add_assoc d k 1, ← Nat.add_assoc (d+1) k 1, e]
    exact wave_error _

theorem transport (hm : Mixing) (hp : PairMoment) (d k : ℕ) :
    gap (d+1+k) (wave (d+k)) (walk (1/4) (d+1) k (wave d)) ≤ transportError d :=
  (transport_block d k).trans ((cost_rapid hm hp).sum_block d k)

def projectionError (d : ℕ) := transportError d + |increment d - slope|

theorem projection_rapid (hm : Mixing) (hp : PairMoment) : Rapid projectionError :=
  (transport_rapid hm hp).add ((increments_rapid hm hp).of_le
    (f := fun d => |increment d - slope|) (fun d => by simp))

theorem projection_nonneg (d : ℕ) : 0 ≤ projectionError d :=
  add_nonneg (tail_nonneg _ _) (abs_nonneg _)

theorem projected_wave (hm : Mixing) (hp : PairMoment) (d k : ℕ) :
    gap k (coarse (d+k+1) k (wave (d+k))) (fun v => slope * tilt k v)
      ≤ projectionError d := by
  have h := (gap_coarse _ k _ _).trans (transport hm hp d k)
  rw [walk_project _ (wave_level _), wave_mean, Nat.succ_add] at h
  apply (gap_tri _ _ (fun v => increment d * tilt k v) _).trans
  rw [gap_scale]
  exact add_le_add h le_rfl

end
end Energy

/-! A uniform positive lower bound from fine-scale mixing alone.
We use a large, fixed power of x ↦ 4x+1 to align the coarse rows. -/

namespace Energy
open Filter Topology Function Finset
noncomputable section

def twist (v : ℕ) := 4*v+1

lemma twist_level {d : ℕ} {f : Row} (hf : Level d f) :
    Level d (fun i => f (twist i)) := by
  intro i
  have h : i+3^d ≡ i [MOD 3^d] := Nat.add_mod_right _ _
  exact congr_periodic hf ((h.mul_left 4).add_right 1)

lemma twist_mean {d : ℕ} {f : Row} (hf : Level d f) (k : ℕ) :
    rowMean d (fun i => f (twist^[k] i)) = rowMean d f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih (twist_level hf)]
    have hh : Periodic (fun i => f (2*i+1)) (3^d) := by
      intro i
      have h : i+3^d ≡ i [MOD 3^d] := Nat.add_mod_right _ _
      exact congr_periodic hf ((h.mul_left 2).add_right 1)
    have ht : (fun i => f (twist i)) = fun i => f (2*(2*i)+1) := by
      funext i
      rw [twist, ← Nat.mul_assoc]
    rw [ht, mean_double hh, rowMean, sum_affine hf, rowMean]

lemma twist_power (k x : ℕ) : 3*twist^[k] x + 1 = 4^k * (3*x+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', pow_succ', mul_assoc, ← ih, twist]
    ring

lemma twist_close (j v : ℕ) : twist^[3^j] v ≡ v [MOD 3^j] := by
  have h := cycle_close j (3*v+1)
  rw [cycleLength, Nat.mul_comm (3^j), pow_mul, show (2:ℕ)^2 = 4 by decide, ← twist_power,
    pow_succ' 3 j] at h
  exact Nat.ModEq.mul_left_cancel' (by decide : 3 ≠ 0) (Nat.ModEq.add_right_cancel' 1 h)

lemma pair_source (d v : ℕ) :
    rho (d+1) (3*v+1) = (1/4)*rho (d+1) (3*twist v+1) + (3/4)*rho d (twist v) := by
  rw [rho_eq d (3*v+1), rho_eq d (2*(3*v+1))]
  simp only [branch, ite_eq_right (by omega : (3*v+1)%3 ≠ 2),
    ite_eq_left (by omega : (2*(3*v+1))%3 = 2),
    show pre (2*(3*v+1)) = twist v by unfold pre twist; omega,
    show 2*(2*(3*v+1)) = 3*twist v+1 by unfold twist; omega]
  ring

lemma pair_lower (d k v : ℕ) (hk : 0 < k) :
    3*(1/4:ℝ)^k * rho d (twist^[k] v) ≤ rho (d+1) (3*v+1) := by
  induction k, hk using Nat.le_induction generalizing v with
  | base =>
    rw [pair_source d v, iterate_one]
    linarith [rho_nonneg (d+1) (3*twist v+1)]
  | succ k _ ih =>
    rw [pair_source d v, iterate_succ_apply, pow_succ]
    linarith [ih (twist v), rho_nonneg d (twist v)]

lemma oscill_block (j k : ℕ) :
    gap (j+k) (rho (j+k)) (rho j) ≤ ∑ i ∈ range k, |oscill (j+i)| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, add_comm (∑ i ∈ range k, _), ← Nat.add_assoc,
      abs_of_nonneg (oscill_nonneg (j+k))]
    apply (gap_tri _ _ (rho (j+k)) _).trans
    apply add_le_add (le_refl (oscill (j+k)))
    unfold gap
    rw [rowMean_succ (level_abs (level_sub (rho_periodic (j+k))
      (rho_upgrade (Nat.le_add_right j k))))]
    exact ih

lemma local_overlap {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    z - |x-z| - |y-z| - 1/4 ≤ x*y := by
  have h1 := le_abs_self (z-x)
  have h2 := le_abs_self (z-y)
  rw [abs_sub_comm] at h1 h2
  rcases le_total x y with h | h
  · nlinarith [abs_nonneg (y-z),sq_nonneg (x-1/2)]
  nlinarith [abs_nonneg (x-z),sq_nonneg (y-1/2)]

theorem positive_overlap (hm : Mixing) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c ≤ increment n := by
  obtain ⟨j,hj⟩ := ((Rapid.absoluteTail hm).tends.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4)).exists
  let k := 3^j
  have hk : 0 < k := by unfold k; positivity
  refine ⟨(2/3)*(3*(1/4)^k*(1/4)),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop j] with n hn
  have hgap : gap n (rho n) (rho j) < 1/4 := by
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ((oscill_block j w).trans (Rapid.sum_block hm j w)).trans_lt hj
  have ht : rowMean n (fun v => |rho n (twist^[k] v) - rho j v|) < 1/4 := by
    have e (v : ℕ) : rho j (twist^[k] v) = rho j v :=
      congr_periodic (rho_periodic _) (twist_close _ _)
    have a := twist_mean (level_abs (level_sub (rho_periodic n) (rho_upgrade hn))) k
    simp only [e] at a
    rw [a]
    exact hgap
  rw [increment_pair]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (b := rowMean n (fun v =>
    (3*(1/4)^k)*(rho n v*rho n (twist^[k] v))))
  · rw [mean_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have b := mean_le n fun v => local_overlap (z := rho j v)
      (rho_nonneg n v) (rho_nonneg n (twist^[k] v))
    rw [mean_sub, mean_sub, mean_sub, mean_const, rowMean_stable hn (rho_periodic _),
      mean_rho] at b
    unfold gap at hgap
    linarith
  apply mean_le
  intro v
  rw [pair, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pair_lower _ _ _ hk) (rho_nonneg _ _)

end
end Energy

/-! The two-term expansion on every quotient, in total variation.
At depth m = 0 the constant term is the scalar intercept. -/

namespace Energy
open Filter Topology Finset Function
noncomputable section

theorem slope_pos (hm : Mixing) (hp : PairMoment) : 0 < slope := by
  obtain ⟨c,hc,h⟩ := positive_overlap hm
  exact hc.trans_le (ge_of_tendsto (increments_limit hm hp) h)

lemma coarse_id {m n : ℕ} (h : m ≤ n) (v : ℕ) :
    coarse (n+1) m (densitySq (n+1)) v - coarse n m (densitySq n) v =
      coarse (n+1) m (wave n) v := by
  have ht := rowMean_project n.le_succ (slice_periodic h (rho_periodic _) v)
  have hl : (fun i => rho n i * slice m v (rho n) i) = slice m v (densitySq n) := by
    funext i
    unfold slice densitySq
    split <;> ring
  rw [hl] at ht
  have hf := rowMean_succ (slice_periodic h (density_level _) v)
  have hw : slice m v (wave n) = fun i => slice m v (densitySq (n+1)) i -
      2*(rho (n+1) i * slice m v (rho n) i) + slice m v (densitySq n) i := by
    funext i
    unfold slice wave densitySq rowDiff
    split <;> ring
  unfold coarse
  rw [hw, mean_add, mean_sub, mean_mul, ht, hf]
  ring

def observed (m d : ℕ) := coarse (d+m) m (densitySq (d+m))

def localChange (m d v : ℕ) :=
  coarse (d+m+1) m (wave (d+m)) v - slope * tilt m v

def localConstant (m v : ℕ) := densitySq m v + ∑' d, localChange m d v

def linearRow (m d v : ℕ) := (d:ℝ)*slope*tilt m v

theorem observed_zero (m : ℕ) : observed m 0 = densitySq m := by
  rw [observed, zero_add, coarse_self (density_level _)]

theorem observed_step (m d v : ℕ) :
    observed m (d+1) v - observed m d v = localChange m d v + slope * tilt m v := by
  rw [observed, observed, Nat.succ_add, coarse_id (Nat.le_add_left m d), localChange,
    sub_add_cancel]

theorem observed_sum (m d v : ℕ) :
    observed m d v = linearRow m d v + (densitySq m v + ∑ j ∈ range d, localChange m j v) := by
  have h := sum_range_sub (fun a => observed m a v) d
  simp only [observed_step, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    observed_zero] at h
  unfold linearRow
  linarith

theorem observed_mean (m d : ℕ) : rowMean m (observed m d) = collision (d+m) :=
  coarse_mean _ _ _

theorem observed_nonneg (m d v : ℕ) : 0 ≤ observed m d v :=
  coarse_nonneg _ _ (fun _ => sq_nonneg _) v

lemma local_level (m d : ℕ) : Level m (localChange m d) := by
  intro v
  rw [localChange, localChange, coarse_periodic _ _ _ v, tilt_level _ v]

lemma local_bound (hm : Mixing) (hp : PairMoment) (m d : ℕ) :
    normOne m (localChange m d) ≤ projectionError d :=
  projected_wave hm hp d m

lemma point_norm {f : Row} {m : ℕ} (hf : Level m f) (v : ℕ) :
    |f v| ≤ normOne m f * 3^m := by
  have h := single_le_sum (s := range (3^m)) (f := fun i => |f i|)
    (fun i _ => abs_nonneg _) (mem_range.mpr (Nat.mod_lt v (by positivity)))
  rw [hf.map_mod_nat] at h
  rw [normOne, rowMean, div_mul_cancel₀ _ (by positivity)]
  exact h

theorem local_summable (hm : Mixing) (hp : PairMoment) (m v : ℕ) :
    Summable (fun d => localChange m d v) := by
  apply ((projection_rapid hm hp).summable.mul_right ((3:ℝ)^m)).of_norm_bounded
  intro d
  rw [Real.norm_eq_abs]
  exact (point_norm (local_level _ _) v).trans
    (mul_le_mul_of_nonneg_right (local_bound hm hp m d) (by positivity))

lemma mean_of_sum (m n : ℕ) (f : ℕ → Row) :
    rowMean m (fun v => ∑ j ∈ range n, f j v) = ∑ j ∈ range n, rowMean m (f j) := by
  unfold rowMean
  rw [sum_comm, sum_div]

lemma local_partial (hm : Mixing) (hp : PairMoment) (m d n : ℕ) :
    normOne m (fun v => ∑ j ∈ range n, localChange m (j+d) v) ≤ tail projectionError d := by
  apply (mean_le m (fun v => abs_sum_le_sum_abs (fun j => localChange m (j+d) v)
    (range n))).trans
  rw [mean_of_sum m n (fun j v => |localChange m (j+d) v|)]
  apply le_trans _ ((projection_rapid hm hp).sum_block d n)
  apply sum_le_sum
  intro i _
  rw [add_comm d i, abs_of_nonneg (projection_nonneg _)]
  exact local_bound hm hp _ _

lemma local_tail (hm : Mixing) (hp : PairMoment) (m d : ℕ) :
    normOne m (fun v => ∑' j, localChange m (j+d) v) ≤ tail projectionError d := by
  have h (v : ℕ) := ((summable_nat_add_iff d).mpr
    (local_summable hm hp m v)).hasSum.tendsto_sum_nat.abs
  exact le_of_tendsto ((tendsto_finsetSum (range (3^m)) (fun v _ => h v)).div_const
    ((3:ℝ)^m)) (Eventually.of_forall (local_partial hm hp m d))

theorem local_expansion (hm : Mixing) (hp : PairMoment) (m d : ℕ) :
    gap m (observed m d) (fun v => linearRow m d v + localConstant m v)
      ≤ tail projectionError d := by
  have e (v : ℕ) : |observed m d v - (linearRow m d v + localConstant m v)| =
      |∑' j, localChange m (j+d) v| := by
    have ht := (local_summable hm hp m v).sum_add_tsum_nat_add d
    rw [observed_sum, localConstant, ← ht]
    rw [show ∀ a b c x : ℝ, a+(b+c)-(a+(b+(c+x))) = -x by intros; ring, abs_neg]
  unfold gap
  simp only [e]
  exact local_tail hm hp m d

theorem local_constant_bound (hm : Mixing) (hp : PairMoment) (m : ℕ) :
    gap m (localConstant m) (densitySq m) ≤ tail projectionError 0 := by
  rw [gap_symm]
  simpa [observed_zero, linearRow] using local_expansion hm hp m 0

theorem local_constant_zero (v : ℕ) : localConstant 0 v = intercept := by
  simp only [localConstant, localChange, coarse_zero, Nat.add_zero, wave_mean,
    tilt_zero, mul_one, densitySq, rho_zero, one_pow, intercept]

theorem local_constant_mean (hm : Mixing) (hp : PairMoment) (m : ℕ) :
    rowMean m (localConstant m) = slope*m + intercept := by
  have hr : Rapid (fun d : ℕ => collision (d+m) - (d*slope + rowMean m (localConstant m))) := by
    apply (projection_rapid hm hp).absoluteTail.of_le
    intro d
    have h := (gap_mean _ _ _).trans (local_expansion hm hp m d)
    unfold linearRow at h
    rw [observed_mean, mean_add, mean_mul, tilt_mean, mul_one] at h
    exact h.trans (le_abs_self _)
  have h := ((energy_rapid hm hp).shift m).tends.sub hr.tends
  rw [sub_zero] at h
  have e : (fun d : ℕ => collision (d+m) - (slope * ↑(d+m) + intercept) -
      (collision (d+m) - (d*slope + rowMean m (localConstant m)))) =
      (fun _ => rowMean m (localConstant m) - (slope*m + intercept)) := by
    funext d
    push_cast
    ring
  rw [e] at h
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds h)

end
end Energy
