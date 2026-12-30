module

public import Energy.Increment.Law
public import Energy.Increment.Smoothing

@[expose] public section

/-! The family consists of the projected increment laws at each fixed
extra depth and their tilted limit. The constant in the mean stabilizes
rapidly in both indices. -/

namespace Energy.Increment
open Height Edge Gaussian Real Filter Topology Finset
noncomputable section

def Family (p : ℕ → Row) : Prop := p = tilt ∨ ∃ d : ℕ, p = weight d

def statistic (p : ℕ → Row) (m : ℕ) (f : ℝ → ℝ) :=
  rowMean m (fun v => p m v * f (value m v))

def shiftAt (p : ℕ → Row) (m : ℕ) := statistic p m id

def change (p : ℕ → Row) (m : ℕ) := shiftAt p (m+1) - shiftAt p m

def shift (p : ℕ → Row) := ∑' j : ℕ, change p j

lemma row_limit (hm : Mixing) (hP : PairMoment) (k : ℕ) (f : Row) :
    Tendsto (fun d => rowMean k (fun v => weight d k v * f v)) atTop
      (𝓝 (rowMean k (fun v => tilt k v * f v))) := by
  have hu (v : ℕ) : Tendsto (fun d => weight d k v) atTop
      (𝓝 (tilt k v)) := by
    have h₀ := (slope_pos hm hP).ne'
    have hh := (local_summable hm hP k v).tendsto_atTop_zero.add_const (slope * tilt k v)
    have h := (((increments_limit hm hP).comp (tendsto_add_atTop_nat k)).inv₀ h₀).mul hh
    rw [zero_add,inv_mul_cancel_left₀ h₀] at h
    refine h.congr' ?_
    filter_upwards with d
    simp only [weight,unscaled,Function.comp_apply,localChange,sub_add_cancel]
  exact (tendsto_finsetSum (Finset.range (3^k)) (fun v _ =>
    (hu v).mul_const (f v))).div_const ((3:ℝ)^k)

lemma statistic_limit (hm : Mixing) (hp : PairMoment) (m : ℕ) (f : ℝ → ℝ) :
    Tendsto (fun d => avg d m f) atTop (𝓝 (statistic tilt m f)) :=
  row_limit hm hp m (fun v => f (value m v))

lemma shiftAt_zero {p : ℕ → Row} (h : Family p) : shiftAt p 0 = 0 := by
  rcases h with rfl|⟨d,rfl⟩
  · simp [shiftAt,statistic,value,loc,rho,table]
  exact avg_zero d id

lemma change_eq (d m : ℕ) : change (weight d) m = deviation d m id := by
  have hs : step id = id := by funext z; unfold step; simp only [id_eq]; ring
  rw [deviation,hs]
  rfl

lemma change_control (hm : Mixing) (hp : PairMoment) :
    ∃ e : ℕ → ℝ, Rapid e ∧ ∀ p : ℕ → Row, Family p → ∀ m, |change p m| ≤ e m := by
  obtain ⟨e,he,_,h⟩ := deviations hm hp
  have hh (d m : ℕ) : |change (weight d) m| ≤ e m := by
    have hs : SlopeBound m id (1*scale m) :=
      ⟨fun _ => 1,hasDerivAt_id,fun _ _ => by rw [one_mul,abs_one];exact scale_one m⟩
    rw [change_eq]
    simpa only [one_mul] using h d m id 1 zero_le_one hs
  refine ⟨e,he,fun p h' m => ?_⟩
  rcases h' with rfl|⟨d,rfl⟩
  · apply le_of_tendsto (((statistic_limit hm hp (m+1) id).sub
      (statistic_limit hm hp m id)).abs)
    exact Eventually.of_forall fun d => hh d m
  exact hh d m

theorem stabilized (hm : Mixing) (hp : PairMoment) :
    ∃ e : ℕ → ℝ, Rapid e ∧ ∀ p : ℕ → Row, Family p → Summable (change p) ∧
      ∀ m, |shiftAt p m - shift p| ≤ e m := by
  obtain ⟨e,he,h⟩ := change_control hm hp
  refine ⟨tail e,he.absoluteTail,fun p h' => ?_⟩
  have hs : Summable (change p) := he.summable.of_norm_bounded (f := change p)
    (fun m => by rw [Real.norm_eq_abs];exact h p h' m)
  refine ⟨hs,fun m => ?_⟩
  have hu := hs.sum_add_tsum_nat_add m
  rw [show (∑ i ∈ range m, change p i) = shiftAt p m by
    unfold change;rw [sum_range_sub,shiftAt_zero h',sub_zero]] at hu
  rw [shift,← hu,sub_add_cancel_left,abs_neg]
  have ha := norm_tsum_le_tsum_norm (f := fun i => change p (i+m))
    (by simpa only [Real.norm_eq_abs] using (summable_nat_add_iff m).mpr hs.abs)
  simp only [Real.norm_eq_abs] at ha
  exact ha.trans (((summable_nat_add_iff m).mpr hs.abs).tsum_le_tsum
    (fun i => (h p h' (i+m)).trans (le_abs_self _)) ((summable_nat_add_iff m).mpr he.summable.abs))

lemma center_difference (hm : Mixing) (hp : PairMoment) {K : ℝ} (hK : Uniform K)
    (d m : ℕ) : |shiftAt (weight d) m - shiftAt tilt m| ≤
      (2*K*projectionError d)*(rangeSlope*scale m) := by
  have hr := rangeSlope_pos
  have hs := scale_pos m
  rw [shiftAt,shiftAt,statistic,statistic,← mean_sub]
  apply (abs_mean _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (weight_error hm hp hK d m)
    (show 0 ≤ rangeSlope*scale m by positivity))
  rw [gap,← mean_mul_right]
  apply mean_le
  intro v
  have hv : |value m v| ≤ rangeSlope*scale m := by
    simpa only [value,add_sub_cancel_right] using! in_range (cell_right m v)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hv (abs_nonneg _)

theorem shift_limit (hm : Mixing) (hp : PairMoment) :
    Rapid (fun d => shift (weight d) - shift tilt) := by
  obtain ⟨K,hK⟩ := uniform hm hp
  obtain ⟨e,he,h⟩ := stabilized hm hp
  have hc : Rapid (fun n => (2*K*projectionError n)*(rangeSlope*scale n)) := by
    intro k
    have hp' := (projection_rapid hm hp).mul_left (2*K*rangeSlope)
    obtain ⟨C,hC,hu⟩ := hp' (k+1)
    refine ⟨C,hC,fun n => ?_⟩
    dsimp only
    rw [show 2*K*projectionError n*(rangeSlope*scale n) =
      2*K*rangeSlope*projectionError n*scale n by ring,
      abs_mul,abs_of_pos (scale_pos n),mul_assoc,← pow_succ']
    exact hu n
  apply ((he.add hc).add he).of_le
  intro d
  apply le_trans _ (le_abs_self _)
  have h1 := (h (weight d) (.inr ⟨d,rfl⟩)).2 d
  have h2 := (h tilt (.inl rfl)).2 d
  have h3 := center_difference hm hp hK d d
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith only [h1,h2,h3]

def smoothTail (p : ℕ → Row) (m M : ℕ) (w : ℝ) :=
  statistic p m (fun z => upper (unit (M-m)*(w+z)))

def expansion (B : ℝ) (m M : ℕ) (w : ℝ) :=
  upper (unit M*w) - unit M*pdf (unit M*w)*B - (5/12)*m*unit M^3*h₁ (unit M*w)

lemma smooth_finite (hm : Mixing) (hp : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ → Row, Family p → ∀ m M : ℕ, 0 < m → 2*m ≤ M → ∀ w,
      |smoothTail p m M w - expansion (shiftAt p m) m M w| ≤ C/m := by
  obtain ⟨C,hC,h⟩ := smoothing hm hp
  refine ⟨C,hC,fun p h' m M h0 hM w => ?_⟩
  rcases h' with rfl|⟨d,rfl⟩
  · have he : Tendsto (fun d => expansion (shiftAt (weight d) m) m M w) atTop
        (𝓝 (expansion (shiftAt tilt m) m M w)) :=
      (((statistic_limit hm hp m id).const_mul _).const_sub _).sub_const _
    apply le_of_tendsto (((statistic_limit hm hp m
      (fun z => upper (unit (M-m)*(w+z)))).sub he).abs)
    exact Eventually.of_forall fun d => h d m M h0 hM w
  exact h d m M h0 hM w

theorem smooth_expansion (hm : Mixing) (hp : PairMoment) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℕ → Row, Family p → ∀ m M : ℕ, 0 < m → 2*m ≤ M → ∀ w,
      |smoothTail p m M w - expansion (shift p) m M w| ≤ C/m := by
  obtain ⟨A,hA,ha⟩ := smooth_finite hm hp
  obtain ⟨e,he,h⟩ := stabilized hm hp
  obtain ⟨B,hB,hb⟩ := he 1
  obtain ⟨D,hD,hd⟩ := pdf_decay.bound
  refine ⟨A+D*B,by positivity,fun p h' m M h0 hM w => ?_⟩
  have hr : |shiftAt p m - shift p| ≤ B/m := by
    have hu := hb m
    rw [pow_one] at hu
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul (((h p h').2 m).trans (le_abs_self _))
      (by unfold scale;linarith) (by positivity) (abs_nonneg _)).trans hu
  have ht : |unit M| ≤ 1 := by
    rw [abs_of_pos (unit_pos (by omega)),unit,inv_le_one₀ (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < M))),
      Real.one_le_sqrt]
    exact_mod_cast (by omega : 1 ≤ M)
  rw [add_div]
  apply (abs_sub_le _ (expansion (shiftAt p m) m M w) _).trans
  refine add_le_add (ha p h' m M h0 hM w) ?_
  unfold expansion
  rw [sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_mul,abs_sub_comm]
  exact (mul_le_mul (mul_le_mul ht (hd _) (abs_nonneg _) zero_le_one) hr
    (abs_nonneg _) (by positivity)).trans_eq (by ring)

end
end Energy.Increment
