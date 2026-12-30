module

public import Energy.Projection.Approximation

@[expose] public section

/-! Uniform error to every inverse power of the logarithm of m. -/

namespace Energy
noncomputable section
open Real Filter Topology

def LogRapid (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ m : ℕ in atTop, ∀ d, |f m d| * (log m)^k ≤ B

theorem logRapid_at {f : ℕ → ℕ → ℝ} {e : ℕ → ℝ} {l : ℕ → ℕ} {c : ℝ}
    (he : Rapid e) (hc : 0 ≤ c) (hl : ∀ᶠ m : ℕ in atTop, log m ≤ c * scale (l m))
    (hb : ∀ᶠ m : ℕ in atTop, ∀ d, |f m d| ≤ e (l m)) : LogRapid f := by
  intro k
  obtain ⟨B,hB,h⟩ := he k
  refine ⟨B*c^k,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 1,hl,hb] with m hm he' h' d
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hu := pow_le_pow_left₀ (log_nonneg hm') he' k
  apply (mul_le_mul ((h' d).trans (le_abs_self _)) hu
    (pow_nonneg (log_nonneg hm') _) (abs_nonneg _)).trans
  rw [mul_pow,mul_comm (c^k),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _) (by positivity)

theorem Fast.rapid {f : ℕ → ℝ} (hf : Fast f) (hn : ∀ n, 0 ≤ f n) : Rapid f := by
  intro k
  have hh : Fast (fun n => scale n ^ k * f n) := by
    induction k with
    | zero => simpa only [pow_zero,one_mul] using hf
    | succ k ih => simpa only [scale,pow_succ',mul_assoc] using ih.affine zero_le_one
  obtain ⟨q,hq,hu,C,hC,h⟩ := hh
  refine ⟨C,hC,fun n => ?_⟩
  rw [abs_of_nonneg (hn n),mul_comm]
  exact (h n).trans (mul_le_of_le_one_right hC (pow_le_one₀ hq.le hu.le))

theorem Rapid.index_mul {f : ℕ → ℝ} (hf : Rapid f) : Rapid (fun j => (j:ℝ) * f j) := by
  intro k
  obtain ⟨C,hC,h⟩ := hf (k+1)
  refine ⟨C,hC,fun n => ?_⟩
  rw [abs_mul,Nat.abs_cast,mul_comm (n:ℝ),mul_assoc]
  have hx := scale_pos n
  apply le_trans _ (h n)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by simp [scale])
    (by positivity)) (abs_nonneg _)

def cutDepth (m : ℕ) := ⌊log (collision m) / log 65536⌋₊
def cutoffCost (l : ℕ) := 2*allowance l / 65536^l

lemma cutoff_fast : Fast cutoffCost := by
  have h := (Fast.geom (show (0:ℝ) < 1/256 by norm_num) (by norm_num)).linear.const_mul
    (show (0:ℝ) ≤ 2*256^2 by norm_num)
  apply h.of_le
  intro l
  rw [cutoffCost,allowance,pow_add,show (65536:ℝ)=256^2 by norm_num,← pow_mul,
    Nat.mul_comm 2 l,pow_mul,one_div_pow]
  exact le_of_eq (by field_simp)

lemma cutoff_nn (l : ℕ) : 0 ≤ cutoffCost l := by unfold cutoffCost allowance; positivity

lemma cut_depth_bounds (m : ℕ) :
    (65536:ℝ)^cutDepth m ≤ collision m ∧
    log (collision m) ≤ scale (cutDepth m) * log 65536 ∧ 2*cutDepth m ≤ m := by
  have hc := collision_one_le m
  have hl : 0 < log 65536 := log_pos (by norm_num)
  have h1 : (65536:ℝ)^cutDepth m ≤ collision m := by
    rw [← log_le_log_iff (by positivity) (zero_lt_one.trans_le hc),log_pow]
    exact (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (log_nonneg hc) hl.le))
  refine ⟨h1,(div_le_iff₀ hl).mp (Nat.lt_floor_add_one _).le,?_⟩
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 256)).mp
  rw [pow_mul,show (256:ℝ)^2=65536 by norm_num]
  exact h1.trans (density_max _)

theorem cut_tends (hm : Mixing) (hp : PairMoment) : Tendsto cutDepth atTop atTop := by
  obtain ⟨L,_,h⟩ := log_comparison hm hp
  have hh : Tendsto (fun m : ℕ => log m) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : 0 < log 65536 := log_pos (by norm_num)
  apply tendsto_atTop.2
  intro k
  filter_upwards [h,hh.eventually (eventually_ge_atTop (k * log 65536 + L))] with m he hu
  apply Nat.le_floor
  rw [le_div_iff₀ hl]
  linarith [abs_le.mp he]

end
end Energy

namespace Energy
noncomputable section
open Real Filter Topology

lemma overlap_limit_error (hm : Mixing) (hp : PairMoment) :
    Rapid (fun m => overlapLimit (collision m) - shared m) := by
  obtain ⟨q,K,hq,hu,hK,h⟩ := overlap_stabilizes hp
  obtain ⟨B,hB,hb⟩ := scalar_uniform hm hp
  have hd := slope_pos hm hp
  apply Fast.rapid
  · have hf := Fast.geom hq hu
    apply (((hf.linear.const_mul hd.le).add (hf.const_mul hB)).const_mul hK).of_le
    intro m
    have hc := collision_one_le m
    have he : √(collision m) ≤ slope*m + B := by
      apply le_trans _ (sub_le_iff_le_add'.mp (abs_le.mp (hb m)).2)
      exact sqrt_le_iff.mpr ⟨zero_le_one.trans hc,by nlinarith⟩
    apply ((h _ (zero_le_one.trans hc) m).2).trans
    linarith [mul_le_mul_of_nonneg_right he (mul_nonneg hK (pow_nonneg hq.le m))]
  exact fun m => (h _ (zero_le_one.trans (collision_one_le m)) m).1

def observedError (m d : ℕ) :=
  collision (d+m)*totalVariation m d - (collision m - shared m)

theorem uniform_finite (hm : Mixing) (hp : PairMoment) : LogRapid observedError := by
  obtain ⟨L,hL,h⟩ := log_comparison hm hp
  obtain ⟨B,hB,hb⟩ := shared_log_bounds hm hp
  have hd := slope_pos hm hp
  have hh := high_pos
  have hlog : 0 < log 65536 := log_pos (by norm_num)
  let D := slope*highRate*log 65536 + B
  have hD : 0 ≤ D := by unfold D; positivity
  have hcost := cutoff_fast.rapid cutoff_nn
  have he := cutoff_fast.affine zero_le_one
  have ht := ((projection_rapid hm hp).absoluteTail.mul_left 2).add
    (((transport_rapid hm hp).shift 1).index_mul)
  have hg : Rapid (fun n => D*(scale n*cutoffCost n)) :=
    (he.rapid (fun n => mul_nonneg (scale_pos n).le (cutoff_nn n))).mul_left D
  apply logRapid_at (l := cutDepth) (ht.add hg) (show 0 ≤ log 65536 + L by positivity)
  · filter_upwards [h] with m h'
    linarith [abs_le.mp h',(cut_depth_bounds m).2.1,
      mul_le_mul_of_nonneg_left (scale_one (cutDepth m)) hL]
  filter_upwards [(cut_tends hm hp).eventually (eventually_ge_atTop 1),
    (cut_tends hm hp).eventually (hcost.tends.eventually_lt_const zero_lt_one)] with m hl hu d
  have hc := zero_lt_one.trans_le (collision_one_le m)
  obtain ⟨hc1,hc2,hc3⟩ := cut_depth_bounds m
  have hb1 : shared m ≤ D * scale (cutDepth m) := by
    unfold D
    linarith [(hb m).2,mul_le_mul_of_nonneg_left hc2 (mul_nonneg hd.le hh.le),
      mul_le_mul_of_nonneg_left (scale_one (cutDepth m)) hB]
  have hb2 : 2*allowance (cutDepth m) / collision m ≤ cutoffCost (cutDepth m) :=
    div_le_div_of_nonneg_left (by unfold allowance; positivity) (by positivity) hc1
  have hb3 := (div_le_one hc).mp (hb2.trans hu.le)
  refine (finite_error hm hp (show cutDepth m + 1 ≤ m by omega) hb3 d).trans ?_
  apply add_le_add le_rfl
  exact (mul_le_mul hb2 hb1 (shared_nonneg m) (cutoff_nn _)).trans (le_of_eq (by ring))

theorem refined_variation (hm : Mixing) (hp : PairMoment) :
    LogRapid (fun m d => collision (d+m)*totalVariation m d -
      (collision m - overlapLimit (collision m))) := by
  have he : LogRapid (fun m _ => overlapLimit (collision m) - shared m) := by
    apply logRapid_at (l:=id) (overlap_limit_error hm hp) zero_le_one
    · filter_upwards [eventually_gt_atTop 0] with m hm'
      simp only [one_mul,id_eq,scale]
      linarith [log_le_sub_one_of_pos (by positivity : (0:ℝ) < m)]
    filter_upwards with m d
    exact (abs_of_nonneg (show 0 ≤ overlapLimit (collision m) - shared m from
      sub_nonneg.mpr (overlap_le_limit _ m))).le
  intro k
  obtain ⟨A,hA,ha⟩ := uniform_finite hm hp k
  obtain ⟨B,hB,hb⟩ := he k
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb,eventually_ge_atTop 1] with m hx hy h1 d
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast h1
  rw [show collision (d+m)*totalVariation m d - (collision m - overlapLimit (collision m)) =
    observedError m d + (overlapLimit (collision m) - shared m) by unfold observedError; ring]
  apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_nonneg (log_nonneg hm') _)).trans
  rw [add_mul]
  exact add_le_add (hx d) (hy d)

end
end Energy

/-! The entire dependence on the extra depth, up to inverse powers
of log m, is the intercept times a linear function of m/n. -/

namespace Energy
noncomputable section
open Real Filter Topology

lemma logpow_small (k : ℕ) : ∀ᶠ m : ℕ in atTop, log m ^ k ≤ (m:ℝ) := by
  have h : Tendsto (fun x : ℝ => log x ^ k / x) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero
  filter_upwards [eventually_gt_atTop 0,
    (h.comp tendsto_natCast_atTop_atTop).eventually_lt_const zero_lt_one] with m hm ht
  exact (div_le_one (show 0 < (m:ℝ) by positivity)).mp ht.le

theorem normalized_variation (hm : Mixing) (hp : PairMoment) :
    LogRapid (fun m d => slope * ((m:ℝ) - (d+m:ℕ)*totalVariation m d) -
      overlapLimit (collision m) + intercept * (1 - (m:ℝ)/(d+m:ℕ))) := by
  intro k
  obtain ⟨C,hC,hc⟩ := refined_variation hm hp k
  obtain ⟨B,hB,hb⟩ := energy_rapid hm hp k
  obtain ⟨a,b,ha,hb',hh⟩ := projection_law hm hp
  refine ⟨C + |intercept| * b + 2*B, by positivity,?_⟩
  filter_upwards [hc,hh,eventually_ge_atTop 1,logpow_small (k+1)] with m he hv hm1 hs d
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hn : (m:ℝ) ≤ (d+m:ℕ) := by exact_mod_cast Nat.le_add_left m d
  have hn' := zero_lt_one.trans_le (hm'.trans hn)
  have hl := log_nonneg hm'
  have ht (n : ℕ) (h : m ≤ n) :
      |collision n - (slope*n + intercept)| * log m ^ k ≤ B := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl ?_ k) (abs_nonneg _)) (hb n)
    have hm'' := zero_lt_one.trans_le hm'
    linarith [log_le_sub_one_of_pos hm'',(show (m:ℝ) ≤ n by exact_mod_cast h),scale_one n,
      show scale n = (n:ℝ)+1 from rfl]
  have hm0 := ht m le_rfl
  have ht1 : |(collision (d+m) - (slope*(d+m:ℕ) + intercept))*totalVariation m d|
      * log m ^ k ≤ B := by
    rw [abs_mul,abs_of_nonneg (variation_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
      (variation_le_one m d)) (pow_nonneg hl _)).trans (ht _ (Nat.le_add_left m d))
  have ht2 : |intercept * ((m:ℝ)/(d+m:ℕ)-totalVariation m d)| * log m ^ k ≤ |intercept| * b := by
    have hd := hv (d+m) (Nat.le_add_left m d)
    rw [Nat.add_sub_cancel] at hd
    have hg : 0 ≤ a*log m/(d+m:ℕ) := by positivity
    rw [abs_mul,abs_of_nonneg (hg.trans hd.1),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply (mul_le_mul_of_nonneg_right hd.2 (pow_nonneg hl _)).trans
    rw [div_mul_eq_mul_div,mul_assoc,← pow_succ',div_le_iff₀ hn']
    exact mul_le_mul_of_nonneg_left (hs.trans hn) hb'.le
  have ht3 := he d
  rw [← abs_of_nonneg (pow_nonneg hl k),← abs_mul] at ht1 ht2 ht3 ⊢
  rw [← abs_of_nonneg (pow_nonneg hl k),← abs_mul] at hm0
  rw [abs_le] at ht1 ht2 ht3 hm0 ⊢
  constructor <;> linarith only [ht1,ht2,ht3,hm0]

end
end Energy
