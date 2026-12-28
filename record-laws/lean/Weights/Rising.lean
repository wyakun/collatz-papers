module

public import Weights.Shoulder
public import Weights.Dimension
public import Weights.Gauge

/-! The full dimension of the positive-gain family needs no computer-assisted input. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 Histories MeasureTheory Measure
open scoped ENNReal
variable {n x : ℕ} {z : Ω} {c s : ℝ}

lemma below_tilt : ∃ s : ℝ, theta < s ∧ s < critical ∧ Law s (orderAt s) := by
  obtain ⟨δ,hd,hu,h⟩ := near_transition
  have hs : critical-δ < critical := by linarith
  have hl : theta < critical-δ := by linarith [p_bias.1,critical_eq]
  have ht := h _ le_rfl
  unfold model at ht
  simp only [ite_eq_left hs] at ht
  exact ⟨_,hl,hs,ht⟩

lemma mild_tilt : ∃ s : ℝ, theta < s ∧ Law s (orderAt s) := by
  obtain ⟨s,hs,_,ht⟩ := below_tilt
  exact ⟨s,hs,ht⟩

def tilted (s : ℝ) (n x : ℕ) := price theta ^ dur n x * exp ((s-theta)*logGain n x)

lemma Law.tilted (h : Law s (orderAt s)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∑ x ∈ labels n, Weights.tilted s n x ≤ C*Bridge.decay n := by
  obtain ⟨_,_,C,_,_,hC,he⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [he] with n hn
  apply (mul_le_mul_iff_right₀ (scaleAt_pos s n)).mp
  rw [mul_sum]
  apply le_trans _ (hn.1.2.2.trans_eq (show C*orderAt s n = _ by unfold orderAt; ring))
  rw [Z,selected_zero]
  apply le_of_eq
  apply sum_congr rfl
  intro x _
  rw [Weights.tilted,logGain,reprice s n (dur n x)]
  rw [mul_assoc, mul_assoc]

lemma tilted_stamp (he : dur n x = stamp z n) :
    tilted s n x = price theta ^ stamp z n * exp ((s-theta)*X z n) := by
  rw [tilted,logGain,he,distance,X]
  congr 3
  linear_combination -(stamp z n:ℝ)*slope_log

theorem weighted_null (h : Law s (orderAt s)) {E : Set Two} (g : ℝ≥0∞ → ℝ≥0∞)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (hs : Summable (fun n => w n * Bridge.decay n))
    (hh : ∀ y ∈ E, ∃ z, y = address z ∧ z ∈ remains 0 ∧
      ∃ᶠ n in atTop, g (sizeAt (stamp z n+1)) ≤
        ENNReal.ofReal (w n * (price theta ^ stamp z n * exp ((s-theta)*X z n)))) :
    mkMetric g E = 0 := by
  obtain ⟨C,hC,ht⟩ := h.tilted
  let F (n x : ℕ) := g (sizeAt (dur n x+1)) ≤ ENNReal.ofReal (w n * tilted s n x)
  apply null_patches (α := fun _ => ℕ) g _ (hs.mul_left C)
    (fun n => (labels n).filter (F n)) (fun n x => dur n x+1) (fun n x => bits x (dur n x+1))
  · filter_upwards [eventually_gt_atTop 0] with n hn i hi
    have hl := (mem_filter.mp hi).1
    rw [← selected_zero] at hl
    exact Nat.le_succ_of_le (selected_dur hn hl).1
  · filter_upwards [ht] with n hn
    have hu := mul_le_mul_of_nonneg_left hn (hw n)
    rw [mul_left_comm (w n) C,mul_sum] at hu
    apply le_trans _ (ENNReal.ofReal_le_ofReal hu)
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ w n * tilted s n i from
      mul_nonneg (hw n) (mul_nonneg (price_nn _ _) (exp_pos _).le))]
    apply le_trans _ (sum_le_sum_of_subset (filter_subset (F n) (labels n)))
    exact sum_le_sum fun i hi => (mem_filter.mp hi).2
  intro y hy m
  obtain ⟨z,rfl,hz,hu⟩ := hh _ hy
  obtain ⟨n,hp,hn,hm⟩ := (hu.and_eventually ((eventually_gt_atTop 0).and (eventually_ge_atTop m))).exists
  obtain ⟨x,hx,he,hx'⟩ := hit_label hn le_rfl (stamp_hit hz le_rfl hn)
  rw [selected_zero] at hx
  refine ⟨n,hm,x,mem_filter.mpr ⟨hx,?_⟩,z,he.symm ▸ hx',rfl⟩
  unfold F
  rwa [tilted_stamp he,he]

theorem cheap_null (h : Law s (orderAt s)) {E : Set Two} (g : ℝ≥0∞ → ℝ≥0∞)
    (hh : ∀ y ∈ E, ∃ z, y = address z ∧ z ∈ remains 0 ∧
      ∃ᶠ n in atTop, g (sizeAt (stamp z n+1)) ≤
        ENNReal.ofReal (price theta ^ stamp z n * exp ((s-theta)*X z n))) :
    mkMetric g E = 0 := by
  apply weighted_null h g (fun _ => 1) (fun _ => zero_le_one) (by
    simpa only [one_mul] using Bridge.decay_sum)
  simpa only [one_mul] using hh

def nonnegativeOften := address '' {z | z ∈ remains 0 ∧ ∃ᶠ n in atTop, 0 ≤ X z n}

theorem nonnegative_null : hausdorffMeasure theta nonnegativeOften = 0 := by
  obtain ⟨s,hs,h⟩ := mild_tilt
  apply cheap_null h (fun r => r^theta)
  rintro _ ⟨z,⟨hz,hu⟩,rfl⟩
  refine ⟨z,rfl,hz,hu.mono fun n hn => ?_⟩
  rw [power_cost theta_pos.le,pow_succ]
  apply ENNReal.ofReal_le_ofReal
  exact mul_le_mul_of_nonneg_left ((price_lt theta_pos).le.trans
    (one_le_exp (mul_nonneg (sub_nonneg.mpr hs.le) hn))) (price_nn _ _)

lemma rising_higher (hc : 0 ≤ c) : risingSet c ⊆ nonnegativeOften := by
  rintro _ ⟨z,⟨hz,_,_,he⟩,rfl⟩
  exact ⟨z,⟨Set.mem_iInter.mpr fun i => run_mono (Nat.succ_pos _) le_rfl hc (Set.mem_iInter.mp hz i),(he.mono (fun _ h => h.1.le)).frequently⟩,rfl⟩

theorem rising_dimension : ∃ c : ℝ, 0 < c ∧ dimH (risingSet c) = ENNReal.ofReal theta ∧
    hausdorffMeasure theta (risingSet c) = 0 ∧
    ∀ B ≥ bigB, mkMetric (fine B) (risingSet c) = ∞ ∧ mkMetric (fine B) tree = ∞ := by
  obtain ⟨c,hc,hu,hb⟩ := positive_dimension
  have hn := measure_mono_null (rising_higher hc.le) nonnegative_null
  refine ⟨c,hc,le_antisymm ?_ hu,hn,fun B h => ⟨hb B h,?_⟩⟩
  · rw [ENNReal.ofReal,Real.toNNReal_of_nonneg theta_pos.le]
    exact dimH_le_of_hausdorffMeasure_ne_top (s := risingSet c) (d := ⟨theta,theta_pos.le⟩)
      (hn.trans_ne ENNReal.zero_ne_top)
  apply top_unique
  rw [← hb B h]
  exact measure_mono (rising_sub hc.le)

end
end Collatz.Weights
