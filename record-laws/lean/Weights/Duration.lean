module

public import Weights.Run
public import Weights.New

/-! The geometric survival probability and its exact change of variable to a partition function. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates Histories MeasureTheory
open scoped ENNReal
variable {q c u s : ℝ} {n m S : ℕ} {z : Ω}

lemma hit_cyls (n : ℕ) (c : ℝ) (S : ℕ) :
    hit n c S = ⋃ w ∈ wordsAt n S c, cyl (Fin.append w (single true)) := by
  ext z
  change B2.actual n c (takeBits S z) ∧ z S = true ↔ _
  simp only [Set.mem_iUnion,in_wordsAt,cyl,Set.mem_ofPred_eq]
  rw [take_add]
  constructor
  · rintro ⟨ha,hh⟩
    refine ⟨_,ha,?_⟩
    congr 1
    ext i
    fin_cases i
    exact hh
  rintro ⟨w,hw,he⟩
  have hf := congrArg (front S) he
  rw [front_append,front_append] at hf
  have ht := congrFun he (Fin.natAdd S (0 : Fin 1))
  rw [Fin.append_right,Fin.append_right] at ht
  exact ⟨hf.symm ▸ hw,ht⟩

lemma hit_mass (hq : Bias q) (n : ℕ) (c : ℝ) (S : ℕ) :
    (coins hq).real (hit n c S) = q * prob q (B2.actual n c (S := S)) := by
  have hd : (↑(wordsAt n S c) : Set (Bits S)).PairwiseDisjoint
      (fun w => cyl (Fin.append w (single true))) := by
    intro u _ w _ h
    apply Set.disjoint_left.mpr
    intro z hu hw
    have he := congrArg (front S) ((show takeBits _ z = _ from hu).symm.trans hw)
    rw [front_append,front_append] at he
    exact h he
  rw [hit_cyls,measureReal_biUnion_finset hd (fun _ _ => cyl_meas _),prob_actual,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [cyl_mass,wt_append,mul_comm,show wt q (single true) = q by simp [wt,count,single,ones_succ]]

def survive (q c : ℝ) (n : ℕ) :=
  ∑ S ∈ times n c, prob q (B2.actual n c (S := S))

lemma run_mass (hq : Bias q) (hn : 0 < n) (hc : 0 ≤ c) :
    (coins hq).real (run n c) = q*survive q c n := by
  have hd : (↑(times n c) : Set ℕ).PairwiseDisjoint (hit n c) :=
    fun _ _ _ _ h => Set.disjoint_left.mpr fun _ hu hv => h (hit_unique hn hu hv)
  rw [run_times hn hc,measureReal_biUnion_finset hd (fun _ _ => hit.meas _ _ _),survive,mul_sum]
  exact sum_congr rfl fun _ _ => hit_mass _ _ _ _

lemma survive_le (hq : Bias q) (hn : 0 < n) (hc : 0 ≤ c) :
    survive q c n ≤ 1 := by
  have hs : run n c ⊆ cyl (single true) := by
    intro z hz
    change takeBits 1 z = single true
    ext i; fin_cases i; exact run_odd hn hz
  have ht := measureReal_mono (μ := coins hq) hs
  rw [run_mass hq hn hc,cyl_mass,show wt q (single true) = q by simp [wt,count,single,ones_succ]] at ht
  exact le_of_mul_le_mul_left (by rwa [mul_one]) hq.1

lemma survive_mono (hq : Bias q) (hm : 0 < m) (hn : m ≤ n) (hu : 0 ≤ u) (hc : u ≤ c) :
    survive q c n ≤ survive q u m := by
  apply (mul_le_mul_iff_right₀ hq.1).mp
  rw [← run_mass hq hm hu,← run_mass hq (hm.trans_le hn) (hu.trans hc)]
  exact measureReal_mono (run_mono hm hn hc)

lemma survive_nn (hq : Bias q) (c : ℝ) (n : ℕ) : 0 ≤ survive q c n :=
  sum_nonneg fun _ _ => prob_nonneg hq _

lemma survive_tends (hq : Bias q) (hc : 0 ≤ c) :
    Tendsto (survive q c) atTop (𝓝 ((coins hq).real (remains c)/q)) := by
  have hm : Antitone (fun i => run (i+1) c) :=
    fun _ _ h => run_mono (Nat.succ_pos _) (Nat.add_le_add_right h _) le_rfl
  have ht := tendsto_measure_iInter_atTop (μ := coins hq)
    (fun i => (run.meas (i+1) c).nullMeasurableSet) hm ⟨0,measure_ne_top _ _⟩
  have hu := ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).div_const q
  rw [← tendsto_add_atTop_iff_nat 1]
  apply hu.congr'
  refine Eventually.of_forall fun i => ?_
  change (coins hq).real (run (i+1) c) / q = survive q c (i+1)
  rw [run_mass hq (Nat.succ_pos _) hc,mul_div_cancel_left₀ _ hq.1.ne']

def biasOf (s : ℝ) := 1-price s
def normAt (s : ℝ) (n : ℕ) := ((2:ℝ)^s-1)^n

lemma chosen_bias (hs : 0 < s) : Bias (biasOf s) :=
  ⟨sub_pos.mpr (price_lt hs),sub_lt_self _ (price_pos _)⟩

lemma norm_pos (hs : 0 < s) (n : ℕ) : 0 < normAt s n :=
  pow_pos (sub_pos.mpr (one_lt_rpow (by norm_num) hs)) _

lemma wt_norm {w : Bits S} (hw : count w = n) :
    wt (biasOf s) w = normAt s n * price s ^ S := by
  have hn : n ≤ S := hw.ge.trans (count_le _)
  have he : biasOf s = ((2:ℝ)^s-1)*price s := by
    rw [biasOf,sub_mul,price_eq,rpow_neg (by norm_num),mul_inv_cancel₀ (by positivity),one_mul]
  rw [wt,hw,show 1-biasOf s = price s from sub_sub_cancel _ _,he,mul_pow,mul_assoc,← pow_add,
    Nat.add_sub_of_le hn,normAt]

theorem survive_Z (s : ℝ) (hn : 0 < n) (hc : 0 ≤ c) :
    survive (biasOf s) c n = normAt s n * Z s c n := by
  have he := sum_words hn hc (fun S _ => price s ^ S)
  rw [survive,Z,he,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [prob_actual,mul_sum]
  exact sum_congr rfl fun w hw => wt_norm (in_wordsAt.mp hw).1

end
end Collatz.Weights
