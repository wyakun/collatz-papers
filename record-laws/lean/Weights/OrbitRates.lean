module

public import Weights.PathSeries
public import Weights.SlowDimension
public import Histories.Fixed

/-! Slopes of ordinary orbits and the gap below the rate of the fixed point. -/

@[expose] public section

namespace Collatz.Weights

open B2 Rates Histories Finset Function Real Filter MeasureTheory
open scoped ENNReal Topology Classical

noncomputable section

variable {z : Ω} {x n m k j r : ℕ} {c b : ℝ}

lemma return_decrement (hz : z ∈ remains 0) (ha : address z = x)
    (hr : Returns x m r) (hn : m ≤ n) :
    X z (n+r) = X z n - Histories.cost r (U^[m] x) := by
  have hc : Histories.cost (n+r) x = Histories.cost n x + Histories.cost r (U^[m] x) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show m+k+r=m+r+k by omega,cost_add (m+r),hr.eq,cost_add m r,cost_add m k]
    ring
  rw [integer_energy hz ha,integer_energy hz ha,(hr.later hn).eq,hc]
  ring

theorem return_rate (hz : z ∈ remains 0) (ha : address z = x)
    (hr : Returns x m r) :
    Tendsto (fun n : ℕ => X z n / n) atTop (𝓝 (-Histories.cost r (U^[m] x) / r)) := by
  let v := -Histories.cost r (U^[m] x) / r
  let f (i : ℕ) := |X z i - i*v|
  have h := hr.1
  obtain ⟨a,_,he⟩ := exists_max_image (range (m+r)) f ⟨0,mem_range.mpr (by omega)⟩
  have hb (n : ℕ) : f n ≤ f a := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hk : n < m+r
      · exact he _ (mem_range.mpr hk)
      have hi := ih (n-r) (by omega)
      have hv : (r:ℝ)*v = -Histories.cost r (U^[m] x) := by
        unfold v
        field_simp
      have hd : f n = f (n-r) := by
        have hg := return_decrement hz ha hr (show m ≤ n-r by omega)
        rw [Nat.sub_add_cancel (by omega)] at hg
        unfold f
        congr 1
        rw [hg,Nat.cast_sub (by omega)]
        linarith only [hv]
      exact hd.trans_le hi
  apply log_squeeze v (-(f a)) 0 (f a) 0 tendsto_natCast_atTop_atTop
  apply Eventually.of_forall
  intro n
  have hh := abs_le.mp (show |X z n - n*v| ≤ f a from hb n)
  constructor <;> linarith

theorem cyclic_slope (hz : z ∈ remains 0) (ha : address z = x) (hc : Cyclic x) :
    ∃ v : ℝ, v < 0 ∧ Tendsto (fun n : ℕ => X z n / n) atTop (𝓝 v) := by
  obtain ⟨m,hr⟩ := hc.returns
  have hx := ((integer_tree x).mp ⟨z,hz,ha⟩).odd
  exact ⟨_,div_neg_of_neg_of_pos (neg_neg_of_pos (cost_pos (odd_iter hx m) hr.1))
    (by exact_mod_cast hr.1),return_rate hz ha hr⟩

theorem near_zero_sub : nearGain 0 ⊆ upperGain := by
  rintro _ ⟨z,⟨hz,hf⟩,rfl⟩
  refine ⟨z,⟨hz,fun b hb => ?_⟩,rfl⟩
  have hp := p_bias.1
  have h := (isLittleO_log_rpow_atTop (zero_lt_one : (0:ℝ)<1)).bound (mul_pos hb hp)
  have hf' := (tendsto_atTop_add_const_right atTop 1
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually h
  refine (hf.and_eventually (hf'.and (eventually_ge_atTop 1))).mono ?_
  rintro n ⟨hn,he,h1⟩
  have hu : (1:ℝ) ≤ n := by exact_mod_cast h1
  have hv := log_nonneg (by simp : (1:ℝ) ≤ n+1)
  simp only [Real.norm_eq_abs,rpow_one,abs_of_nonneg hv,abs_of_pos (show 0 < (n:ℝ)+1 by positivity)] at he
  have hl : allowance n ≤ b*n := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<2*p)).mpr
    linarith only [he,mul_le_mul_of_nonneg_left hu (mul_pos hb hp).le]
  linarith only [hn,hl]

theorem upperGain_integer (x : ℕ) :
    (x:Two) ∈ upperGain ↔ Permanent x ∧ Escapes x := by
  constructor
  · rw [upperGain_eq]
    rintro ⟨z,⟨hz,hs⟩,ha⟩
    refine ⟨(integer_tree x).mp ⟨z,hz,ha⟩,?_⟩
    by_contra h
    obtain ⟨v,hv,ht⟩ := cyclic_slope hz ha (not_escape_iff.mp h)
    exact hv.not_ge (ht.limsup_eq ▸ hs)
  rintro ⟨hp,he⟩
  obtain ⟨z,hz,ha⟩ := (integer_tree x).mpr hp
  exact near_zero_sub (finiteGain_sub ⟨z,⟨hz,(integer_sum hz ha he).summable⟩,ha⟩)

theorem finiteGain_integer (x : ℕ) :
    (x:Two) ∈ finiteGainSum ↔ Permanent x ∧ Escapes x := by
  constructor
  · exact fun h => (upperGain_integer x).mp (near_zero_sub (finiteGain_sub h))
  rintro ⟨hp,he⟩
  obtain ⟨z,hz,ha⟩ := (integer_tree x).mpr hp
  exact ⟨z,⟨hz,(integer_sum hz ha he).summable⟩,ha⟩

theorem near_zero_integer (x : ℕ) :
    (x:Two) ∈ nearGain 0 ↔ Permanent x ∧ Escapes x :=
  ⟨fun h => (upperGain_integer x).mp (near_zero_sub h),
   fun h => finiteGain_sub ((finiteGain_integer x).mpr h)⟩

theorem complement_integer (x : ℕ) :
    (x:Two) ∈ tree \ upperGain ↔ Permanent x ∧ Cyclic x := by
  simp only [Set.mem_sdiff,integer_tree,upperGain_integer,← not_escape_iff]
  tauto

lemma integer_floor (hz : z ∈ remains 0) (ha : address z = x) {u : ℕ}
    (hu : 0 < u) (h : ∀ j : ℕ, u ≤ U^[j] x) :
    -Histories.toll u ≤ liminf (fun n : ℕ => X z n / n) atTop := by
  have hu' : ∀ᶠ n : ℕ in atTop, X z n / n ≤ log 3 := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_le_iff₀ (show 0 < (n:ℝ) by positivity),X]
    linarith only [mul_nonneg (Nat.cast_nonneg (stamp z n)) log2pos.le]
  have hv : Tendsto (fun n : ℕ => -Histories.toll u - log x / n) atTop (𝓝 (-Histories.toll u)) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := -Histories.toll u)).sub
      ((tendsto_const_nhds (x := log x)).div_atTop tendsto_natCast_atTop_atTop)
  refine hv.liminf_eq.ge.trans (liminf_le_liminf ?_ hv.isBoundedUnder_ge
    (isBoundedUnder_of_eventually_le hu').isCoboundedUnder_ge)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc : Histories.cost n x ≤ n*Histories.toll u := by
    have hl : Histories.cost n x ≤ ∑ _ ∈ range n, Histories.toll u :=
      sum_le_sum fun i _ => Histories.toll_anti hu (h i)
    simpa using hl
  have hp : 1 ≤ (U^[n] x:ℝ) := by exact_mod_cast hu.trans_le (h n)
  rw [integer_energy hz ha]
  field_simp
  linarith only [hc,log_nonneg hp]

theorem integer_other (hz : z ∈ remains 0) (ha : address z = x) (hx : x ≠ 1) :
    log (9/10) ≤ liminf (fun n : ℕ => X z n / n) atTop := by
  have hw := (integer_tree x).mp ⟨z,hz,ha⟩
  rw [show log (9/10) = -Histories.toll 3 by rw [Histories.toll,← log_inv]; norm_num]
  apply integer_floor hz ha (by decide)
  intro j
  have : U^[j] x ≠ 1 := fun h => hx (permanent_hits_one hw h)
  have ho := odd_iter hw.odd j
  omega

theorem one_rate (hz : z ∈ remains 0) (ha : address z = (1:ℕ)) (n : ℕ) :
    X z n = (n:ℝ)*log (3/4) := by
  rw [integer_energy hz ha,Histories.fixed n,cost_one,toll_one,show log (3/4) = -log (4/3) by
    rw [← log_inv]; norm_num]
  ring

theorem slowest_no_integer (x : ℕ) : (x:Two) ∉ Clock.slowest := by
  rintro ⟨z,⟨hz,he⟩,ha⟩
  have hw := (integer_tree x).mp ⟨z,hz,ha⟩
  have hl := integer_floor hz ha (by decide : 0<1) (fun j => nat_pos (odd_iter hw.odd j))
  rw [he,toll_one,log_div (by norm_num) (by norm_num),show (4:ℝ)=2^2 by norm_num,log_pow] at hl
  unfold Slow.minimalRate at hl
  norm_num at hl
  linarith only [hl,log2pos]

end
end Collatz.Weights
