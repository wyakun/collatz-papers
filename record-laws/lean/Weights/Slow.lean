module

public import Weights.AllDepths
public import Weights.Levels

/-! The lowest possible gain per odd step is attained by the 2-adic
integer 15/431. Every completed prefix has positive uniform advantage. -/

@[expose] public section

namespace Collatz.Weights
namespace Slow

open Histories B2 Function Finset Clock
open scoped Classical

noncomputable section

variable {x y s n t k m a b q d r i : ℕ}

open Filter Real
open scoped Topology

lemma norm431 : ‖(431:Two)‖ = 1 := by
  exact (PadicInt.norm_natCast_eq_one_iff (p := 2) (n := 431)).mpr (by decide)

def point : Two :=
  ((PadicInt.isUnit_iff.mpr norm431).unit⁻¹ : Twoˣ).val * 15

lemma point_eq : 431*point = 15 := by
  unfold point
  rw [← mul_assoc, (PadicInt.isUnit_iff.mpr norm431).mul_val_inv,one_mul]

lemma point_bits (h : 431*x = 15 + 2^n*d) :
    bits x n = takeBits n (parity point) := by
  apply Eq.symm
  apply (address_nat _ _ _).mp
  rw [address_parity,dist_comm,dist_eq_norm]
  have he : (431:Two)*x = 15+2^n*d := by exact_mod_cast h
  have hv : ‖(431:Two)*((x:Two)-point)‖ ≤ rad n := by
    rw [mul_sub,point_eq,he,add_sub_cancel_left,norm_mul]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (PadicInt.norm_le_one _))
    exact le_of_eq (by simpa only [rad,Nat.cast_ofNat,zpow_neg,zpow_natCast,inv_pow] using
      PadicInt.norm_p_pow (p := 2) n)
  rwa [norm_mul,norm431,one_mul] at hv

lemma block_record (h : 431*x = 15 + 2^(9*(q+1)+2+i+1)*d) :
    Win (4*(q+1)+1) x ∧ Histories.margin (4*(q+1)+1) x = 5/27 := by
  have hv := sharp_word (q := q+1) (by decide : 0 ≤ 3) (block_odd h)
    (by simpa [longWord] using extreme_bits h)
  simpa [toll,show ¬ (4*(q+1)+1<5) by omega] using hv

theorem point_boundary (q : ℕ) :
    parity point ∈ hit (4*(q+1)+1) (5/27) (9*(q+1)+2) := by
  obtain ⟨x,d,h⟩ := align (9*(q+1)+2+0+1)
  obtain ⟨hw,hm⟩ := block_record (q := q) (i := 0) h
  have hv := (blocks (q := q+1) (i := 0) h).1
  apply (hit_iff (n := 4*(q+1)+1) (S := 9*(q+1)+2) (by omega) (point_bits h) (by omega)).mpr
  refine ⟨(Energy.threshold (retained_iff.mpr hw)).mp ?_,hv⟩
  rw [margin_eq,hm]

theorem point_survives : parity point ∈ remains (5/27) := by
  apply Set.mem_iInter.mpr
  intro n
  exact run_mono (Nat.succ_pos _) (by omega : n+1 ≤ 4*(n+1)+1) le_rfl
    (show parity point ∈ run _ _ from ⟨_,point_boundary n⟩)

theorem point_time (q : ℕ) : stamp (parity point) (4*(q+1)+1) = 9*(q+1)+2 :=
  hit_unique (by omega) (stamp_hit point_survives (by norm_num) (by omega)) (point_boundary q)

theorem point_advantage {c : ℝ} (hn : 5 ≤ n) :
    parity point ∈ run n c → c ≤ 5/27 := by
  intro h
  have hh : parity point ∈ run 5 c := run_mono (by decide) hn le_rfl h
  obtain ⟨S,hs⟩ := hh
  have ht : S = 11 := hit_unique (by decide : 0 < 5) hs (point_boundary 0)
  subst S
  obtain ⟨x,d,hx⟩ := align (9*(0+1)+2+0+1)
  obtain ⟨hw,hm⟩ := block_record (q := 0) (i := 0) hx
  have hg := ((hit_iff (by decide : 0 < 5) (point_bits hx) (by decide : 11 < 12)).mp hs).1
  have hv := (Energy.threshold (retained_iff.mpr hw)).mpr hg
  rw [margin_eq,hm] at hv
  exact hv

theorem advantage_exact {c : ℝ} (hn : 5 ≤ n) :
    parity point ∈ run n c ↔ c ≤ 5/27 := by
  refine ⟨point_advantage hn,fun h => ?_⟩
  exact run_mono (by omega) (by omega : n ≤ 4*(n+1)+1) h ⟨_,point_boundary n⟩

lemma time_agrees (h : 431*x = 15 + 2^(9*(q+1)+2+1)*d)
    (hn : 0 < n) (hle : n < 4*(q+1)+1) :
    dur n x = stamp (parity point) n := by
  have hc : (0:ℝ) ≤ 5/27 := by norm_num
  have hu := stamps_strict point_survives hc hn hle
  rw [point_time] at hu
  exact ((hit_iff hn (point_bits h) (Nat.lt_succ_of_lt hu)).mp
    (stamp_hit point_survives hc hn)).2

theorem point_pattern (q : ℕ) :
    stamp (parity point) (4*q+1) = 9*q+2 ∧
    stamp (parity point) (4*q+2) = 9*q+4 ∧
    stamp (parity point) (4*q+3) = 9*q+5 ∧
    stamp (parity point) (4*q+4) = 9*q+7 := by
  obtain ⟨x,d,h⟩ := align (9*(q+1)+2+1)
  rw [← time_agrees h (by omega : 0<4*q+1) (by omega),
    ← time_agrees h (by omega : 0<4*q+2) (by omega),
    ← time_agrees h (by omega : 0<4*q+3) (by omega),
    ← time_agrees h (by omega : 0<4*q+4) (by omega)]
  rw [show 9*(q+1)+2=9*q+2+(9+0) by omega] at h
  obtain ⟨ht,hy⟩ := blocks (q := q) (i := 9+0) h
  obtain ⟨e₁,e₂,e₃,_,_,_⟩ := four_gaps (n := 4*q+1) (i := 0) hy
  rw [after (4*q+3),after (4*q+2),after (4*q+1),ht,e₃,e₂,e₁]
  exact ⟨rfl,rfl,rfl,rfl⟩

def minimalRate : ℝ := log 3 - 9/4 * log 2

theorem minimal_neg : minimalRate < 0 := by
  have he : log ((3:ℝ)^4) < log ((2:ℝ)^9) := log_lt_log (by positivity) (by norm_num)
  rw [log_pow, log_pow] at he
  unfold minimalRate
  norm_num at he
  linarith

theorem all_times {z : Ω} (hz : z ∈ remains 0) (hn : 0 < n) :
    4*stamp z n < 9*n := by
  obtain ⟨x,hx,he,_⟩ := hit_label hn le_rfl (stamp_hit hz le_rfl hn)
  rw [← he]
  exact sharp_duration (mem_labels.mp (mem_selected.mp hx).1).1

theorem rate_floor {z : Ω} (hz : z ∈ remains 0) (hn : 0 < n) :
    minimalRate * n < X z n := by
  have hv : 4*(stamp z n:ℝ) < 9*n := by exact_mod_cast all_times hz hn
  rw [minimalRate,X]
  linarith only [mul_lt_mul_of_pos_right hv log2pos]

theorem point_time_lower (hn : 0 < n) : 9*n ≤ 4*stamp (parity point) n + 8 := by
  let q := (n-1)/4
  obtain ⟨h1,h2,h3,h4⟩ := point_pattern q
  have ht : n=4*q+1 ∨ n=4*q+2 ∨ n=4*q+3 ∨ n=4*q+4 := by unfold q; omega
  rcases ht with e|e|e|e <;> rw [e] <;> omega

theorem point_rate :
    Tendsto (fun n : ℕ => X (parity point) n / n) atTop (𝓝 minimalRate) := by
  have hu := (tendsto_const_nhds (x := minimalRate)).add
    (tendsto_const_div_atTop_nhds_zero_nat (2*log 2))
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 0] with n hn
    apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
    exact (rate_floor (remains_zero point_survives (by norm_num)) hn).le
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hv : 9*(n:ℝ) ≤ 4*stamp (parity point) n + 8 := by exact_mod_cast point_time_lower hn
  rw [div_le_iff₀ hn',add_mul,div_mul_cancel₀ _ hn'.ne',minimalRate,X]
  linarith only [mul_le_mul_of_nonneg_right hv log2pos.le]

theorem minimal_level : point ∈ rateLevel minimalRate (5/27) :=
  ⟨parity point,⟨point_survives,point_rate⟩,address_parity point⟩

theorem least_rate {a c : ℝ} (hc : 0 ≤ c) (h : (rateLevel a c).Nonempty) :
    minimalRate ≤ a := by
  obtain ⟨_,z,⟨hz,ht⟩,_⟩ := h
  apply ge_of_tendsto ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ)<n)).mpr
  exact (rate_floor (remains_zero hz hc) hn).le

theorem min_rate : IsLeast {a | (rateLevel a (5/27)).Nonempty} minimalRate :=
  ⟨⟨_,minimal_level⟩,fun _ h => least_rate (by norm_num : (0:ℝ)≤5/27) h⟩

theorem loss_range {b : ℝ} : (largeLoss b).Nonempty ↔ b < -minimalRate := by
  constructor
  · rintro ⟨_,z,⟨hz,h⟩,_⟩
    obtain ⟨n,hn,he⟩ := frequently_atTop.mp h 1
    have hr := (rate_floor hz hn).trans_le he
    rw [← neg_mul] at hr
    have hs := lt_of_mul_lt_mul_right hr (by positivity)
    linarith
  intro hb
  refine ⟨point,parity point,⟨remains_zero point_survives (by norm_num),?_⟩,address_parity point⟩
  apply Eventually.frequently
  filter_upwards [point_rate.eventually_lt_const (by linarith : minimalRate < -b),
    eventually_gt_atTop 0] with n hn hp
  rw [← neg_mul]
  exact ((div_lt_iff₀ (by exact_mod_cast hp : (0:ℝ)<n)).mp hn).le

lemma point_not_nat (n : ℕ) : point ≠ (n:Two) := by
  intro he
  have h := point_eq
  rw [he] at h
  have h' : 431*n=15 := by exact_mod_cast h
  omega

theorem duration_attained (q : ℕ) :
    ∃ x ∈ labels (4*q+1), dur (4*q+1) x = 9*q+2 ∧
      5/27 ≤ Histories.margin (4*q+1) x := by
  have h := stamp_hit point_survives (by norm_num) (by omega : 0 < 4*q+1)
  obtain ⟨x,hx,he,_⟩ := hit_label (by omega) (by norm_num) h
  exact ⟨x,(mem_selected.mp hx).1,he.trans (point_pattern q).1,(mem_selected.mp hx).2⟩

theorem maximal_repeated {z : Ω} (hz : z ∈ remains 0) :
    (∃ᶠ q : ℕ in atTop, stamp z (4*q+1) = 9*q+2) ↔ z = parity point := by
  constructor
  · intro h
    funext i
    obtain ⟨q,hq,he⟩ := frequently_atTop.mp h i
    have hn : 0 < 4*q+1 := by omega
    have h₁ := stamp_hit hz le_rfl hn
    have h₂ := stamp_hit (remains_zero point_survives (by norm_num)) le_rfl hn
    rw [he] at h₁
    rw [(point_pattern q).1] at h₂
    obtain ⟨x,hx,hd,hb⟩ := hit_label hn le_rfl h₁
    obtain ⟨y,hy,ht,ha⟩ := hit_label hn le_rfl h₂
    have hu := (only_one q).unique
      (show x ∈ labels (4*q+1) ∧ dur (4*q+1) x = 9*q+2 from ⟨(mem_selected.mp hx).1,hd⟩)
      (show y ∈ labels (4*q+1) ∧ dur (4*q+1) y = 9*q+2 from ⟨(mem_selected.mp hy).1,ht⟩)
    subst y
    change takeBits _ z = bits x _ at hb
    change takeBits _ _ = bits x _ at ha
    exact congrFun (hb.trans ha.symm) ⟨i,by omega⟩
  rintro rfl
  exact (Eventually.of_forall fun q => (point_pattern q).1).frequently

end
end Slow
end Collatz.Weights
