module

public import Weights.Levels
public import Weights.Geometry

/-! Two extremal cases of the all-ones path. At maximal gain
the frequent threshold is a single point in the 2-adics. In the
short witness exactly one column fails every first cutoff. -/

@[expose] public section

namespace Collatz.Weights

open B2 Histories Rates MeasureTheory ProbabilityTheory
open Finset Filter Real
open scoped Topology ENNReal NNReal Classical

noncomputable section

variable {q s c : ℝ} {z : Ω} {n : ℕ}

open Function

lemma full_ones {w : Bits n} {j : ℕ} (hj : j ≤ n) (h : ones w j = j)
    (i : ℕ) (hi : i < j) : w ⟨i,hi.trans_le hj⟩ = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [ones_succ w hj] at h
    have hb := ones_le w (Nat.le_of_succ_le hj)
    cases he : w ⟨j,hj⟩
    · rw [he] at h
      simp at h
      omega
    by_cases e : i = j
    · subst i
      exact he
    apply ih (Nat.le_of_succ_le hj) _ (by omega)
    rw [he] at h
    simp_all

theorem address_ones : address (fun _ => true) = -1 := by
  apply dist_eq_zero.mp
  apply le_antisymm _ dist_nonneg
  apply ge_of_tendsto rad_limit
  refine Eventually.of_forall fun n => ultra (y := (onesStart n:Two)) ?_ ?_
  · apply (address_nat _ _ _).mpr
    ext i
    have h := (ones_eq n).trans (Nat.mul_one _).symm
    change true = decide (T^[i.val] (onesStart n)%2=1)
    simp only [ones_run_bits h i.isLt.le, decide_true]
  have e : (onesStart n:Two)+1 = (2:Two)^(n+1) := by exact_mod_cast ones_eq n
  rw [dist_eq_norm,sub_neg_eq_add,e]
  apply le_trans _ (rad_anti (Nat.le_succ n))
  exact le_of_eq (by simpa only [rad,Nat.cast_ofNat,zpow_neg,zpow_natCast,inv_pow] using
    PadicInt.norm_p_pow (p := 2) (n+1))

lemma stamp_at_max (hz : z ∈ remains 0) (hn : 0 < n)
    (he : Weights.rate 1 * n ≤ X z n) : stamp z n = n := by
  have hb := (stamp_range hz le_rfl hn).1
  rw [X,Weights.rate,div_one] at he
  have hl : (stamp z n:ℝ) ≤ n := le_of_mul_le_mul_right (by linarith only [he]) log2pos
  exact le_antisymm (by exact_mod_cast hl) hb

theorem maximal_singleton : largeGain (Weights.rate 1) = {(-1 : Two)} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨z,⟨hz,h⟩,rfl⟩
    have he : z = fun _ => true := by
      ext i
      obtain ⟨n,hn,hg⟩ := frequently_atTop.mp h (i+1)
      have hp : 0 < n := by omega
      have hv : count (takeBits (stamp z n) z) = n := (stamp_hit hz le_rfl hp).1.1
      rw [stamp_at_max hz hp hg] at hv
      exact full_ones le_rfl hv i hn
    rw [he]
    exact address_ones
  refine Set.singleton_subset_iff.mpr ?_
  rw [← address_ones]
  have hz : (fun _ => true) ∈ remains (1/3) :=
    Set.mem_iInter.mpr fun n => ⟨n+1,all_true_hit (Nat.succ_pos n)⟩
  refine ⟨_,⟨remains_zero hz (by norm_num),Eventually.frequently ?_⟩,rfl⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := hit_unique hn (stamp_hit hz (by norm_num) hn) (all_true_hit hn)
  rw [Weights.rate,div_one,X,h]
  exact le_of_eq (by ring)

theorem endpoint_eq : Weights.rate 1 = log (3/2) := by
  rw [Weights.rate, div_one, Real.log_div (by norm_num) (by norm_num)]

theorem all_ones_gain (v : ℝ) (hv : v ≤ log (3/2)) :
    address (fun _ => true) ∈ largeGain v := by
  rw [← endpoint_eq] at hv
  have hz : (fun _ => true) ∈ remains (1/3) :=
    Set.mem_iInter.mpr fun n => ⟨n+1,all_true_hit (Nat.succ_pos n)⟩
  refine ⟨_,⟨remains_zero hz (by norm_num),?_⟩,rfl⟩
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := hit_unique hn (stamp_hit hz (by norm_num) hn) (all_true_hit hn)
  apply (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n : (0:ℝ) ≤ _)).trans
  rw [X,h,Weights.rate,div_one]
  exact le_of_eq (by ring)

theorem gain_nonempty_iff (v : ℝ) : (largeGain v).Nonempty ↔ v ≤ log (3/2) := by
  constructor
  · intro h
    by_contra! hu
    rw [← endpoint_eq] at hu
    exact h.ne_empty (gain_empty hu)
  intro h
  exact ⟨_,all_ones_gain _ h⟩

namespace Grid

theorem last_column_value :
    table 13 (target (mod12-1) 0) = ((3:ℝ)/2)^13 - 1 := by
  have hs := (ones_eq 13).trans (Nat.mul_one _).symm
  have hv := (ones_data hs).2.2
  have hw : Collatz.U^[13] (onesStart 13) = 3188645 :=
    Nat.add_right_cancel (hv.trans (by decide : 2*3^13*1=3188645+1))
  have h : target (mod12-1) 0 ≡ Collatz.U^[13] (onesStart 13) [MOD 3^13] :=
    (show target (mod12-1) 0 ≡ 3188645 [MOD 3^13] by decide).trans (hw.symm ▸ Nat.ModEq.refl _)
  exact (table_period h).trans (((ones_win (by decide : 0 < 13)).2.1).symm.trans (ones_bias hs))

lemma last_size {x : ℕ} (hx : (x:ℝ) = 2^44 * ((3/2)^13-1)) :
    197120 * cutoff ≤ x * divAt 1 := by
  have h : (197120:ℝ) * 17592186044416 ≤ (x:ℝ) * 1024 := by rw [hx]; norm_num
  rw [show divAt 1 = 1024 by decide,show cutoff = 17592186044416 by decide]
  exact_mod_cast h

lemma last_size_table (r : ℕ) (hr : table 13 (target r 0) = ((3:ℝ)/2)^13 - 1) :
    197120 * cutoff ≤ threshold r 0 := by
  have hv := pre_exact le_rfl (target r 0)
  rw [hr] at hv
  exact last_size hv

theorem last_column_empty {i : ℕ} (hi : i ≤ 1152) :
    ¬ active i (mod12-1) 0 := by
  have hc : wall i ≤ 197120 := (wall_mono.monotone hi).trans (by decide)
  apply not_lt.mpr
  apply (Nat.mul_le_mul_right cutoff hc).trans
  exact last_size_table (mod12-1) last_column_value

/-- A single gap larger than one puts a uniform gap below the maximal intercept. -/
lemma table_second {y : ℕ} (hy : ¬ 3^(n+1) ∣ y+1) :
    table (n+1) y ≤ 5/4*(3/2:ℝ)^n - 1 := by
  induction n generalizing y with
  | zero =>
    rw [table]
    apply sup'_le
    intro a _
    rw [entry]
    split
    · rename_i h
      have hv := (legal_step h).2
      have ha : 2 ≤ a := by
        by_contra! he
        have := h.1
        have hh : a = 1 := by omega
        subst a
        rw [pow_one] at hv hy
        omega
      rw [up,table]
      have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) ha
      rw [div_le_iff₀ (by positivity),pow_zero]
      linarith only [hu]
    norm_num
  | succ n ih =>
    have hm : 1 ≤ (3/2:ℝ)^n := one_le_pow₀ (by norm_num)
    rw [table]
    apply sup'_le
    intro a _
    rw [entry]
    split
    · rename_i h
      obtain ⟨hp,hv⟩ := legal_step h
      by_cases e : a = 1
      · subst a
        have hu : ¬ 3^(n+1) ∣ prev y 1+1 := by
          intro h'
          apply hy
          apply ((by decide : Nat.Coprime 3 2).pow_left _).dvd_of_dvd_mul_left
          rw [pow_one] at hv
          rw [pow_succ',show 2*(y+1) = 3*(prev y 1+1) by omega]
          exact Nat.mul_dvd_mul_left _ h'
        rw [up,pow_one,pow_succ]
        linarith only [ih hu]
      have ha : 2 ≤ a := by have := h.1; omega
      have hu : (2:ℝ)^2 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
      rw [up]
      refine (div_le_div_of_nonneg_left ?_ (by positivity) hu).trans ?_
      · linarith [table_nn (n+1) (prev y a)]
      have hb := table_bound hp (n+1)
      rw [pow_succ (3/2:ℝ)] at hb ⊢
      linarith only [hm,hb]
    rw [pow_succ]
    linarith

lemma other_final {r : ℕ} (hr : r < mod12) (hne : r ≠ mod12-1) :
    ¬ 3^13 ∣ target r 0 + 1 := by
  rw [target_zero']
  intro hu
  have hs : 2*half (3*r+1)+2 ≡ (3*r+1)+2 [MOD modulus] :=
    (half_spec _).add_right 2
  have hv : modulus ∣ 2*half (3*r+1)+2 := by
    rw [← Nat.mul_succ]
    exact dvd_mul_of_dvd_right hu _
  have h := (hs.dvd_iff (dvd_refl _)).mp hv
  have hn : r+1 < mod12 := by omega
  have lt : 3*r+1+2 < modulus := by
    rw [show modulus = 1594323 by decide]
    change r+1 < 531441 at hn
    omega
  exact (Nat.le_of_dvd (by omega) h).not_gt lt

lemma upper_size {x : ℕ} (hx : (x:ℝ) ≤ 2^44 * (5/4 * (3/2)^12-1)) :
    x * divAt 1 < wall 1152 * cutoff := by
  have h : (x:ℝ) * 1024 < 197120 * 17592186044416 := by linarith only [hx]
  rw [show divAt 1 = 1024 by decide,show cutoff = 17592186044416 by decide,
    show wall 1152 = 197120 by decide]
  exact_mod_cast h

lemma column_upper {r : ℕ} (hr : r < mod12) (hne : r ≠ mod12-1) : active 1152 r 0 := by
  have he := pre_exact le_rfl (target r 0)
  have hu := table_second (n := 12) (other_final hr hne)
  exact upper_size (he.trans_le (mul_le_mul_of_nonneg_left hu (by positivity)))

lemma inactive_diff {r : ℕ} (h : active 1152 r 0) : r ≠ mod12-1 := by
  intro he
  exact last_column_empty le_rfl (he ▸ h)

theorem active_last_iff {r : ℕ} (hr : r < mod12) :
    active 1152 r 0 ↔ r ≠ mod12-1 :=
  ⟨inactive_diff, column_upper hr⟩

end Grid

end
end Collatz.Weights
