module

public import Collatz.Rates.Main

@[expose] public section

/-!
# An endpoint after an earlier descent

Move one block of odd steps from the beginning to the end. Only the
lowest admissible terminal count is used.
-/

namespace Collatz.Rates

open Finset Classical Powers Filter

variable {d t k m n : ℕ} {q : ℝ}

def Recovered (w : Bits t) : Prop := High w ∧ ¬Safe w

private lemma append_lower (hq : Bias q) (hn : m + d = n)
    {P : Bits m → Prop} {R : Bits n → Prop}
    (h : ∀ u v, P u → count v = count u + d → ones v m = count u → R v) :
    q^d * prob q P ≤ prob q R := by
  subst n
  rw [prob, prob, ← E_mul, E_append m d]
  apply E_mono hq
  intro u
  let f := fun v : Bits d => if R (Fin.append u v) then (1:ℝ) else 0
  have hpos : ∀ v ∈ univ, 0 ≤ wt q v * f v := fun v _ =>
    mul_nonneg (wt_pos hq v).le (by dsimp [f]; split <;> norm_num)
  refine le_trans ?_ (single_le_sum hpos (mem_univ (allOdd d)))
  have hc : count (allOdd d) = d := ones_allOdd le_rfl
  by_cases hp : P u
  · have hr := h u (Fin.append u (allOdd d)) hp
      (by rw [count_append, hc]) (ones_append_left _ _ le_rfl)
    simp [f, hp, hr, wt, hc]
  · simpa [hp] using hpos (allOdd d) (mem_univ _)

private lemma recover (hd : 3 ≤ d) (hq : Tilt q)
    (hf : bar t + zeros d ≤ t) (hk : k+1 < stop d t) :
    q^d * mass q d (k+1) t 0 Safe ≤ mass q d k t 0 Recovered := by
  have hd' : 0 < d := by omega
  have ⟨ha,_⟩ := fitted hd' hf hk
  have ⟨hb,_⟩ := fitted hd' hf (show k < stop d t by omega)
  rw [Nat.mul_succ] at ha
  apply append_lower hq.bias (show free d (k+1) t + d = free d k t by omega)
  intro u v hu hv hpre
  have hc := hu.1
  rw [Nat.mul_succ] at hc
  refine ⟨by omega, (high_iff _).mpr (by rw [count_pattern hb]; omega), ?_⟩
  intro hs
  have hp := (safe_suffix hb v).mp hs (free d (k+1) t) (by omega)
  rw [launch, height, hpre] at hp
  have hbound := bar_le t
  have ht : (t:ℝ) = ↑(d*k+zeros d+free d (k+1) t+d : ℕ) := by
    exact_mod_cast (by omega : t = d*k+zeros d+free d (k+1) t+d)
  have he : (bar t:ℝ) = ↑(d*k+count u+d : ℕ) := by
    exact_mod_cast (by omega : bar t = d*k+count u+d)
  rw [ht, he] at hbound
  push_cast at hbound hp
  have hd3 : (3:ℝ) ≤ d := by exact_mod_cast hd
  nlinarith only [hp, hbound, mul_pos (show (0:ℝ) < d by positivity)
    (sub_pos.mpr slope_bounds.2), hd3]

private lemma recover_sum (hd : 3 ≤ d) (hq : Tilt q)
    (hf : bar t + zeros d ≤ t) :
    q^d * ∑ k ∈ range (stop d t), mass q d k t 0 Safe ≤
    ∑ k ∈ range (stop d t), mass q d k t 0 Recovered := by
  generalize hn : stop d t = n
  cases n with
  | zero => simp
  | succ n =>
    have hfit := (fitted (d := d) (k := 0) (by omega) hf (by omega)).1
    have hzero : mass q d 0 t 0 Safe = 0 := by
      apply prob_empty
      intro w hw
      have hp := (safe_suffix hfit w).mp hw.2 0 (Nat.zero_le _)
      rw [height_zero, add_zero, launch, Nat.mul_zero, Nat.zero_add, Nat.cast_zero] at hp
      have hs := slope_bias.1
      have hr := zeros_pos d
      linarith [mul_pos (show (0:ℝ) < zeros d by positivity) hs]
    rw [sum_range_succ', hzero, add_zero, mul_sum, sum_range_succ]
    exact (sum_le_sum (fun i hi => recover hd hq hf
      (show i+1 < stop d t by have := mem_range.mp hi; omega))).trans
        (le_add_of_nonneg_right (mass_nonneg hq _ _ _ _ _))

lemma recovery_probability (hd : 2 ≤ d) (ht : 0 < t) :
    probability d t Recovered = endpoint d t - survival d t := by
  rw [endpoint_as hd ht, survival_as hd ht, eq_sub_iff_add_eq, add_comm]
  unfold probability eventCount
  rw [← add_div, ← Nat.cast_add]
  congr 2
  let A := (block t).filter (fun m => High (wordAt d t m))
  have h := card_filter_add_card_filter_not (s := A) (fun m => Safe (wordAt d t m))
  simp only [A, filter_filter, and_iff_right_of_imp (fun h => Safe.high h ht)] at h
  convert h using 3
  apply filter_congr
  intro x _
  rfl

def Lowest (w : Bits t) : Prop := Recovered w ∧ count w = bar t

theorem lowest_lower {N : ℕ} (hd : 3 ≤ d)
    (hw : Window d (qd d) t N (margin (qd d))) :
    scale (qd d) t * (qd d ^ d * hiLower d (qd d)) ≤ probability d t Lowest := by
  have h0 : 0 < d := by omega
  have hq := tilt_qd hd
  have hr := zeros_pos d
  have hf := hw.fit
  have ht : 0 < t := by omega
  have hs := scale_pos hq t
  have hc := cost_pos hq d
  rw [hiLower,
    mul_left_comm (_ ^ d), ← mul_assoc]
  have hK := stop_le h0 (by omega : bar t ≤ t)
  refine le_trans ?_ (truncated h0 hK Lowest).1
  have hl := mul_le_mul_of_nonneg_left (layers_lower hq h0 hw) (pow_pos hq.bias.1 d).le
  refine (mul_le_mul_of_nonneg_left (hl.trans (recover_sum hd hq hf)) (mul_pos hs hc).le).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hfit := (fitted h0 hf (mem_range.mp hk)).1
  have he := term_lower hq hfit (P := Lowest) (fun _ hu => hu.1.1) (Nat.zero_le t)
  have hw' : mass (qd d) d k t 0 Recovered = mass (qd d) d k t 0 Lowest := by
    apply prob_congr
    intro w
    simp [Slice,Lowest,count_pattern hfit]
    tauto
  rw [hw']
  simpa only [flat_higher hd,one_pow,pow_zero,mul_one] using he

/-- Recovery at the smallest possible terminal count. -/
theorem lowest_recovery (hd : 3 ≤ d) :
    ∀ᶠ t in atTop, (2:ℝ)/2^d * scale (qd d) t * cost d (qd d) *
      margin (qd d)^2 * qd d ^ d / d ≤ probability d t Lowest := by
  filter_upwards [windows_eventually (tilt_qd hd) (qd_lt_slope hd) d] with t ht
  obtain ⟨N,hN⟩ := ht
  refine le_trans (le_of_eq ?_) (lowest_lower hd hN)
  have he : (2:ℝ)/2^d = qd d ^ d := by
    rw [div_eq_iff (by positivity),mul_comm,← mul_pow,qd_equation (by omega)]
  rw [he,hiLower]
  ring


theorem recovery_lower {N : ℕ} (hd : 3 ≤ d)
    (hw : Window d (qd d) t N (margin (qd d))) :
    scale (qd d) t * (qd d ^ d * hiLower d (qd d)) ≤ endpoint d t - survival d t := by
  have h0 : 0 < d := by omega
  have hf := hw.fit
  have hr := zeros_pos d
  rw [← recovery_probability (by omega : 2 ≤ d) (by omega : 0 < t)]
  apply (lowest_lower hd hw).trans
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold eventCount
  apply Nat.cast_le.mpr
  apply card_le_card
  exact monotone_filter_right _ (fun _ _ hx => hx.1)

/-- Both margins refer to the ratio of actual integer counts. -/
theorem higher_separation (hd : 3 ≤ d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ t in atTop, ε ≤ conditional d t ∧ conditional d t ≤ 1 - ε := by
  let a := hiLower d (qd d)
  let b := hiUpper d (qd d)
  have hq := tilt_qd hd
  have ha : 0 < a := hiLower_pos hd
  have hb : 0 < b := hiUpper_pos hq d
  have hq0 := hq.bias.1
  refine ⟨min (a/b) (qd d ^ d * a/b), by positivity, ?_⟩
  filter_upwards [windows_eventually hq (qd_lt_slope hd) d, eventually_ge_atTop 1]
    with t hw ht
  obtain ⟨N, hw⟩ := hw
  have hu := higher_endpoint_upper hd hw.fit
  have he := (higher_survival_lower hd hw).trans
    (probability_bounds (by omega : 2 ≤ d) ht).2.1
  have hp := (mul_pos (scale_pos hq t) ha).trans_le he
  constructor
  · refine (min_le_left _ _).trans ((div_le_div_iff₀ hb hp).mpr ?_)
    exact (mul_le_mul_of_nonneg_left hu ha.le).trans (by
      rw [← mul_assoc, mul_comm a]
      exact mul_le_mul_of_nonneg_right (higher_survival_lower hd hw) hb.le)
  · rw [conditional, le_sub_comm]
    refine (min_le_right _ _).trans ?_
    rw [show 1 - survival d t / endpoint d t =
      (endpoint d t - survival d t) / endpoint d t by rw [sub_div, div_self hp.ne']]
    apply (div_le_div_iff₀ hb hp).mpr
    exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ qd d ^ d * a)).trans (by
      rw [← mul_assoc, mul_comm (qd d ^ d * a)]
      exact mul_le_mul_of_nonneg_right (recovery_lower hd hw) hb.le)

end Collatz.Rates
