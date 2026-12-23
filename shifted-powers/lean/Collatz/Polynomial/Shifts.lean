module

public import Collatz.Polynomial.Moments
public import Collatz.ShiftComparison.SquareOrder

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

open ShiftComparison
variable {d t : ℕ}

lemma weight_minus_one (t : ℕ) : weight (-1) t = t := by
  have h : Agree t (-1) ((2^t*1-1:ℕ):R) := by
    apply Agree.symm
    rw [agree_dvd,Nat.cast_sub (by rw [mul_one]; exact Nat.one_le_pow _ _ (by decide))]
    simp
  have hw : bits (2^t*1-1) t = allOdd t := by
    funext i
    simpa [bits,allOdd] using run_ones_odd (m := 1) (by decide) i.isLt
  rw [weight,word_iff.mpr h,word_nat,hw,count,ones_allOdd le_rfl]

lemma good_minus_one : Admissible (-1) := by
  apply admissible_iff.mpr
  intro j hj
  rw [weight_minus_one]
  exact mul_lt_of_lt_one_right (by positivity) slope_bias.2

lemma freq_minus_one : Frequency (-1) 1 := by
  simpa only [Frequency,weight_minus_one] using trend_id

lemma weight_even (m t : ℕ) : weight ((2*m:ℕ):R) (t+1) = weight (m:R) t := by
  rw [weight,weight,word_nat,word_nat,count,count,ones_bits _ le_rfl,ones_bits _ le_rfl,
    add_comm t,oddCount_add]
  simp [oddCount,T]

lemma weight_minus_two (t : ℕ) : weight (-2) (t+1) = t := by
  let m := 2^t-1
  have h : Agree t (-1) (m:R) := by
    apply Agree.symm
    unfold m
    rw [agree_dvd,Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    simp
  have h' : Agree (t+1) (-2) ((2*m:ℕ):R) := by
    rw [agree_dvd, Nat.cast_mul,Nat.cast_ofNat,pow_succ',show (-2:R)-2*m =
      2*((-1:R)-m) by ring]
    exact mul_dvd_mul_left _ (agree_dvd.mp h)
  rw [weight,word_iff.mpr h',← weight,weight_even,weight,← word_iff.mpr h,← weight,
    weight_minus_one]

lemma freq_minus_two : Frequency (-2) 1 := by
  apply (trend_id.add_const (-1)).congr
  filter_upwards [eventually_ge_atTop 1] with t ht
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0)
  rw [weight_minus_two,Nat.cast_succ]
  ring

lemma fails_minus_two : ¬Admissible (-2) := by
  intro h
  have he := admissible_iff.mp h 1 (by decide)
  rw [weight_minus_two 0,Nat.cast_zero,Nat.cast_one,one_mul] at he
  exact (not_lt_of_ge slope_bias.1.le) he

lemma fails_zero : ¬Admissible 0 := by
  intro h
  have he := admissible_iff.mp h 1 (by decide)
  have hw : weight 0 1 = 0 := by
    simpa using (weight_even 0 0).trans (Nat.eq_zero_of_le_zero (weight_le _ _))
  rw [hw,Nat.cast_zero,Nat.cast_one,one_mul] at he
  exact (not_lt_of_ge slope_bias.1.le) he

/-- Both shift conventions on the integer block. -/
def shifted (d u : ℕ) : ℤ[X] := X^d - C (u:ℤ)

lemma shifted_starts (hd : 2 ≤ d) (u : ℕ) : Starts (shifted d u) :=
  ⟨by rwa [shifted,natDegree_X_pow_sub_C],by
    rw [shifted,leadingCoeff_X_pow_sub_C (by omega)]; exact one_pos⟩

lemma shifted_lift (d u : ℕ) : lift2 (shifted d u) = X^d - C (u:R) := by
  simp [lift2,shifted]

lemma shifted_eval (hd : 2 ≤ d) (u : ℕ) :
    (lift2 (shifted d u)).eval 0 = -(u:R) := by
  simp [shifted_lift,zero_pow (show d ≠ 0 by omega)]

lemma shifted_critical (hd : 2 ≤ d) (u : ℕ) :
    Critical (lift2 (shifted d u)) = {0} := by
  ext a
  have hd' : (d:R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Critical,shifted_lift,derivative_X_pow,hd',show d-1 ≠ 0 by omega]

lemma shifted_mult (hd : 2 ≤ d) (u : ℕ) : mult (lift2 (shifted d u)) 0 = d := by
  apply mult_of_factor (g := 1) (by simp)
  rw [shifted_eval hd,shifted_lift]
  simp

lemma shifted_test (d u t : ℕ) (c : Condition) :
    actual (shifted d u) c t =
      ((#((block t).filter fun m => test c t (m^d-u)) : ℕ) : ℝ)/2^t := by
  have hh (m : ℕ) : ((m:ℤ)^d).toNat = m^d := by rw [← Nat.cast_pow,Int.toNat_natCast]
  simp [actual,mean,shifted,hh]

theorem shifted_one (d : ℕ) :
    actual (shifted d 1) safe = survival d ∧ actual (shifted d 1) high = endpoint d := by
  constructor <;> funext t <;> rw [shifted_test]
  · rfl
  congr 3
  apply filter_congr
  intro m _
  rfl

theorem shifted_two (d : ℕ) :
    actual (shifted d 2) safe = surviveTwo d ∧ actual (shifted d 2) high = endTwo d := by
  constructor <;> funext t <;> rw [shifted_test]
  · rfl
  congr 3
  apply filter_congr
  intro m _
  rfl

lemma shifted_one_regular (hd : 2 ≤ d) :
    (regularSet (lift2 (shifted d 1))).Nonempty := by
  have hf := (shifted_starts hd 1).nonconstant
  obtain ⟨K,c,e,hc⟩ := charts hf 0
  have h : (lift2 (shifted d 1)).eval 0 = -1 := by rw [shifted_eval hd,Nat.cast_one]
  exact hc.exists_regular hf (h.symm ▸ good_minus_one)
    (β := 1) (by rw [h]; exact freq_minus_one) slope_bias.2

lemma shifted_two_regular (hd : 2 ≤ d) :
    (regularSet (lift2 (shifted d 2))).Nonempty := by
  refine ⟨1,?_,?_⟩
  · simp [shifted_critical hd]
  have h : (lift2 (shifted d 2)).eval 1 = -1 := by norm_num [shifted_lift]
  rw [h]
  exact good_minus_one

lemma shifted_two_inactive (hd : 2 ≤ d) : active (lift2 (shifted d 2)) = ∅ := by
  ext x
  simp only [active,Set.mem_ofPred_eq,shifted_critical hd,Set.mem_singleton_iff,
    Set.notMem_empty,iff_false]
  rintro ⟨rfl,h⟩
  rw [shifted_eval hd,Nat.cast_ofNat] at h
  exact fails_minus_two h

lemma threshold_power (d : ℕ) :
    log 2 / d < threshold 1 ↔ qd d < slope := by
  have he : log (2 * qd d) = log 2 / d := by
    rw [twice_qd,log_rpow (by norm_num)]
    ring
  rw [threshold_one,← he,log_lt_log_iff (by rw [twice_qd]; positivity) (by
    have := slope_bias.1; positivity),mul_lt_mul_iff_right₀ (by norm_num)]

theorem shifted_improvement (hd : 2 ≤ d) :
    opt (lift2 (shifted d 1)) (fun _ => 1) < rate 2 ↔ qd d < slope := by
  have h : (lift2 (shifted d 1)).eval 0 = -1 := by rw [shifted_eval hd,Nat.cast_one]
  have he : active (lift2 (shifted d 1)) = {0} := by
    ext x
    simp only [active,Set.mem_ofPred_eq,shifted_critical hd,Set.mem_singleton_iff]
    exact and_iff_left_of_imp (fun hx => by rw [hx,h]; exact good_minus_one)
  have hf : Frequencies (lift2 (shifted d 1)) (fun _ => 1) := by
    intro a ha
    rw [he,Set.mem_singleton_iff] at ha
    rw [ha,h]
    exact freq_minus_one
  rw [strict_improvement (shifted_starts hd 1).nonconstant hf,he]
  simp [kappa,shifted_mult hd,threshold_power d]

theorem shifts_moment (hd : 2 ≤ d) {u : ℕ} (hu : u = 1 ∨ u = 2)
    {z : ℝ} (hz : 0 < z) :
    Tendsto (fun t : ℕ => log (moment (shifted d u) z t) / t) atTop
      (𝓝 (max (fairLog z) (log z - log 2 / d))) := by
  have hb : ∀ a ∈ Critical (lift2 (shifted d u)),
      Frequency ((lift2 (shifted d u)).eval a) 1 := by
    rw [shifted_critical hd]
    intro a ha
    rw [Set.mem_singleton_iff.mp ha,shifted_eval hd]
    rcases hu with rfl|rfl
    · rw [Nat.cast_one]; exact freq_minus_one
    rw [Nat.cast_ofNat]; exact freq_minus_two
  have H := endpoint_moment (shifted_starts hd u) (b := fun _ => 1) hb hz
  simpa [momentRates,shifted_critical hd,kappa,shifted_mult hd,csSup_pair] using H

end

end Collatz.Local
