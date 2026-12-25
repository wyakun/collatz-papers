module

public import Collatz.Precision.Statements

/-!
# Two estimates for independent mean-two gaps

A vector z stores each gap minus one. Changing the mean to 3 bounds
the upper tail beyond the available bits. Changing it to 15/8 controls
the short-duration event that can obstruct descent.
-/

@[expose] public section

namespace Collatz.Continuation

open Finset Function Rees GapLaw Precision Classical

noncomputable section

abbrev Lists (j : ℕ) := Fin j → ℕ

variable {j m : ℕ} {μ : ℝ}

def duration (z : Lists j) := j + ∑ i, z i

def model (μ : ℝ) (z : Lists j) := (μ⁻¹)^j * (1-μ⁻¹)^(∑ i, z i)

lemma duration_eq (hj : 0 < j) (z : Lists j) : (ofList z).E j = duration z := by
  have h := sum_failures (encode hj z)
  rw [show failures (encode hj z) = z from inverse hj z] at h
  change ∑ i, z i = (ofList z).E j - j at h
  rw [duration,h,Nat.add_sub_of_le (enough z)]

lemma model_product (μ : ℝ) (z : Lists j) :
    model μ z = ∏ i, μ⁻¹ * (1-μ⁻¹)^(z i) := by
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_const,card_univ,Fintype.card_fin,model]

lemma fair (z : Lists j) : model 2 z = 1 / (N (duration z):ℝ) := by
  rw [model,show (1:ℝ)-2⁻¹ = 2⁻¹ by norm_num,← pow_add,← duration,
    N,Nat.cast_pow,Nat.cast_ofNat,inv_pow,one_div]

lemma model_nn (hm : 1 < μ) (z : Lists j) : 0 ≤ model μ z := by
  obtain ⟨h₁,h₂⟩ := inverse_bounds hm
  exact mul_nonneg (pow_nonneg h₁.le _) (pow_nonneg (sub_nonneg.mpr h₂.le) _)

theorem model_sum (hj : 0 < j) (hm : 1 < μ) :
    HasSum (fun z : Lists j => model μ z) 1 := by
  have hd : (Law.geometric μ).Valid (μ-1) j := show 1+(μ-1) ≤ μ by linarith
  have h := geometric_prob hj hm (fun _ => True)
  rw [prob_all (sub_pos.mpr hm) hj hd] at h
  simpa only [model_product,ite_true,mul_one] using h

lemma model_part (hj : 0 < j) (hm : 1 < μ) (S : Finset (Lists j)) :
    ∑ z ∈ S, model μ z ≤ 1 := by
  have h := model_sum hj hm
  exact (h.summable.sum_le_tsum S (fun z _ => model_nn hm z)).trans h.tsum_eq.le

/-- All events on the entire countably infinite space of lists. -/
def ideal (P : Lists j → Prop) := ∑' z, if P z then model 2 z else 0

lemma ideal_sum (hj : 0 < j) (P : Lists j → Prop) :
    HasSum (fun z => if P z then model 2 z else 0) (ideal P) := by
  have h := model_sum hj (by norm_num : (1:ℝ)<2)
  exact (Summable.of_nonneg_of_le
    (fun z => by split; exact model_nn (by norm_num) z; exact le_rfl)
    (fun z => by split; exact le_rfl; exact model_nn (by norm_num) z) h.summable).hasSum

lemma ideal_complement (hj : 0 < j) (P : Lists j → Prop) :
    ideal P + ideal (fun z => ¬ P z) = 1 := by
  exact ((ideal_sum hj P).add (ideal_sum hj (fun z => ¬ P z))).unique
    ((model_sum hj (by norm_num : (1:ℝ)<2)).congr_fun fun z => by by_cases h : P z <;> simp [h])

def short (j m : ℕ) : Finset (Lists j) :=
  (Fintype.piFinset (fun _ : Fin j => range (m+1))).filter fun z => duration z ≤ m

lemma mem_short {z : Lists j} : z ∈ short j m ↔ duration z ≤ m := by
  rw [short,mem_filter,and_iff_right_of_imp]
  intro h
  apply Fintype.mem_piFinset.mpr
  intro i
  have he : z i ≤ ∑ a, z a := single_le_sum (f := z) (fun _ _ => Nat.zero_le _) (mem_univ i)
  rw [mem_range]
  unfold duration at h
  omega

/-- The choice of mean 3 gives a bound uniform for every j ≤ m/4. -/
lemma long_change (h : 4*j ≤ m) (z : Lists j) (hz : m < duration z) :
    model 2 z ≤ (9/10:ℝ)^m * model 3 z := by
  let n := ∑ i, z i
  have hmn : m ≤ j+n := hz.le
  have hc : (2:ℝ)^j * (3/4:ℝ)^(j+n) ≤ (9/10:ℝ)^m := by
    have hp : (2:ℝ)^j ≤ (6/5:ℝ)^m := by
      refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6/5) h)
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    apply le_trans (mul_le_mul hp (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 3/4)
      (by norm_num) hmn) (by positivity) (by positivity))
    rw [← mul_pow,show (6/5:ℝ)*(3/4) = 9/10 by norm_num]
  rw [show model 2 z = (2:ℝ)^j * (3/4:ℝ)^(j+n) * model 3 z by
    change _ ^ j * _ ^ n = _ * _ * (_ ^ j * _ ^ n)
    rw [pow_add,show (2:ℝ)^j * ((3/4:ℝ)^j*(3/4:ℝ)^n) *
      ((3:ℝ)⁻¹^j * (1-3⁻¹)^n) =
      (2*(3/4:ℝ)*3⁻¹)^j * ((3/4:ℝ)*(1-3⁻¹))^n by simp only [mul_pow]; ring]
    norm_num]
  exact mul_le_mul_of_nonneg_right hc (model_nn (by norm_num) z)

/-- Pointwise change of law for unusually short lists. -/
lemma fast_change (z : Lists j) (hz : 8 * duration z ≤ 15*j) :
    model 2 z ≤ (997/1000:ℝ)^j * model (15/8) z := by
  let n := ∑ i, z i
  have hn : 8*n ≤ 7*j := by unfold duration at hz; unfold n; omega
  have hc : (15/16:ℝ)^j * (15/14:ℝ)^n ≤ (997/1000:ℝ)^j := by
    apply le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm j 8,mul_comm n 8]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by norm_num : (1:ℝ) ≤ 15/14) hn) (by positivity)).trans ?_
    rw [pow_mul,pow_mul,pow_mul,← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  rw [show model 2 z = (15/16:ℝ)^j * (15/14:ℝ)^n * model (15/8) z by
    change _ ^ j * _ ^ n = _ * _ * (_ ^ j * _ ^ n)
    rw [show (15/16:ℝ)^j * (15/14:ℝ)^n * ((15/8:ℝ)⁻¹^j * (1-(15/8:ℝ)⁻¹)^n) =
      ((15/16:ℝ)*(15/8:ℝ)⁻¹)^j * ((15/14:ℝ)*(1-(15/8:ℝ)⁻¹))^n by
        simp only [mul_pow]; ring]
    norm_num]
  exact mul_le_mul_of_nonneg_right hc (model_nn (by norm_num) z)

theorem truncate (hj : 0 < j) (h : 4*j ≤ m) (P : Lists j → Prop) :
    ideal P ≤ (∑ z ∈ short j m with P z, model 2 z) + (9/10:ℝ)^m := by
  let S := (short j m).filter P
  let f := fun z => if z ∈ S then model 2 z else 0
  have ht : HasSum f (∑ z ∈ S, model 2 z) := by
    have hv : HasSum f (∑ z ∈ S, f z) :=
      hasSum_sum_of_ne_finset_zero (fun z hz => ite_eq_right hz)
    rwa [sum_congr (s₂ := S) (g := model 2) rfl (fun z hz => show f z = model 2 z from
      ite_eq_left hz)] at hv
  have h₃ := (model_sum hj (by norm_num : (1:ℝ)<3)).mul_left ((9/10:ℝ)^m)
  rw [mul_one] at h₃
  have hsum := ht.add h₃
  have he : ∀ z, (if P z then model 2 z else 0) ≤ f z + (9/10:ℝ)^m * model 3 z := by
    intro z
    have hp : 0 ≤ (9/10:ℝ)^m * model 3 z :=
      mul_nonneg (by positivity) (model_nn (by norm_num) z)
    by_cases hP : P z
    · rw [ite_eq_left hP]
      by_cases hz : z ∈ short j m
      · rw [show f z = model 2 z from ite_eq_left (mem_filter.mpr ⟨hz,hP⟩)]
        exact le_add_of_nonneg_right hp
      rw [show f z = 0 from ite_eq_right (fun e => hz (mem_filter.mp e).1),zero_add]
      exact long_change h z (lt_of_not_ge (mt mem_short.mpr hz))
    rw [ite_eq_right hP,show f z = 0 from ite_eq_right (fun e => hP (mem_filter.mp e).2)]
    exact le_add_of_nonneg_right hp
  exact ((ideal_sum hj P).summable.tsum_le_tsum he hsum.summable).trans hsum.tsum_eq.le

end

end Collatz.Continuation
