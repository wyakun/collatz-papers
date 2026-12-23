module

public import Collatz.Polynomial.Shifts
public import Collatz.Rates.Recovery

@[expose] public section

namespace Collatz.Local

open Filter Topology Polynomial PadicInt Classical Finset
open Collatz Powers Rates

noncomputable section

open Real SquareProfile SquareProfile.Condition FixedPrefix CriticalRate

open ShiftComparison

/-- The third row in the cubic comparison. -/
def cubic : ℤ[X] := C 2 * X^3 - C 3 * X^2

lemma cubic_starts : Starts cubic := by
  have h : (C (3:ℤ) * X^2).natDegree < (C (2:ℤ) * X^3).natDegree := by
    rw [natDegree_C_mul_X_pow _ _ (by decide),natDegree_C_mul_X_pow _ _ (by decide)]
    decide
  constructor
  · rw [cubic,natDegree_sub_eq_left_of_natDegree_lt h,natDegree_C_mul_X_pow _ _ (by decide)]
    decide
  rw [cubic,leadingCoeff_sub_of_degree_lt (degree_lt_degree h),leadingCoeff_C_mul_X_pow]
  decide

lemma cubic_lift : lift2 cubic = C 2 * X^3 - C 3 * X^2 := by
  norm_num [lift2,cubic,map_ofNat]

lemma cubic_critical : Critical (lift2 cubic) = {0,1} := by
  ext a
  change (lift2 cubic).derivative.eval a = 0 ↔ a ∈ ({0,1} : Set R)
  have hd : (lift2 cubic).derivative.eval a = 6 * a * (a-1) := by
    rw [cubic_lift]
    simp
    ring
  rw [hd]
  simp [mul_eq_zero,sub_eq_zero]

lemma cubic_zero : (lift2 cubic).eval 0 = 0 := by simp [cubic_lift]

lemma cubic_one : (lift2 cubic).eval 1 = -1 := by norm_num [cubic_lift]

lemma cubic_simple (a : R) (ha : a ∈ Critical (lift2 cubic)) :
    mult (lift2 cubic) a = 2 := by
  rw [cubic_critical,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl
  · apply mult_of_factor (g := C 2 * X - C 3) (by norm_num)
    rw [cubic_zero,cubic_lift]
    simp
    ring
  apply mult_of_factor (g := C 2 * X + 1) (by norm_num)
  rw [cubic_one,cubic_lift]
  simp [map_ofNat]
  ring

lemma cubic_active : active (lift2 cubic) = {1} := by
  ext a
  simp only [active,Set.mem_ofPred_eq,cubic_critical,Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨h,hg⟩
    rcases h with rfl|rfl
    · rw [cubic_zero] at hg
      exact (fails_zero hg).elim
    rfl
  rintro rfl
  exact ⟨Or.inr rfl,by rw [cubic_one]; exact good_minus_one⟩

lemma cubic_regular : (regularSet (lift2 cubic)).Nonempty := by
  have hf := cubic_starts.nonconstant
  obtain ⟨K,c,e,hc⟩ := charts hf 1
  apply hc.exists_regular hf _ (β := 1) _ slope_bias.2
  · rw [cubic_one]; exact good_minus_one
  rw [cubic_one]; exact freq_minus_one

theorem cubic_limits :
    (∃ P > 0, Tendsto (fun t => actual cubic safe t / survival 2 t) atTop (𝓝 P)) ∧
    (∃ H > 0, Tendsto (fun t => actual cubic high t / endpoint 2 t) atTop (𝓝 H)) := by
  refine ⟨strict_ratio cubic_starts cubic_regular (b := fun _ => 1) ?_ ?_,
    simple_endpoint cubic_starts cubic_simple⟩
  · intro a ha
    rw [cubic_active,Set.mem_singleton_iff] at ha
    rw [ha,cubic_one]
    exact freq_minus_one
  intro a ha
  rw [kappa,cubic_simple a ha.1,Nat.cast_ofNat]
  exact threshold_square

def quotient (p : ℤ[X]) (t : ℕ) := actual p safe t / actual p high t

theorem cubic_orders :
    SameOrder (actual cubic safe) (fun t => exp (-(t:ℝ)*rate 2) / ((t:ℝ)*√(t:ℝ))) ∧
    SameOrder (actual cubic high) (fun t => exp (-(t:ℝ)*rate 2) / √(t:ℝ)) ∧
    SameOrder (quotient cubic) (fun t => 1/(t:ℝ)) := by
  obtain ⟨⟨P,hP,hl⟩,⟨H,hH,hk⟩⟩ := cubic_limits
  have hp := positive_transfer hP hl square_survival
  have hh := positive_transfer hH hk square_endpoint
  refine ⟨hp,hh,(hp.div hh).congr ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht' : 0 < (t:ℝ) := by positivity
  have he := exp_pos (-(t:ℝ)*rate 2)
  field_simp

/-- All columns of the comparison, in the same integer model. -/
theorem three_cubics :
    (SameOrder (actual (shifted 3 1) safe) (fun t => exp (-(t:ℝ)*rate 3)) ∧
     SameOrder (actual (shifted 3 1) high) (fun t => exp (-(t:ℝ)*rate 3)) ∧
     SameOrder (quotient (shifted 3 1)) (fun _ => 1) ∧
     ∃ ε > 0, ∀ᶠ t in atTop, ε ≤ quotient (shifted 3 1) t ∧ quotient (shifted 3 1) t ≤ 1-ε) ∧
    (SameOrder (actual (shifted 3 2) safe) (fun t => exp (-(t:ℝ)*rate 2) / ((t:ℝ)*√(t:ℝ))) ∧
     SameOrder (actual (shifted 3 2) high) (fun t => exp (-(t:ℝ)*rate 3)) ∧
     SameOrder (quotient (shifted 3 2)) (fun t =>
       exp (-(t:ℝ)*(rate 2-rate 3)) / ((t:ℝ)*√(t:ℝ)))) ∧
    (SameOrder (actual cubic safe) (fun t => exp (-(t:ℝ)*rate 2) / ((t:ℝ)*√(t:ℝ))) ∧
     SameOrder (actual cubic high) (fun t => exp (-(t:ℝ)*rate 2) / √(t:ℝ)) ∧
     SameOrder (quotient cubic) (fun t => 1/(t:ℝ))) := by
  refine ⟨?_,?_,cubic_orders⟩
  · have h : quotient (shifted 3 1) = conditional 3 := by
      funext t
      rw [quotient,(shifted_one 3).1,(shifted_one 3).2]; rfl
    rw [h,(shifted_one 3).1,(shifted_one 3).2]
    exact ⟨higher_survival le_rfl,higher_endpoint le_rfl,
      higher_conditional le_rfl,higher_separation le_rfl⟩
  have h : quotient (shifted 3 2) = fun t => surviveTwo 3 t / endTwo 3 t := by
    funext t
    rw [quotient,(shifted_two 3).1,(shifted_two 3).2]
  rw [h,(shifted_two 3).1,(shifted_two 3).2]
  exact ⟨survival_order (by decide),endpoint_order le_rfl,conditional_order le_rfl⟩

end

end Collatz.Local
