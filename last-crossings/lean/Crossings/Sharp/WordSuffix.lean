module
public import Crossings.Sharp.Word
public import Crossings.Finite.Time

/-! Arithmetic of the even prefix and the periodic suffix. All
identities for the states and odd-step counts are over ℕ. -/
@[expose] public section
noncomputable section
namespace Crossings.Sharp
open Crossings.Finite Function Geometry

variable {p n t : ℕ}

theorem base_gt (hp : 5 ≤ p) (hn : 0 < n) : 10 < (2*p)^(half n) := by
  have h : 2 ≤ half n := by unfold half; omega
  exact lt_of_lt_of_le (by decide : 10 < (10:ℕ)^2)
    ((Nat.pow_le_pow_left (by omega : 10 ≤ 2*p) 2).trans
      (pow_le_pow_right₀ (by omega) h))

theorem start_pos (hp : 5 ≤ p) (hn : 0 < n) : 0 < start p n :=
  Nat.mul_pos (by positivity) (Nat.sub_pos_of_lt (base_gt hp hn))

private theorem even_initial (m y : ℕ) :
    step^[m] (2^m*y) = y ∧ ones (word m (2^m*y)) = 0 := by
  induction m with
  | zero => simp [ones]
  | succ m ih =>
    have h : 2^(m+1)*y % 2 = 0 := by rw [pow_succ',mul_assoc]; omega
    have s : step (2^(m+1)*y) = 2^m*y := by
      have e := shortcut_step (2^(m+1)*y)
      rw [h,pow_zero,one_mul,add_zero,pow_succ',mul_assoc] at e
      rw [pow_succ',mul_assoc]
      omega
    rw [iterate_succ_apply,ones_succ,h,zero_add,s]
    exact ih

theorem midpoint (hp : 5 ≤ p) (hn : 0 < n) :
    step^[half n] (start p n) + 10 = (2*p)^(half n) := by
  rw [start,(even_initial _ _).1,Nat.sub_add_cancel (base_gt hp hn).le]

/-- Negating these three numbers gives the periodic rational orbit
−10, −5, −7 of the three indicated affine branches. -/
def phaseAbs (t : ℕ) : ℕ := if t%3 = 0 then 10 else if t%3 = 1 then 5 else 7

private theorem phase_step {y V : ℕ} (hy : y + phaseAbs t = 2*V) :
    step y + phaseAbs (t+1) = 3^(y%2)*V ∧ 2*t/3 + y%2 = 2*(t+1)/3 := by
  have s := shortcut_step y
  unfold phaseAbs at hy ⊢
  rcases (show t%3 = 0 ∨ t%3 = 1 ∨ t%3 = 2 by omega) with h|h|h
  · simp [h] at hy
    rw [show y%2 = 0 by omega] at s ⊢
    simp only [pow_zero,one_mul] at s ⊢
    split_ifs <;> omega
  · simp [h] at hy
    rw [show y%2 = 1 by omega] at s ⊢
    simp only [pow_one] at s ⊢
    split_ifs <;> omega
  · simp [h] at hy
    rw [show y%2 = 1 by omega] at s ⊢
    simp only [pow_one] at s ⊢
    split_ifs <;> omega

/-- The state and global odd-step count after t steps of the suffix.
The divisibility by 2 required for the next step follows from t < m. -/
theorem suffix_formula (hp : 5 ≤ p) (hn : 0 < n) (ht : t ≤ half n) :
    step^[half n+t] (start p n) + phaseAbs t =
      2^(half n-t)*3^(2*t/3)*p^(half n) ∧
    ones (word (half n+t) (start p n)) = 2*t/3 := by
  induction t with
  | zero =>
    have e : ones (word (half n) (start p n)) = 0 := (even_initial _ _).2
    simp [e,show phaseAbs 0 = 10 by decide,midpoint hp hn,mul_pow]
  | succ t ih =>
    obtain ⟨state,count⟩ := ih (by omega)
    let y := step^[half n+t] (start p n)
    let V := 2^(half n-(t+1))*3^(2*t/3)*p^(half n)
    have hy : y + phaseAbs t = 2*V := by
      unfold y V
      rw [state,show half n-t = half n-(t+1)+1 by omega,pow_succ']
      ring
    obtain ⟨s,e⟩ := phase_step hy
    rw [← Nat.add_assoc,iterate_succ_apply',split_ones (half n+t) 1,ones_succ 0,count]
    change step y + phaseAbs (t+1) = _ ∧ 2*t/3 + (y%2 + ones (word 0 (step y))) = _
    rw [s,show ones (word 0 (step y)) = 0 by simp [ones],add_zero,← e,pow_add]
    exact ⟨by unfold V; ring,rfl⟩

theorem endpoint (hp : 5 ≤ p) (hn : 0 < n) :
    step^[spanN n] (start p n) + 10 = 3^(2*n)*p^(half n) := by
  have e := (suffix_formula hp hn le_rfl).1
  rw [← two_mul,show phaseAbs (half n) = 10 by simp [phaseAbs,half],
    Nat.sub_self,pow_zero,one_mul,show 2*half n/3 = 2*n by unfold half; omega] at e
  exact e

/-- A single rational witness works at every suffix date, including
both endpoints. Its denominator-free expression retains the prime p. -/
theorem suffix (p n i : ℕ) (hp : 5 ≤ p) (hn : 0 < n)
    (l : half n ≤ i) (h : i ≤ spanN n) :
    ∃ r : ℚ, (r = -10 ∨ r = -5 ∨ r = -7) ∧
      Finite.px (start p n) i * ((step^[i] (start p n) : ℚ) - r) =
        (2:ℚ)^(spanN n) * (p:ℚ)^(half n) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
  have ht : t ≤ half n := by unfold spanN at h; omega
  obtain ⟨state,count⟩ := suffix_formula hp hn ht
  refine ⟨-(phaseAbs t:ℚ),?_,?_⟩
  · unfold phaseAbs
    split_ifs <;> norm_num
  · have s : (step^[half n+t] (start p n):ℚ) + phaseAbs t =
        2^(half n-t)*3^(2*t/3)*(p:ℚ)^(half n) := by exact_mod_cast state
    rw [Finite.px,count,sub_neg_eq_add,s,
      show spanN n = (half n+t) + (half n-t) by unfold spanN; omega,pow_add]
    field_simp
    ring

/-- The left endpoint is a level attained at the midpoint, and need
not be the lowest level of the window. -/
theorem valid_band (hp : 5 ≤ p) (hn : 0 < n) :
    Finite.Band (start p n) (spanN n) (lo p n) (hi p n) := by
  refine ⟨bitMin_le _ (show half n ≤ spanN n by unfold spanN; omega),?_,le_rfl⟩
  have h : 2^(half n) < 3^(2*n) := by
    rw [half,pow_mul,pow_mul]
    exact pow_lt_pow_left₀ (by decide) (Nat.zero_le _) hn.ne'
  have st : step^[half n] (start p n) < step^[spanN n] (start p n) := by
    have lo_eq := midpoint hp hn
    rw [mul_pow] at lo_eq
    have hi_eq := endpoint hp hn
    have gap := Nat.mul_lt_mul_of_pos_right h (pow_pos (by omega : 0 < p) (half n))
    omega
  apply div_lt_div_of_pos_right _ log_two_pos
  exact Real.log_lt_log (by positivity) (by gcongr)

end Crossings.Sharp
