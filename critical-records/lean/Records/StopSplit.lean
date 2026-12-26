module

public import Records.Kernel

/-! Decomposition at a first crossing on a fixed finite product space. Neither a stopping-time theorem nor an infinite product probability space is needed. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

variable {a R h L D : ℝ} {j n : ℕ}

lemma stop_or_above (R : ℝ) (x : Bits n) :
    Above slope 1 R x ∨ ∃ j ≤ n, dropAt R (front j x) := by
  by_cases hs : ∃ j, j ≤ n ∧ level x j < -R
  · let j := Nat.find hs
    have hj : j ≤ n ∧ level x j < -R := Nat.find_spec hs
    right
    refine ⟨j,hj.1,?_,?_⟩
    · rw [(front_pair (h := 0) hj.1 le_rfl x).1]
      exact hj.2
    intro i hi
    rw [(front_pair (h := 0) hj.1 hi.le x).1]
    exact le_of_not_gt (fun he => Nat.find_min hs hi ⟨hi.le.trans hj.1,he⟩)
  left
  intro i hi
  have ht : -R ≤ level x i := le_of_not_gt (fun he => hs ⟨i,hi,he⟩)
  change 0 ≤ R + level x i
  linarith

lemma stop_cover (R : ℝ) (F : Bits n → Prop) :
    prob slope F ≤ prob slope (fun x => F x ∧ Above slope 1 R x) +
    ∑ j ∈ range (n+1), prob slope (fun x => F x ∧ dropAt R (front j x)) := by
  let P (j : ℕ) := fun x : Bits n => F x ∧ dropAt R (front j x)
  let f (j : ℕ) (x : Bits n) : ℝ := if P j x then 1 else 0
  have he : (∑ j ∈ range (n+1), prob slope (fun x => F x ∧ dropAt R (front j x))) =
      E slope (fun x => ∑ j ∈ range (n+1), f j x) := by
    rw [E_sum]
    apply sum_congr rfl
    intro j _
    apply E_congr
    intro x
    by_cases hz : F x ∧ dropAt R (front j x) <;> simp only [f,P,hz,ite_false]
  rw [he,prob,prob,← E_add]
  apply E_mono slope_bias
  intro x
  have h₀ (j : ℕ) (_ : j ∈ range (n+1)) : 0 ≤ f j x := by unfold f; split <;> norm_num
  by_cases hx : F x
  · rw [ite_eq_left hx]
    rcases stop_or_above R x with ha|⟨j,hj,hb⟩
    · rw [ite_eq_left (And.intro hx ha)]
      exact le_add_of_nonneg_right (sum_nonneg h₀)
    apply le_add_of_nonneg_of_le (by split <;> norm_num)
    apply le_trans _ (single_le_sum h₀ (mem_range.mpr (by omega : j<n+1)))
    simp [f,P,hx,hb]
  simp [hx,f,P]

lemma stop_step (F : Bits (j+n) → Prop)
    (he : ∀ x : Bits j, dropAt R x → ∀ y : Bits n, F (Fin.append x y) → live a h x)
    (hp : ∀ x : Bits j, crossing R a h x →
      prob slope (fun y : Bits n => F (Fin.append x y)) ≤ D * (L + flow h x j)) :
    prob slope (fun w => F w ∧ dropAt R (front j w)) ≤ D * toll R a L h j := by
  rw [prob,E_append,toll,← E_mul]
  apply E_mono slope_bias
  intro x
  simp only [front_append]
  by_cases hx : crossing R a h x
  · simp only [hx.1,and_true,ite_eq_left hx]
    exact hp x hx
  rw [ite_eq_right hx,mul_zero]
  have hn (y : Bits n) : ¬(F (Fin.append x y) ∧ dropAt R x) :=
    fun hy => hx ⟨hy.2,he x hy.2 y hy.1⟩
  simp [hn]

end
end Collatz.B2
