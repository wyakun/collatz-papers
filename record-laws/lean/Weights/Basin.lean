module

public import Weights.ClockExample

/-! A short finite calculation for the denominator 431. Of the first
131 positive numbers that are one modulo three, only 238 can reach
119 under the ordinary bit dynamics with additive term 431. -/

@[expose] public section

namespace Collatz.Weights
namespace Slow

open Histories B2 Function Finset Clock
open scoped Classical

noncomputable section

variable {x y s n t k m a b q d r i : ℕ}

def step (x : ℕ) : ℕ := if x % 2 = 0 then x/2 else (3*x+431)/2

def leads (x : ℕ) : Prop := ∃ t : ℕ, step^[t] x = 119

def loop (z : ℕ) : ℕ → ℕ → Bool
  | 0,_ => false
  | n+1,x => decide (x ≠ 119) && (decide (step x = z) || loop z n (step x))

def clear : ℕ → ℕ → Bool
  | 0,x => loop x 59 x
  | n+1,x => decide (x ≠ 119) && clear n (step x)

def test (j : ℕ) : Bool :=
  let x := 3*(j-1)+1
  decide (x = 238) || clear 61 x

set_option maxHeartbeats 4000000 in
theorem finite_guard : upTo test 131 = true := by decide +kernel

lemma loop_sound {z : ℕ} (hl : loop z n x = true) (h : step^[t] x = 119)
    (hs : ∀ j < t, step^[j] z ≠ 119) : False := by
  induction n generalizing t x with
  | zero => simp [loop] at hl
  | succ n ih =>
    simp only [loop,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hl
    cases t with
    | zero => exact hl.1 h
    | succ t =>
      rw [iterate_succ_apply] at h
      rcases hl.2 with e|e
      · rw [e] at h
        exact hs t (Nat.lt_succ_self _) h
      exact ih e h (fun j hj => hs j (Nat.lt_succ_of_lt hj))

lemma clear_sound (h : clear n x = true) : ¬ leads x := by
  induction n generalizing x with
  | zero =>
    intro hx
    exact loop_sound (z := x) (n := 59) h (Nat.find_spec hx)
      (fun i hi => Nat.find_min hx hi)
  | succ n ih =>
    simp only [clear,Bool.and_eq_true,decide_eq_true_eq] at h
    rintro ⟨j,hj⟩
    cases j with
    | zero => exact h.1 hj
    | succ j => exact ih h.2 ⟨j, by rwa [iterate_succ_apply] at hj⟩

theorem guard_value (hs : leads x) (hr : x%3 = 1) : x = 238 ∨ 394 ≤ x := by
  by_cases he : 394 ≤ x
  · exact Or.inr he
  have ht := taken finite_guard (Nat.succ_pos (x/3)) (by omega)
  simp only [test,show 3*((x/3).succ-1)+1=x by omega,
    Bool.or_eq_true,decide_eq_true_eq] at ht
  exact Or.inl (ht.resolve_right fun h => clear_sound h hs)

lemma leads_pre (hy : leads y) (h : step^[n] x = y) : leads x := by
  obtain ⟨i,hi⟩ := hy
  exact ⟨i+n,by rw [iterate_add_apply,h,hi]⟩

lemma first_entry (h : leads x) (ho : x%2 = 1) : x = 15 ∨ 119 ≤ x := by
  by_cases he : 119 ≤ x
  · exact Or.inr he
  obtain ⟨j,hj⟩ := h
  cases j with
  | zero => change x = 119 at hj; omega
  | succ j =>
    rw [iterate_succ_apply] at hj
    have hh : leads (step x) := ⟨j,hj⟩
    rw [step,ite_eq_right (by omega)] at hh
    have := guard_value hh (by omega)
    omega

lemma double_back (a b : ℕ) : step^[a] (2^a*b) = b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [iterate_succ_apply,pow_succ',mul_assoc]
    have he : ∀ z, step (2*z) = z := by intro z; simp [step]
    rw [he,ih]

lemma period_nine (h : step^[s] 15 = 119) : s%9 = 2 := by
  have hz : 2 ≤ s := by
    by_contra! hu
    interval_cases s <;> revert h <;> decide
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hz
  rw [hk,Nat.add_comm,iterate_add_apply,show step^[2] 15=119 by decide] at h
  have cyc : step^[9] 119 = 119 := by decide
  have go : ∀ j, step^[j] 119 = 119 → j%9 = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases he : j < 9
      · interval_cases j <;> decide
      intro h
      have hu := ih (j-9) (by omega)
      have ht : step^[j-9] 119 = 119 := by
        nth_rw 1 [← cyc]
        rw [← iterate_add_apply,Nat.sub_add_cancel (by omega),h]
      have := hu ht
      omega
  have := go k h
  omega

/-- An inverse odd step cannot cross out of the positive integers in
the component of 119. The numerator before the step is at least 15. -/
lemma antecedent (hm : leads m) (ha : 0 < a) (he : 2^a*m%3 = 431%3) :
    ∃ b : ℕ, b%2 = 1 ∧ 15 ≤ b ∧ 2^a*m = 3*b+431 ∧ step^[a] b = m := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  let t := 2^i*m
  have ht : 2^(i+1)*m = 2*t := by rw [pow_succ',mul_assoc]
  have hl : leads t := leads_pre hm (double_back i m)
  rw [ht] at he
  have := guard_value hl (by omega)
  let b := (2*t-431)/3
  have hb : 2*t = 3*b+431 := by unfold b; omega
  have ho : b%2=1 := by omega
  refine ⟨b,ho,by omega,ht.trans hb,?_⟩
  have h : step b = t := by rw [step,ite_eq_right (by omega),← hb]; omega
  rw [iterate_succ_apply,h]
  exact double_back i m

theorem cycle_iff {s : ℕ} : Slow.step^[s] 15 = 119 ↔ s%9=2 := by
  refine ⟨period_nine, fun hs => ?_⟩
  have hc (k : ℕ) : Slow.step^[k*9] 119 = 119 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, add_comm,iterate_add_apply,ih]
      decide
  rw [show s = (s/9)*9+2 by omega,iterate_add_apply,show Slow.step^[2] 15 =119 by decide]
  exact hc _

end
end Slow
end Collatz.Weights
