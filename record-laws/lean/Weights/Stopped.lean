module

public import Weights.Drift
public import Records.Weak

/-! A finite stopped inequality. The saving from the very first bit is kept. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
open Bridge (decay decay_pos)

def high {n : ℕ} (w : Bits n) := ∀ i ≤ n, -2 ≤ level w i
def gain (F : ℕ → ℝ → ℝ) (r : ℕ) (h : ℝ) {n : ℕ} (w : Bits n) :=
  if test r h w then exp (-P*level w n) * F (route r w n) (flow h w n) else 0

def stopped (F : ℕ → ℝ → ℝ) (r : ℕ) (h : ℝ) (n : ℕ) :=
  E slope fun w : Bits n => if dropAt 2 w then gain F r h w else 0
def active (F : ℕ → ℝ → ℝ) (r : ℕ) (h : ℝ) (n : ℕ) :=
  E slope fun w : Bits n => if high w then gain F r h w else 0

variable {r n : ℕ} {x H η : ℝ} {F : ℕ → ℝ → ℝ}

lemma mean_nn {f : Bits n → ℝ} (hf : ∀ w, 0 ≤ f w) : 0 ≤ E slope f := by
  rw [← E_const (n := n) slope 0]
  exact E_mono slope_bias hf

lemma gain_nn (hf : ∀ r x, pass r x → 0 ≤ F r x) (r : ℕ) (h : ℝ) (w : Bits n) :
    0 ≤ gain F r h w := by
  rw [gain]
  split
  · rename_i ht
    exact mul_nonneg (exp_pos _).le (hf _ _ ht.last)
  · exact le_rfl

lemma stopped_nn (hf : ∀ r x, pass r x → 0 ≤ F r x) (r : ℕ) (h : ℝ) (n : ℕ) :
    0 ≤ stopped F r h n :=
  mean_nn fun w => ite_nonneg (gain_nn hf r h w) le_rfl

lemma split_one (f : ℕ → ℝ → ℝ) (r : ℕ) (x : ℝ) (w : Bits n) (z : Bits 1) :
    (if dropAt 2 (Fin.append w z) then gain f r x (Fin.append w z) else 0) +
    (if high (Fin.append w z) then gain f r x (Fin.append w z) else 0) =
    if high w then gain f r x (Fin.append w z) else 0 := by
  have e : dropAt 2 (Fin.append w z) ↔ level (Fin.append w z) (n+1) < -2 ∧ high w := by
    refine and_congr_right fun _ => ⟨fun a i hi => ?_,fun a i hi => ?_⟩
    · rw [← level_left w z hi]
      exact a i (by omega)
    · rw [level_left w z (by omega)]
      exact a i (by omega)
  have e' : high (Fin.append w z) ↔ -2 ≤ level (Fin.append w z) (n+1) ∧ high w := by
    refine ⟨fun a => ⟨a _ le_rfl, fun i hi => ?_⟩,?_⟩
    · rw [← level_left w z hi]
      exact a i (by omega)
    rintro ⟨a,b⟩ i hi
    rcases eq_or_lt_of_le hi with rfl|hl
    · exact a
    rw [level_left w z (by omega)]
    exact b i (by omega)
  by_cases ht : level (Fin.append w z) (n+1) < -2
  · simp [e,e',ht,ht.not_ge]
  · simp [e,e',ht,le_of_not_gt ht]

namespace Barrier

variable (g : Barrier)

lemma move {w : Bits n} (ht : test r x w) (b : Bool) :
    (if b then Rates.slope else 1-Rates.slope) * gain g.F r x (Fin.append w (single b)) ≤
    exp (-P*level w n) * (price theta *
      g.F (child (route r w n) b) (flow (flow x w n) (single b) 1)) := by
  rw [gain]
  by_cases hh : test r x (Fin.append w (single b))
  · rw [ite_eq_left hh,level_right w _ le_rfl,route_right r w _ le_rfl,flow_right w _ le_rfl,
      step_r,mul_add,exp_add,← one_tilt b]
    exact le_of_eq (by ring)
  · rw [ite_eq_right hh,mul_zero]
    have hx := ht.last.pos
    have hy : 0 < flow (flow x w n) (single b) 1 := by
      cases b <;> simp only [step_l,step_rh] <;> linarith
    exact mul_nonneg (exp_pos _).le (mul_nonneg (price_pos _).le (g.nn _ _ hy))

lemma advance {n : ℕ} {w : Bits n} (ht : test r x w)
    (hs : ∀ r x, pass r x → price theta *
      (g.F (child r true) ((3*x+1)/2) + g.F (child r false) (x/2)) +
      (if x ≤ H then η else 0) ≤ g.F r x) :
    E slope (fun z : Bits 1 => gain g.F r x (Fin.append w z)) +
      exp (-P*level w n)*(if flow x w n ≤ H then η else 0) ≤ gain g.F r x w := by
  conv_rhs => rw [gain,ite_eq_left ht]
  rw [one_mean]
  apply le_trans (add_le_add_left (add_le_add (g.move ht true) (g.move ht false)) _)
  simp only [step_l,step_rh,← mul_add]
  exact mul_le_mul_of_nonneg_left (hs _ _ ht.last) (exp_pos _).le

def savingAt (H η : ℝ) (r : ℕ) (x : ℝ) (n : ℕ) :=
  E slope fun w : Bits n =>
    if high w ∧ test r x w then exp (-P*level w n)*(if flow x w n ≤ H then η else 0) else 0

def Saves (g : Barrier) (H η : ℝ) :=
  ∀ r x, pass r x → price theta *
      (g.F (child r true) ((3*x+1)/2) + g.F (child r false) (x/2)) +
      (if x ≤ H then η else 0) ≤ g.F r x

lemma march (hs : g.Saves H η) (r : ℕ) (x : ℝ) (n : ℕ) :
    stopped g.F r x (n+1) + active g.F r x (n+1) + savingAt H η r x n ≤ active g.F r x n := by
  rw [stopped,active,active,savingAt,← E_add,E_append (m := n) (n := 1),← E_add]
  apply E_mono slope_bias
  intro w
  simp only [split_one]
  by_cases ha : high w
  · by_cases ht : test r x w
    · simp only [ha,ht,ite_true,true_and]
      exact g.advance ht hs
    · simp [ha,ht,gain,test_append,E_const]
  · simp [ha,E_const]

lemma saving_start (h : pass r x) :
    savingAt H η r x 0 = if x ≤ H then η else 0 := by
  have hh (w : Bits 0) : high w ∧ test r x w := by
    constructor <;> intro i hi <;> rw [Nat.eq_zero_of_le_zero hi]
    · simp [level]
    · exact h
  by_cases hu : x ≤ H <;> simp [savingAt,hh,level,flow,hu]

lemma init (h : pass r x) :
    stopped g.F r x 0 = 0 ∧ active g.F r x 0 = g.F r x := by
  have hd (w : Bits 0) : ¬ dropAt 2 w := by simp [dropAt,level]
  have hh (w : Bits 0) : high w := by simp [high,level]
  have ht (w : Bits 0) : test r x w := by
    intro i hi
    rw [Nat.eq_zero_of_le_zero hi]
    exact h
  simp [stopped,active,gain,hd,hh,ht,level,E_const,route,flow]

lemma stopped_sum (hs : g.Saves H η) (he : 0 < η) (h : pass r x) (N : ℕ) :
    (∑ j ∈ range (N+1), stopped g.F r x j) + (if x ≤ H then η else 0) ≤ g.F r x := by
  have hx : ∀ n, (∑ j ∈ range (n+2), stopped g.F r x j) + active g.F r x (n+1) +
      (if x ≤ H then η else 0) ≤ g.F r x := by
    intro n
    induction n with
    | zero =>
      have ha := g.march hs r x 0
      rw [saving_start h,(g.init h).2] at ha
      simpa only [sum_range_succ,sum_range_zero,zero_add,(g.init h).1] using ha
    | succ n ih =>
      have ha := g.march hs r x (n+1)
      have hb : 0 ≤ savingAt H η r x (n+1) := by
        apply mean_nn
        intro w
        exact ite_nonneg (mul_nonneg (exp_pos _).le (ite_nonneg he.le le_rfl)) le_rfl
      rw [sum_range_succ (n := n+2)]
      linarith only [ha,hb,ih]
  have hn := fun r x (a : pass r x) => g.nn r x a.pos
  have ha : 0 ≤ active g.F r x (N+1) :=
    mean_nn fun w => ite_nonneg (gain_nn hn _ _ w) le_rfl
  have hf := hx N
  rw [sum_range_succ (n := N+1)] at hf
  linarith only [ha,hf,stopped_nn hn r x (N+1)]

end Barrier

end
end Collatz.Weights
