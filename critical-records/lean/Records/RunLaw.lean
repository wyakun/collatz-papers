module

public import Records.QuietRun
public import Records.FirstRecord

/-! A prefix event for the fourth case. We freeze only the past before a trial run, with no conditioning on subsequent mismatch counts. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

open State
variable {a : ℝ} {r l j b J Q R n : ℕ} {s : State}

lemma union_price {ι : Type} (S : Finset ι) (P : ι → Bits n → Prop) {C : ℝ}
    (h : ∀ i ∈ S, prob slope (P i) ≤ C) :
    prob slope (fun x => ∃ i ∈ S, P i x) ≤ S.card*C := by
  have he := or_union_bound S (fun _ : Bits n => False) P
  simp only [false_or,prob_false,zero_add] at he
  apply he.trans
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum h

def offDiag (b L : ℕ) (s : State) (w : Bits b) :=
  s.i ≠ s.j ∧ s.distance ≤ L ∧ s.allowed w

def runAt (b L j : ℕ) (s : State) (x : Bits r) :=
  j+b ≤ r ∧ offDiag b L (State.run s (front j x)) (ending b (front (j+b) x))

lemma offDiag_bound (b L : ℕ) (s : State) :
    prob slope (offDiag b L s) ≤ (3:ℝ)^L * slope^b := by
  have hp := pow_pos slope_bias.1 b
  by_cases hd : s.i ≠ s.j ∧ s.distance ≤ L
  · apply (prob_mono slope_bias (fun _ h => h.2.2)).trans
    apply (run_cost hd.1 b).trans
    apply mul_le_mul_of_nonneg_right _ hp.le
    exact_mod_cast (show 3^s.distance-1 ≤ (3:ℕ)^L from
      (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hd.2))
  rw [prob_empty _ (fun _ h => hd ⟨h.1,h.2.1⟩)]
  positivity

lemma runAt_bound (r b L j : ℕ) (s : State) :
    prob slope (runAt (r := r) b L j s) ≤ (3:ℝ)^L * slope^b := by
  by_cases ht : j+b ≤ r
  · let P := fun u : Bits (j+b) => offDiag b L (State.run s (front j u)) (ending b u)
    apply le_trans (b := prob slope P)
    · rw [← front_prob ht P]
      exact prob_mono slope_bias fun x hx => by
        unfold P
        rw [front_nested (by omega) ht]
        exact hx.2
    rw [prob,E_append]
    apply le_trans _ (E_const (n := j) slope ((3:ℝ)^L * slope^b)).le
    apply E_mono slope_bias
    intro x
    simpa only [P,front_append,ending_append,prob] using offDiag_bound b L (State.run s x)
  rw [prob_empty _ (fun _ h => ht h.1)]
  have := slope_bias.1
  positivity

def flagged (b L : ℕ) (t : Candidate) (x : Bits l) :=
  ∃ j ∈ range (l+1), runAt b L j (startState t) (ending t.1 x)

def highPast (a : ℝ) (x : Bits l) :=
  ∃ i ∈ range (l+1), ¬Exchange.quiet slope a l i x

def warningPast (a : ℝ) (J R b Q : ℕ) (x : Bits l) :=
  highPast a x ∨ ∃ t ∈ candidates l J R, flagged b (J+Q) t x

def warningPrice (a : ℝ) (l J R b Q : ℕ) :=
  ((l:ℝ)+1)*(2*exp (-2*a^2*l)) +
    (candidates l J R).card * (((l:ℝ)+1)*((3:ℝ)^(J+Q)*slope^b))

lemma height_price (ha : 0 < a) (hu : a ≤ 1/2) (l : ℕ) :
    prob slope (highPast a (l := l)) ≤ ((l:ℝ)+1)*(2*exp (-2*a^2*l)) := by
  rw [← Nat.cast_one (R := ℝ),← Nat.cast_add,← card_range (l+1)]
  apply union_price _ (fun i x => ¬Exchange.quiet slope a l i x)
  intro i hi
  have ht := Exchange.alarm_mean (n := l) slope_bias
    (Nat.le_of_lt_succ (mem_range.mp hi))
    (mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) l) slope_bias.2.le) ha hu
  apply le_trans _ ht
  apply E_mono slope_bias
  intro x
  split
  · exact Exchange.alarm_bad ha (by assumption)
  exact Exchange.alarm_nn _ _ _ _ _

theorem warning_bound (ha : 0 < a) (hu : a ≤ 1/2) (l J R b Q : ℕ) :
    prob slope (warningPast a J R b Q (l := l)) ≤ warningPrice a l J R b Q := by
  apply (or_union_bound _ (highPast a) (flagged b (J+Q))).trans
  apply add_le_add (height_price ha hu l)
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro t ht
  simp only [candidates,mem_product,mem_range] at ht
  have hl := Nat.le_of_lt_succ ht.1
  have hb := union_price (range (l+1))
    (fun j => runAt (r := t.1) b (J+Q) j (startState t))
    (fun j _ => runAt_bound _ _ _ _ _)
  rw [← ending_prob hl,card_range,Nat.cast_add,Nat.cast_one] at hb
  exact hb

end
end Collatz.B2
