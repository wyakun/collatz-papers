module

public import Records.IntegerLaw

/-! Comparison with arbitrary sets of free parity strings. The factor two follows directly from the two relative estimates. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {n S m X b : ℕ} {t H D α v C c δ : ℝ} {A : Request} {W : ℕ → Request}
variable {P : Finset ℕ} {z R u B : ℝ} {j : ℕ}

lemma fair_bias : Bias (1/2) := ⟨by norm_num,by norm_num⟩

lemma fair_weight (w : Bits j) : wt (1/2) w = (1:ℝ)/N j := by
  rw [wt,show (1:ℝ)-1/2=1/2 by norm_num,← pow_add,Nat.add_sub_of_le (count_le _)]
  simp [N]

lemma fair_prob (Q : Bits j → Prop) :
    prob (1/2) Q = ((univ.filter Q).card:ℝ)/N j := by
  simp only [prob_sum,fair_weight,← sum_filter,sum_const,nsmul_eq_mul]
  ring

lemma Law.events (h : Law P n m z R δ) (hj : j ≤ m) (Q : Bits j → Prop) :
    ((P.filter fun X => Q (future n j X)).card:ℝ) ≤ 2*prob (1/2) Q * P.card := by
  have he : P.filter (fun X => Q (future n j X)) =
      (univ.filter Q).biUnion (portion P n) := by
    ext X
    simp [portion,and_comm]
  rw [he,fair_prob]
  apply (mul_le_mul_iff_right₀ (N_real j)).mp
  apply le_trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_biUnion_le (s := univ.filter Q) (t := portion P n))) (N_real _).le)
  rw [Nat.cast_sum,mul_sum]
  apply (sum_le_sum (fun w _ => h.uniform hj w)).trans
  rw [sum_const,nsmul_eq_mul]
  have := N_real j
  exact le_of_eq (by field_simp)

lemma fair_one (f : Bits 1 → ℝ) :
    E (1/2) f = (f (fun _ => true) + f (fun _ => false))/2 := by
  rw [E_step (n := 0)]
  have ht (b : Bool) : (fun w : Bits 0 => f (Powers.startBit b w)) = fun _ => f (fun _ => b) := by
    funext w
    congr 1
    funext i
    fin_cases i
    rfl
  rw [ht,ht,E_const,E_const]
  ring

lemma zero_flow (h : ℝ) (n : ℕ) :
    flow h (fun _ : Fin n => false) n = h/(2:ℝ)^n := by
  suffices ∀ j, flow h (fun _ : Fin n => false) j = h/(2:ℝ)^j from this n
  intro j
  induction j with
  | zero => simp [flow]
  | succ j ih =>
    have hz : input (fun _ : Fin n => false) j = 0 := by simp [input]
    rw [flow,hz,ih,pow_succ]
    ring

lemma flow_mono {a b : ℝ} (hab : a ≤ b) (w : Bits j) (i : ℕ) :
    flow a w i ≤ flow b w i := by
  induction i with
  | zero => exact hab
  | succ i ih =>
    rw [flow,flow]
    have := (input_bounds w i).1
    gcongr

lemma live_mono {a b : ℝ} {w : Bits j} (hab : a ≤ b) (h : live H a w) : live H b w :=
  fun i hi hj => (h i hi hj).trans (flow_mono hab w i)

end Starts

end
end Collatz.B2
