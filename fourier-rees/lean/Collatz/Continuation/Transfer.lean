module

public import Collatz.Continuation.Source
public import Collatz.Continuation.Model

/-!
# Transfer to the actual vector of future gaps

The code of a list is the odd class modulo twice the power of two
corresponding to its duration. The comparison is uniform over all sets
of lists, including events that refer to arbitrarily large gaps.
-/

@[expose] public section

namespace Collatz.Continuation

open Finset Function Rees GapLaw Precision Classical Squares.Distances

noncomputable section

variable {y j m : ℕ} {η : ℝ}

/-- The actual excesses after the observed endpoint y. -/
def future (j y : ℕ) : Lists j := fun i => exponent (U^[i.val] y) - 1

lemma exponent_pos (hy : y%2 = 1) (i : ℕ) : 0 < exponent (U^[i] y) := by
  have h : U^[i] y % 2 = 1 := by
    cases i
    · exact hy
    rw [iterate_succ_apply']
    exact odd_part _
  obtain ⟨hu,a,ha,he⟩ := odd_step h
  rwa [(step_values he hu).2]

theorem future_iff (hy : y%2 = 1) (z : Lists j) :
    future j y = z ↔ (ofList z).Prescribed j y := by
  constructor
  · intro h
    refine ⟨hy,fun i hi => ?_⟩
    rw [← h,list_step _ ⟨i,hi⟩]
    exact (Nat.sub_add_cancel (exponent_pos hy i)).symm
  rintro ⟨_,h⟩
  funext i
  rw [future,h i i.isLt,list_step,Nat.add_sub_cancel]

theorem future_class (hj : 0 < j) (hy : y%2 = 1) (z : Lists j) :
    future j y = z ↔ y ≡ (ofList z).initial j [MOD N (duration z+1)] := by
  rw [future_iff hy,Schedule.residue (list_zero z) hj,duration_eq hj]

namespace Source

variable {D : Source}

lemma atom (h : D.Accurate m η) (hj : 0 < j) (z : Lists j) (hz : duration z ≤ m) :
    |D.pr (fun y => future j y = z) - model 2 z| ≤ η * model 2 z := by
  have he : (ofList z).initial j % 2 = 1 :=
    (Schedule.actual_pair (list_zero z) hj).1.1
  rw [D.congr (fun _ hy => future_class hj hy z),fair]
  exact h (duration z) hz _ he

lemma sets (h : D.Accurate m η) (hj : 0 < j) (S : Finset (Lists j))
    (hs : ∀ z ∈ S, duration z ≤ m) :
    |D.pr (fun y => future j y ∈ S) - ∑ z ∈ S, model 2 z| ≤ η * ∑ z ∈ S, model 2 z := by
  rw [D.partition S (future j),← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz => atom h hj z (hs z hz))

lemma lower (h : D.Accurate m η) (hη : 0 ≤ η) (hj : 0 < j) (hjm : 4*j ≤ m)
    (P : Lists j → Prop) :
    ideal P ≤ D.pr (fun y => P (future j y)) + η + (9/10:ℝ)^m := by
  let S := (short j m).filter P
  have ht := (abs_le.mp (sets h hj S fun _ hz => mem_short.mp (mem_filter.mp hz).1)).1
  have he := mul_le_mul_of_nonneg_left (model_part hj (by norm_num : (1:ℝ)<2) S) hη
  have hp : D.pr (fun y => future j y ∈ S) ≤ D.pr (fun y => P (future j y)) :=
    D.mono fun _ _ hz => (mem_filter.mp hz).2
  exact (truncate hj hjm P).trans (add_le_add (by linarith only [ht,he,hp]) le_rfl)

/-- Eventwise total variation bound, with no truncation of the event P. -/
theorem variation (h : D.Accurate m η) (hη : 0 ≤ η) (hj : 0 < j) (hjm : 4*j ≤ m)
    (P : Lists j → Prop) :
    |D.pr (fun y => P (future j y)) - ideal P| ≤ η + (9/10:ℝ)^m := by
  apply abs_le.mpr
  constructor
  · linarith only [lower h hη hj hjm P]
  linarith only [lower h hη hj hjm (fun z => ¬P z),ideal_complement hj P,
    D.complement (fun y => P (future j y))]

/-- A short duration is measurable without censoring. Hence the bound has
no additive contribution from the power-saving error. -/
theorem too_fast (h : D.Accurate m η) (hη : η ≤ 1) (hj : 0 < j) (hjm : 4*j ≤ m) :
    D.pr (fun y => 8 * duration (future j y) ≤ 15*j) ≤ 2 * (997/1000:ℝ)^j := by
  let S := (short j m).filter fun z => 8 * duration z ≤ 15*j
  have hc (z : Lists j) : z ∈ S ↔ 8 * duration z ≤ 15*j := by
    simp only [S,mem_filter,mem_short]
    omega
  have hm : ∑ z ∈ S, model 2 z ≤ (997/1000:ℝ)^j := by
    refine (sum_le_sum fun z hz => fast_change z ((hc z).mp hz)).trans ?_
    rw [← mul_sum]
    exact mul_le_of_le_one_right (by positivity) (model_part hj (by norm_num) S)
  have ht := (abs_le.mp (sets h hj S fun _ hz => mem_short.mp (mem_filter.mp hz).1)).2
  have hu := mul_le_mul_of_nonneg_right hη
    (show 0 ≤ ∑ z ∈ S, model 2 z from sum_nonneg fun z _ => model_nn (by norm_num) z)
  simp_rw [← hc]
  linarith only [hm,ht,hu]

theorem too_small (h : D.Accurate m η) (hη : η ≤ 1) (hjm : 4*j ≤ m) :
    D.pr (fun y => y < N j) ≤ 2 * (1/8:ℝ)^j := by
  let S := (range (N j)).filter fun b => b%2 = 1
  let P (b y : ℕ) := y ≡ b [MOD N (4*j+1)]
  have ht : D.pr (fun y => y < N j) ≤ D.pr (fun y => ∃ b ∈ S, P b y) :=
    D.mono fun y hy hb => ⟨y,mem_filter.mpr ⟨mem_range.mpr hb,hy⟩,Nat.ModEq.refl _⟩
  have hP (b : ℕ) (hb : b ∈ S) : D.pr (P b) ≤ 2 * (1/(N (4*j):ℝ)) := by
    have hu := (abs_le.mp (h (4*j) hjm b (mem_filter.mp hb).2)).2
    unfold P
    linarith only [hu,mul_le_mul_of_nonneg_right hη (by positivity : 0 ≤ 1/(N (4*j):ℝ))]
  refine (ht.trans (D.union S P)).trans ((sum_le_sum hP).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hS : (S.card:ℝ) ≤ N j := by
    exact_mod_cast (card_filter_le _ _).trans (card_range (N j)).le
  refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans ?_
  rw [N,N,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  rw [show (2:ℝ)^j * (2 * (1 / ((2:ℝ)^4)^j)) = 2 * (2/2^4:ℝ)^j by rw [div_pow]; ring]
  norm_num

end Source

end

end Collatz.Continuation
