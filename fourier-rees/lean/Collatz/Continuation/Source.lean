module

public import Collatz.Precision.Conditional

/-!
# Conditional probabilities at the actual odd endpoint

We keep the conditioning event explicit. Only finite additivity is needed
after integrating over the (possibly unbounded) total duration.
-/

@[expose] public section

namespace Collatz.Continuation

open Finset Function Rees GapLaw Precision Classical Fourier

noncomputable section

structure Source where
  s : ℕ
  positive : 0 < s
  ε : ℝ
  margin : 0 < ε
  d : Law
  valid : d.Valid ε s
  E : Schedule → Prop
  live : 0 < prob positive d E

namespace Source

variable (D : Source)

def event (P : ℕ → Prop) (G : Schedule) :=
  D.E G ∧ P (U^[D.s] (G.initial D.s))

def pr (P : ℕ → Prop) :=
  prob D.positive D.d (D.event P) / prob D.positive D.d D.E

lemma nonneg (P : ℕ → Prop) : 0 ≤ D.pr P := by
  refine div_nonneg ?_ D.live.le
  exact tsum_nonneg fun n => mul_nonneg (weight_nn D.margin D.valid n)
    (value_bounds D.positive n _).1

@[simp] lemma total : D.pr (fun _ => True) = 1 := by
  rw [pr,show D.event (fun _ => True) = D.E by ext; simp [event],div_self D.live.ne']

@[simp] lemma empty : D.pr (fun _ => False) = 0 := by
  simp [pr,event,prob,value,Sample.prob,Sample.mean]

lemma mono {P Q : ℕ → Prop} (h : ∀ y : ℕ, y%2 = 1 → P y → Q y) :
    D.pr P ≤ D.pr Q := by
  have he := value_sum D.margin D.positive D.valid
  apply div_le_div_of_nonneg_right _ D.live.le
  apply (he (D.event P)).summable.tsum_le_tsum _ (he (D.event Q)).summable
  intro n
  apply mul_le_mul_of_nonneg_left _ (weight_nn D.margin D.valid n)
  unfold value Sample.prob
  apply Sample.mean_mono
  intro W _
  have hi (G : Schedule) (hp : D.event P G) : D.event Q G :=
    ⟨hp.1,h _ (end_is_odd D.positive G) hp.2⟩
  split
  · rename_i hh
    rw [ite_eq_left (hi _ hh)]
  split <;> norm_num

lemma congr {P Q : ℕ → Prop} (h : ∀ y : ℕ, y%2 = 1 → (P y ↔ Q y)) :
    D.pr P = D.pr Q :=
  le_antisymm (D.mono fun y hy => (h y hy).mp) (D.mono fun y hy => (h y hy).mpr)

lemma at_most_one (P : ℕ → Prop) : D.pr P ≤ 1 :=
  (D.mono (P := P) (Q := fun _ => True) fun _ _ _ => trivial).trans D.total.le

theorem inclusion (P Q : ℕ → Prop) :
    D.pr (fun y => P y ∨ Q y) + D.pr (fun y => P y ∧ Q y) = D.pr P + D.pr Q := by
  let L (R : ℕ → Prop) := value_sum D.margin D.positive D.valid (D.event R)
  unfold pr
  rw [← add_div,← add_div]
  congr 1
  refine ((L (fun y => P y ∨ Q y)).add (L (fun y => P y ∧ Q y))).unique
    (((L P).add (L Q)).congr_fun ?_)
  intro n
  simp only [← mul_add,value,Sample.prob,← Sample.mean_add,event]
  congr 2
  funext W
  let G := Matching.schedule (D.s+n) W
  let y := U^[D.s] (G.initial D.s)
  by_cases hE : D.E G <;> by_cases hP : P y <;> by_cases hQ : Q y <;>
    dsimp only [y,G] at hE hP hQ <;>
    simp [hE,hP,hQ]

lemma complement (P : ℕ → Prop) : D.pr P + D.pr (fun y => ¬ P y) = 1 := by
  have h := D.inclusion P (fun y => ¬ P y)
  simpa [Classical.em] using h.symm

lemma or_le (P Q : ℕ → Prop) :
    D.pr (fun y => P y ∨ Q y) ≤ D.pr P + D.pr Q :=
  (le_add_of_nonneg_right (D.nonneg _)).trans (D.inclusion P Q).le

variable {ι : Type*}

lemma union (S : Finset ι) (P : ι → ℕ → Prop) :
    D.pr (fun y => ∃ i ∈ S, P i y) ≤ ∑ i ∈ S, D.pr (P i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi]
    simp only [exists_mem_insert]
    exact (D.or_le _ _).trans (add_le_add le_rfl ih)

lemma partition (S : Finset ι) (f : ℕ → ι) :
    D.pr (fun y => f y ∈ S) = ∑ i ∈ S, D.pr (fun y => f y = i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have ht : (fun y => f y = i ∧ f y ∈ S) = fun _ => False := by
      ext y
      simp only [iff_false,not_and]
      exact fun e h => hi (e ▸ h)
    have he := D.inclusion (fun y => f y = i) (fun y => f y ∈ S)
    simp only [ht,empty,add_zero,ih] at he
    simp only [mem_insert,sum_insert hi]
    exact he

/-- Relative control of every odd residue on all initial segments of the
future parity word, through m bits after the known odd bit. -/
def Accurate (m : ℕ) (η : ℝ) : Prop :=
  ∀ n ≤ m, ∀ b : ℕ, b%2 = 1 →
    |D.pr (fun y => y ≡ b [MOD N (n+1)]) - 1/(N n:ℝ)| ≤ η * (1/(N n:ℝ))

end Source

end

end Collatz.Continuation
