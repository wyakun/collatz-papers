module

public import Collatz.Powers.Paths

/-!
# Computing the two distinct counts

At each positive time the survival test checks the strict multiplier
inequality. The endpoint test only checks it at the final time.
The all-odd word passes both tests when the horizon is positive.
-/

@[expose] public section

namespace Collatz.Powers

open Finset

def checkSafe : Test := fun j s => decide (j = 0 ∨ 2^j < 3^s)

def checkHigh (t : ℕ) : Test := fun j s => decide (j ≠ t ∨ 2^j < 3^s)

/-- Both tests pass the final all-odd term. The forced zero length is an
explicit argument so the algorithm requires no noncomputable valuation. -/
def compute (g : Test) (d r t : ℕ) : ℕ :=
  (∑ k ∈ range (cutoff d t), 2^(t-k-1-(t-(d*k+r)))*branchCount g (d*k) r t) +
    2^(t-cutoff d t)

variable {d t r : ℕ}

lemma valid_safe (w : Bits t) : Valid checkSafe 0 0 w ↔ Safe w := by
  simp only [Valid,checkSafe,Nat.zero_add,decide_eq_true_eq,Safe]
  constructor
  · intro h i hi hit
    exact (h i hit).resolve_left hi.ne'
  intro h i hit
  by_cases hi : i = 0
  · exact Or.inl hi
  exact Or.inr (h i (Nat.pos_of_ne_zero hi) hit)

lemma valid_high (w : Bits t) : Valid (checkHigh t) 0 0 w ↔ High w := by
  simp only [Valid,checkHigh,Nat.zero_add,decide_eq_true_eq,High]
  constructor
  · intro h
    exact (h t le_rfl).resolve_left (by simp)
  intro h i _
  by_cases hi : i = t
  · subst i; exact Or.inr h
  exact Or.inl hi

open Classical in
theorem compute_event (hd : 0 < d) (hr : zeros d = r) (g : Test)
    (P : Bits t → Prop) (he : ∀ w, Valid g 0 0 w ↔ P w) (hp : P (allOdd t)) :
    eventCount d t P = compute g d r t := by
  subst r
  rw [event_law hd,ite_eq_left hp,compute]
  congr 1
  apply sum_congr rfl
  intro k _
  have h : shellCount d k t P = branchCount g (d*k) (zeros d) t := by
    rw [← branch_count,shellCount,card_filter]
    apply sum_congr rfl
    intro b _
    simp only [he,pattern]
    by_cases h : P (fill t (d*k) (zeros d) b) <;> simp [h]
  rw [h]
  rfl

theorem compute_survival (hd : 2 ≤ d) (ht : 0 < t) (hr : zeros d = r) :
    survivalCount d t = compute checkSafe d r t := by
  rw [survival_event hd ht]
  exact compute_event (by omega) hr checkSafe Safe valid_safe (allOdd_safe t)

theorem compute_endpoint (hd : 2 ≤ d) (ht : 0 < t) (hr : zeros d = r) :
    endpointCount d t = compute (checkHigh t) d r t := by
  rw [endpoint_event hd ht]
  exact compute_event (by omega) hr _ High valid_high ((allOdd_safe t).high ht)

lemma zeros_two : zeros 2 = 3 := by
  rw [zeros_even (by decide : 2%2 = 0),
    multiplicity_eq_of_dvd_of_not_dvd (by decide : 2^1 ∣ 2) (by decide)]

lemma zeros_three : zeros 3 = 1 := zeros_odd (by decide)

lemma zeros_four : zeros 4 = 4 := by
  rw [zeros_even (by decide : 4%2 = 0),
    multiplicity_eq_of_dvd_of_not_dvd (by decide : 2^2 ∣ 4) (by decide)]

/-- The six integer counts in the block from 16384 through 32767, checked
by kernel evaluation of the proved recursion. -/
theorem sample_fourteen :
    (block 14).card = 16384 ∧
    endpointCount 2 14 = 2572 ∧ endpointCount 3 14 = 6269 ∧ endpointCount 4 14 = 4120 ∧
    survivalCount 2 14 = 1152 ∧ survivalCount 3 14 = 3928 ∧ survivalCount 4 14 = 3072 := by
  rw [block_card,compute_endpoint (by decide : 2 ≤ 2) (by decide : 0 < 14) zeros_two,
    compute_endpoint (by decide : 2 ≤ 3) (by decide : 0 < 14) zeros_three,
    compute_endpoint (by decide : 2 ≤ 4) (by decide : 0 < 14) zeros_four,
    compute_survival (by decide : 2 ≤ 2) (by decide : 0 < 14) zeros_two,
    compute_survival (by decide : 2 ≤ 3) (by decide : 0 < 14) zeros_three,
    compute_survival (by decide : 2 ≤ 4) (by decide : 0 < 14) zeros_four]
  decide +kernel

end Collatz.Powers
