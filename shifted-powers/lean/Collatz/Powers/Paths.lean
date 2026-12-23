module

public import Collatz.Powers.Statistics

/-!
# A two-branch recursion for a constrained suffix

A test receives the elapsed time and the number of ones so far. A failed
test contributes nothing. On success the two possible next bits give two
smaller subproblems, with one contribution for a completed word.
-/

@[expose] public section

namespace Collatz.Powers

open Finset

abbrev Test := ℕ → ℕ → Bool

def paths (g : Test) : ℕ → ℕ → ℕ → ℕ
  | 0,j,s => if g j s then 1 else 0
  | n+1,j,s => if g j s then paths g n (j+1) (s+1) + paths g n (j+1) s else 0

def startBit {n : ℕ} (b : Bool) (w : Bits n) : Bits (n+1) :=
  Fin.cons (α := fun _ => Bool) b w

def Valid {n : ℕ} (g : Test) (j s : ℕ) (w : Bits n) : Prop :=
  ∀ i, i ≤ n → g (j+i) (s+ones w i) = true

variable {n t q r i : ℕ}

lemma ones_startBit (b : Bool) (w : Bits n) (h : i ≤ n) :
    ones (startBit b w) (i+1) = b.toNat + ones w i := by
  induction i with
  | zero =>
    rw [ones_succ _ (show 0 < n+1 by omega)]
    simp [startBit,ones]
  | succ i ih =>
    rw [ones_succ _ (by omega : i+1 < n+1),ih (by omega),ones_succ w h,Nat.add_assoc]
    have he : (⟨i+1,by omega⟩ : Fin (n+1)) = (⟨i,h⟩ : Fin n).succ := rfl
    rw [he,startBit,Fin.cons_succ]

lemma valid_step (g : Test) (j s : ℕ) (b : Bool) (w : Bits n) :
    Valid g j s (startBit b w) ↔ g j s = true ∧ Valid g (j+1) (s+b.toNat) w := by
  constructor
  · intro h
    refine ⟨by simpa [ones] using h 0 (by omega),?_⟩
    intro i hi
    have hh := h (i+1) (by omega)
    rw [ones_startBit b w hi,show j+(i+1) = j+1+i by omega,← Nat.add_assoc s] at hh
    exact hh
  · rintro ⟨h0,h⟩ i hi
    cases i with
    | zero => simpa [ones] using h0
    | succ i =>
      rw [ones_startBit b w (by omega),show j+(i+1) = j+1+i by omega,← Nat.add_assoc s]
      exact h i (by omega)

theorem sum_startBit (f : Bits (n+1) → ℕ) :
    (∑ w : Bits (n+1), f w) =
      (∑ w : Bits n, f (startBit true w)) + ∑ w : Bits n, f (startBit false w) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => Bool)) f,
    Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

open Classical in
theorem paths_count (g : Test) (n j s : ℕ) :
    (∑ w : Bits n, if Valid g j s w then 1 else 0) = paths g n j s := by
  induction n generalizing j s with
  | zero =>
    have hv : ∀ w : Bits 0, Valid g j s w ↔ g j s = true := by
      intro w
      simp [Valid,ones]
    simp only [hv,paths,sum_const,card_univ,bits_card,pow_zero,one_smul]
  | succ n ih =>
    rw [sum_startBit,paths]
    by_cases h : g j s = true
    · simp only [valid_step,h,true_and,Bool.toNat_true,Bool.toNat_false,Nat.add_zero,ite_true,ih]
    simp [valid_step,h]

/-- The forced prefix includes the starting state of the suffix. -/
def prefixOK (g : Test) (q r t : ℕ) : Bool :=
  (List.range (min t (q+r)+1)).all (fun i => g i (min i q))

def branchCount (g : Test) (q r t : ℕ) : ℕ :=
  if prefixOK g q r t then paths g (t-(q+r)) (min t (q+r)) (min t q) else 0

lemma prefix_iff (g : Test) (q r t : ℕ) :
    prefixOK g q r t = true ↔ ∀ i, i ≤ min t (q+r) → g i (min i q) = true := by
  simp [prefixOK,List.all_eq_true]

lemma fill_valid (g : Test) (b : Bits (t-(q+r))) :
    Valid g 0 0 (fill t q r b) ↔ prefixOK g q r t = true ∧
      Valid g (min t (q+r)) (min t q) b := by
  rw [prefix_iff]
  constructor
  · intro h
    constructor
    · intro i hi
      have hh := h i (by omega)
      rw [ones_fill b (by omega : i ≤ t), show i-(q+r) = 0 by omega] at hh
      simpa [ones] using hh
    intro i hi
    have hh := h (min t (q+r)+i) (by omega)
    rw [ones_fill b (by omega : min t (q+r)+i ≤ t),
      show min t (q+r)+i-(q+r) = i by omega,
      show min (min t (q+r)+i) q = min t q by omega] at hh
    simpa only [Nat.zero_add] using hh
  · rintro ⟨hp,h⟩ i hi
    rw [ones_fill b hi,Nat.zero_add,Nat.zero_add]
    by_cases hj : i ≤ min t (q+r)
    · rw [show i-(q+r) = 0 by omega]
      simpa [ones] using hp i hj
    have hh := h (i-(q+r)) (by omega)
    rwa [show min t (q+r)+(i-(q+r)) = i by omega,show min t q = min i q by omega] at hh

open Classical in
theorem branch_count (g : Test) (q r t : ℕ) :
    (∑ b : Bits (t-(q+r)), if Valid g 0 0 (fill t q r b) then 1 else 0) =
      branchCount g q r t := by
  by_cases h : prefixOK g q r t = true
  · simp only [fill_valid,h,true_and,paths_count,branchCount,ite_true]
  simp [fill_valid,h,branchCount]

end Collatz.Powers
