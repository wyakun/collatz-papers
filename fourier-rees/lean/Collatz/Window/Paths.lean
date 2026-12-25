module

public import Collatz.Basic.Parity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Reflection at the lower barrier

A true bit is an odd step and decreases the height. After i inputs
the height is i minus twice the number of true bits. Counting by the
last bit proves the reflection formula, including the boundary where
the reflected count equals the unrestricted count.
-/

@[expose] public section

namespace Collatz.Window

open Finset Classical

variable {n j s : ℕ}

/-- Paths counted with a switch for the lower barrier. The second
index is the number of downward steps. -/
def Meets (barrier : Bool) (w : Bits n) (s : ℕ) : Prop :=
  ones w n = s ∧ (barrier = true → ∀ i, i ≤ n → 2 * ones w i ≤ i)

noncomputable def paths (barrier : Bool) (n s : ℕ) : ℕ :=
  ∑ w : Bits n, if Meets barrier w s then 1 else 0

def appendBit (w : Bits n) (b : Bool) : Bits (n+1) :=
  Fin.snoc (α := fun _ => Bool) w b

lemma ones_append_le (w : Bits n) (b : Bool) (hj : j ≤ n) :
    ones (appendBit w b) j = ones w j := by
  induction j with
  | zero => simp [ones]
  | succ j ih =>
    rw [ones_succ _ (by omega),ones_succ w hj,ih (by omega)]
    have h : (⟨j,by omega⟩ : Fin (n+1)) = Fin.castSucc ⟨j,hj⟩ := rfl
    rw [h,appendBit,Fin.snoc_castSucc]

lemma ones_append (w : Bits n) (b : Bool) :
    ones (appendBit w b) (n+1) = ones w n + b.toNat := by
  rw [ones_succ _ (Nat.lt_succ_self n),ones_append_le _ _ le_rfl,appendBit]
  change ones w n + (Fin.snoc (α := fun _ => Bool) w b (Fin.last n)).toNat = _
  rw [Fin.snoc_last]

lemma meets_append (barrier : Bool) (w : Bits n) (b : Bool) (s : ℕ) :
    Meets barrier (appendBit w b) s ↔
      (∃ u, Meets barrier w u ∧ u + b.toNat = s) ∧
      (barrier = true → 2*s ≤ n+1) := by
  constructor
  · rintro ⟨he,hp⟩
    have hh := hp
    refine ⟨⟨ones w n,⟨rfl,?_⟩,(ones_append w b).symm.trans he⟩,?_⟩
    · intro h i hi
      rw [← ones_append_le w b hi]
      exact hp h i (by omega)
    · intro h
      rw [← he]
      exact hh h _ le_rfl
  rintro ⟨⟨u,⟨hu,hp⟩,hs⟩,hb⟩
  have h : ones (appendBit w b) (n+1) = s := by rw [ones_append,hu,hs]
  refine ⟨h,?_⟩
  intro ha i hi
  rcases Nat.eq_or_lt_of_le hi with rfl|hlt
  · rw [h]
    exact hb ha
  rw [ones_append_le w b (by omega : i ≤ n)]
  exact hp ha _ (by omega)

lemma split_paths (barrier : Bool) (n s : ℕ) :
    paths barrier (n+1) s =
      (∑ w : Bits n, if Meets barrier (appendBit w true) s then 1 else 0) +
      (∑ w : Bits n, if Meets barrier (appendBit w false) s then 1 else 0) := by
  unfold paths
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Bool))
    (fun w => if Meets barrier w s then 1 else 0),Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

@[simp] lemma paths_no_down (barrier : Bool) (n : ℕ) : paths barrier n 0 = 1 := by
  induction n with
  | zero =>
    have h : ∀ w : Bits 0, Meets barrier w 0 := by
      intro w
      simp [Meets,ones]
    simp [paths,h,Bits]
  | succ n ih =>
    rw [split_paths]
    simpa [paths,meets_append] using ih

lemma paths_step {barrier : Bool} (hs : barrier = true → 2*(s+1) ≤ n+1) :
    paths barrier (n+1) (s+1) = paths barrier n s + paths barrier n (s+1) := by
  rw [split_paths]
  simp [meets_append,eq_true hs,paths]

lemma paths_impossible (hs : n < 2*s) : paths true n s = 0 := by
  have h : ∀ w : Bits n, ¬ Meets true w s := by
    rintro w ⟨he,hp⟩
    have := hp rfl n le_rfl
    omega
  simp [paths,h]

/-- With no barrier the number of paths is the usual binomial coefficient. -/
theorem unrestricted (n s : ℕ) : paths false n s = n.choose s := by
  induction n generalizing s with
  | zero =>
    cases s with
    | zero => simp
    | succ s => simp [paths,Meets,ones]
  | succ n ih =>
    cases s with
    | zero => simp
    | succ s =>
      rw [paths_step (by simp),ih,ih,Nat.choose_succ_succ]

/-- Reflection in the level −1. At n = 2s+1 the left count of
admissible paths is zero and the binomial coefficients agree. -/
theorem reflection (n s : ℕ) (h : 2*s+1 ≤ n) :
    paths true n (s+1) + n.choose s = n.choose (s+1) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases hh : n = 2*s
    · rw [paths_impossible (by omega),zero_add,hh,Nat.choose_symm_half]
    rw [paths_step (by omega),Nat.choose_succ_succ n s]
    have hs := ih s (by omega)
    cases s with
    | zero => simp at hs ⊢; omega
    | succ s =>
      rw [Nat.choose_succ_succ n s,Nat.add_add_add_comm,ih s (by omega),hs]

end Collatz.Window
