module

public import Collatz.RunCost.Credit

/-!
# Appending labels to a record
-/

@[expose] public section

namespace Collatz.RunCost

open Finset

noncomputable section

abbrev Tag := Option (Fin 19 × Fin 19)
abbrev Record (n : ℕ) := Fin n → Tag

variable {n : ℕ}

/-- A white point has a label, a black one has none. -/
def marked (p : Record n) (j : ℕ) : Bool :=
  if h : j < n then (p ⟨j,h⟩).isSome else false

def snoc (p : Record n) (t : Tag) : Record (n+1) :=
  Fin.snoc (α := fun _ : Fin (n+1) => Tag) p t

lemma marked_snoc (p : Record n) (t : Tag) {j : ℕ} (h : j < n) :
    marked (snoc p t) j = marked p j := by
  rw [marked,marked,dite_eq_left (by omega : j < n+1),dite_eq_left h]
  rw [show (⟨j,by omega⟩ : Fin (n+1)) = (⟨j,h⟩ : Fin n).castSucc from rfl,
    snoc,Fin.snoc_castSucc]

lemma marked_last (p : Record n) (t : Tag) :
    marked (snoc p t) n = t.isSome := by
  rw [marked,dite_eq_left (Nat.lt_succ_self _),show (⟨n,by omega⟩ : Fin (n+1)) = Fin.last n from rfl,
    snoc,Fin.snoc_last]

lemma new_gap (p : Record n) (t : Tag) :
    gap (marked (snoc p t)) (n+1) = if t.isSome then 0 else gap (marked p) n + 1 := by
  rw [gap,marked_last,gap_eq (n := n) (fun _ h => marked_snoc p t h)]

lemma new_cost (p : Record n) (t : Tag) :
    cost (marked (snoc p t)) (n+1) =
      cost (marked p) n + if t.isSome then charge (gap (marked p) n) else 0 := by
  rw [cost_succ,cost_eq (n := n) (fun _ h => marked_snoc p t h),bill,marked_last,
    gap_eq (n := n) (fun _ h => marked_snoc p t h)]

lemma sum_snoc (f : Record (n+1) → ℝ) :
    ∑ p, f p = ∑ p : Record n, ∑ t : Tag, f (snoc p t) := by
  rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => Tag)) f,
    Fintype.sum_prod_type,sum_comm]
  rfl

end

end Collatz.RunCost
