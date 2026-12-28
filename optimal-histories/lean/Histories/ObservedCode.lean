module

public import Histories.Readout
public import Histories.Flood
public import Histories.Groups

/-! Reading the least start and the shortest visible return length in a block. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Squares.Distances

section

variable {n k j m a b x y z u r s t : ℕ}

def within (n z r : ℕ) : Bool := (List.range (n+1)).any fun a =>
  decide (a+r ≤ n ∧ 0 < r ∧ U^[a+r] z = U^[a] z)

def returnLengths (n : ℕ) (C : Finset ℕ) :=
  (range (n+1)).filter fun r => ∃ z ∈ C, within n z r = true

def assign (n : ℕ) (V : Finset ℕ) (x : ℕ) :=
  let C := reachable n V x
  (minimum C, minimum (returnLengths n C))

def blockTag (k : ℕ) (p q : ℕ → ℕ) (y : ℕ) :=
  assign (k+1) (supportOf k p q) (readStart k q y)

def block (k : ℕ) (p q : ℕ → ℕ) (t : ℕ × ℕ) :=
  (visibleRows k p q).filter fun y => blockTag k p q y = t

def readBlock (k : ℕ) (p q : ℕ → ℕ) (t : ℕ × ℕ) :=
  let R := block k p q t
  (∏ y ∈ R, 8*p y, ∏ y ∈ R, q y)

open Classical

lemma returnLengths_eq (n x : ℕ) :
    returnLengths n (group n x) = lengths n x := by
  ext r
  simp only [returnLengths,within,List.any_eq_true,List.mem_range,decide_eq_true_eq,lengths,mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨z,hz,a,_,hle,hr,he⟩
    refine ⟨z,hz,a,hle,hr,?_⟩
    rw [it_add] at he
    exact he
  rintro ⟨z,hz,a,hle,h⟩
  exact ⟨z,hz,a,by omega,hle,h.1,h.eq⟩

theorem assign_eq (hx : x ∈ labels n) : assign n (labels n) x = seen n x := by
  simp only [assign,reachable_eq hx,returnLengths_eq]
  rfl

theorem blockTag_eq (hx : x ∈ labels (k+1)) :
    blockTag k (row k) (row (k+1)) (U^[k+1] x) = seen (k+1) x := by
  rw [blockTag,support_eq,readStart_eq (mem_labels.mp hx).1 rfl,assign_eq hx]

lemma readBlock_pos (k : ℕ) (t : ℕ × ℕ) :
    0 < (readBlock k (row k) (row (k+1)) t).2 := by
  change 0 < ∏ y ∈ block k (row k) (row (k+1)) t, row (k+1) y
  apply Finset.prod_pos
  intro y hy
  have hy' := (mem_filter.mp hy).1
  rw [visible_eq] at hy'
  exact read_row_pos (mem_rows.mp (mem_active.mp hy').1).2 _

end
end Collatz.Histories
