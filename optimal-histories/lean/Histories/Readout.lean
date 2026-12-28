module

public import Histories.Decode
public import Histories.Extrema

/-! Reconstruction of the finite support from two integer columns. Functions taking the columns as arguments do not rerun the optimizer. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Squares.Distances

section

variable {n k j m a b x y z u r s t : ℕ}

def oddRows (n : ℕ) := (range (2*3^n)).filter fun y => y%2=1
def visibleRows (k : ℕ) (p q : ℕ → ℕ) := (oddRows (k+1)).filter fun y => q y < 8*p y
def readStart (k : ℕ) (q : ℕ → ℕ) (y : ℕ) := ordCompl[2] (q y / 3^(k+1))
def supportOf (k : ℕ) (p q : ℕ → ℕ) :=
  (visibleRows k p q).image (readStart k q)

def minimum (S : Finset ℕ) := if h : S.Nonempty then S.min' h else 0
def readLeast (k : ℕ) (p q : ℕ → ℕ) := minimum ((supportOf k p q).erase 1)

lemma visible_eq (k : ℕ) : visibleRows k (row k) (row (k+1)) = active (k+1) := by
  ext y
  rw [visibleRows,mem_filter,mem_active]
  exact and_congr_right fun hy => row_increase (mem_rows.mp hy).2 k

lemma readStart_eq (hx : Win (k+1) x) (he : U^[k+1] x = y) :
    readStart k (row (k+1)) y = x := (decode hx he).2.1

theorem support_eq (k : ℕ) : supportOf k (row k) (row (k+1)) = labels (k+1) := by
  ext x
  rw [supportOf,visible_eq,mem_image,mem_labels']
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨hyo,hp⟩ := mem_active.mp hy
    obtain ⟨z,hw,he⟩ := row_exists (mem_rows.mp hyo).2 hp
    rw [readStart_eq hw he,he]
    exact ⟨hw,hy⟩
  exact fun h => ⟨_,h.2,readStart_eq h.1 rfl⟩

theorem readLeast_eq (k : ℕ) : readLeast k (row k) (row (k+1)) = least (k+1) := by
  rw [readLeast,support_eq]
  rfl

lemma read_row_pos (hy : y%2=1) (k : ℕ) : 0 < row k y := by
  rw [← Nat.cast_pos (α := ℝ),row_exact hy]
  exact mul_pos (by positivity) (sub_pos.mpr (table_lt hy _))

theorem read_factor (hy : y%2=1) (k : ℕ) :
    factor (k+1) y = (8:ℝ)*row k y/row (k+1) y := by
  rw [factor,Nat.add_sub_cancel,row_exact hy,row_exact hy,Nat.mul_add,pow_add]
  have hp := sub_pos.mpr (table_lt hy (k+1))
  field_simp
  ring

end
end Collatz.Histories
