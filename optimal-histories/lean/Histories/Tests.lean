module

public import Histories.Readout

/-! Two executable Boolean sequences. Arbitrarily late true entries of either one are equivalent to the ordinary positive-integer conjecture. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Squares.Distances

section

variable {n k j m a b x y z u r s t : ℕ}

def readRatio (p q : ℕ → ℕ) (y : ℕ) : ℚ := 8*p y/q y

def ratios (k : ℕ) (p q : ℕ → ℕ) :=
  insert (1:ℚ) (((oddRows (k+1)).erase 1).image (readRatio p q))

def readMaximum (k : ℕ) (p q : ℕ → ℕ) :=
  (ratios k p q).max' ⟨1,mem_insert_self _ _⟩

def riseAt (k : ℕ) :=
  let x := readLeast k (row k) (row (k+1))
  vetoTest (k+1) x (U^[k+2] x) (dur (k+2) x)

def dropAt (k : ℕ) := decide
  (readMaximum (k+1) (row (k+1)) (row (k+2)) < readMaximum k (row k) (row (k+1)))

lemma readRatio_eq (hy : y%2=1) (k : ℕ) :
    (readRatio (row k) (row (k+1)) y : ℝ) = factor (k+1) y := by
  rw [readRatio,read_factor hy]
  push_cast
  rfl

theorem readMaximum_eq (k : ℕ) :
    (readMaximum k (row k) (row (k+1)) : ℝ) = largest (k+1) := by
  have h := largest_isGreatest (Nat.succ_pos k)
  apply le_antisymm
  · generalize he : readMaximum k (row k) (row (k+1)) = a
    have ha : a ∈ ratios k (row k) (row (k+1)) := he ▸ max'_mem _ _
    rcases mem_insert.mp ha with h'|h'
    · rw [h',Rat.cast_one]
      exact (largest_bounds (Nat.succ_pos k)).1.le
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h'
    obtain ⟨hne,hyo⟩ := mem_erase.mp hy
    have ho := (mem_rows.mp hyo).2
    rw [readRatio_eq ho]
    exact h.2 ⟨y,hyo,by omega,rfl⟩
  obtain ⟨y,hy,hgt,he⟩ := h.1
  rw [← he,← readRatio_eq (mem_rows.mp hy).2,Rat.cast_le]
  exact le_max' _ _ (mem_insert_of_mem (mem_image.mpr ⟨y,mem_erase.mpr ⟨hgt.ne',hy⟩,rfl⟩))

theorem riseAt_iff (k : ℕ) : riseAt k = true ↔ least (k+1) < least (k+2) := by
  rw [riseAt,readLeast_eq]
  exact (rise_test (Nat.succ_pos k)).symm

theorem dropAt_iff (k : ℕ) : dropAt k = true ↔ largest (k+2) < largest (k+1) := by
  rw [dropAt,decide_eq_true_eq,← Rat.cast_lt (K := ℝ),readMaximum_eq,readMaximum_eq]

def InfinitelyOften (test : ℕ → Bool) := ∀ N : ℕ, ∃ k ≥ N, test k = true

lemma times_iff {test : ℕ → Bool} {P : ℕ → Prop} (h : ∀ k, test k = true ↔ P (k+1)) :
    InfinitelyOften test ↔ ∀ N, ∃ n ≥ N, 0 < n ∧ P n := by
  constructor
  · intro ht N
    obtain ⟨k,hk,he⟩ := ht N
    exact ⟨k+1,by omega,by omega,(h k).mp he⟩
  intro ht N
  obtain ⟨n,hn,hp,he⟩ := ht (N+1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  exact ⟨k,by omega,(h k).mpr he⟩

theorem integer_rises : InfinitelyOften riseAt ↔ CollatzConjecture :=
  (times_iff (P := fun k => least k < least (k+1)) riseAt_iff).trans rises_iff

theorem rational_drops : InfinitelyOften dropAt ↔ CollatzConjecture :=
  (times_iff (P := fun k => largest (k+1) < largest k) dropAt_iff).trans drops_iff

end
end Collatz.Histories
