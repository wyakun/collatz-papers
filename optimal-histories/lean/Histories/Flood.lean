module

public import Histories.Observed

/-! A bounded, executable search for connected components of the finite intersection graph. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Squares.Distances

section

variable {n k j m a b x y z u r s t : ℕ}

def intersects (n x z : ℕ) : Bool :=
  let A := (List.range (n+1)).map fun a => U^[a] x
  let B := (List.range (n+1)).map fun b => U^[b] z
  A.any fun u => B.any fun v => decide (u = v)

def expand (n : ℕ) (V W : Finset ℕ) :=
  W ∪ V.filter fun z => ∃ y ∈ W, intersects n y z = true

def wave (n : ℕ) (V : Finset ℕ) (x : ℕ) : ℕ → Finset ℕ
  | 0 => {x}
  | k+1 => expand n V (wave n V x k)

/-- Stop expanding as soon as the reachable set is closed. -/
def explore (n : ℕ) (V : Finset ℕ) : ℕ → Finset ℕ → Finset ℕ
  | 0, W => W
  | k+1, W =>
    let A := expand n V W
    if A = W then W else explore n V k A

def reachable (n : ℕ) (V : Finset ℕ) (x : ℕ) := explore n V V.card {x}

lemma explore_eq (n : ℕ) (V W : Finset ℕ) (k : ℕ) :
    explore n V k W = (expand n V)^[k] W := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    rw [explore,iterate_succ_apply]
    split
    · rename_i h
      rw [h,iterate_fixed h]
    exact ih _

lemma wave_eq (n : ℕ) (V : Finset ℕ) (x k : ℕ) :
    wave n V x k = (expand n V)^[k] {x} := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wave,ih,iterate_succ_apply']

open Classical

lemma adjacent (n x z : ℕ) :
    intersects n x z = true ↔ ∃ a ≤ n, ∃ b ≤ n, U^[a] x = U^[b] z := by
  simp only [intersects,List.any_map,comp_apply,List.any_eq_true,decide_eq_true_eq,List.mem_range,Nat.lt_succ_iff]

lemma source_mem (n : ℕ) (V : Finset ℕ) (x k : ℕ) : x ∈ wave n V x k := by
  induction k with
  | zero => exact mem_singleton_self _
  | succ k ih => exact mem_union_left _ ih

lemma wave_safe (hx : x ∈ labels n) (k : ℕ) :
    wave n (labels n) x k ⊆ group n x := by
  induction k with
  | zero => exact singleton_subset_iff.mpr (group_self hx)
  | succ k ih =>
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact ih h
    obtain ⟨hz',y,hy,h⟩ := mem_filter.mp h
    obtain ⟨hy',ht⟩ := mem_filter.mp (ih hy)
    exact mem_filter.mpr ⟨hz',ht.tail ⟨hy',hz',(adjacent _ _ _).mp h⟩⟩

lemma wave_closed (h : wave n (labels n) x (k+1) ⊆ wave n (labels n) x k) :
    group n x ⊆ wave n (labels n) x k := by
  intro z hz
  have hc := (mem_filter.mp hz).2
  clear hz
  induction hc with
  | refl => exact source_mem _ _ _ _
  | @tail y z _ h' ih =>
    exact h (mem_union_right _ (mem_filter.mpr
      ⟨h'.2.1,y,ih,(adjacent _ _ _).mpr h'.2.2⟩))

lemma wave_growth (n x k : ℕ) :
    group n x ⊆ wave n (labels n) x k ∨ k < (wave n (labels n) x k).card := by
  induction k with
  | zero => exact .inr (card_pos.mpr ⟨_,source_mem _ _ _ _⟩)
  | succ k ih =>
    have h : wave n (labels n) x k ⊆ wave n (labels n) x (k+1) := subset_union_left
    rcases ih with hs|hs
    · exact .inl (hs.trans h)
    by_cases he : wave n (labels n) x (k+1) ⊆ wave n (labels n) x k
    · exact .inl ((wave_closed he).trans h)
    exact .inr (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt hs (card_lt_card ⟨h,he⟩)))

theorem reachable_eq (hx : x ∈ labels n) : reachable n (labels n) x = group n x := by
  rw [reachable, explore_eq, ← wave_eq]
  have hh := wave_safe hx (labels n).card
  refine Subset.antisymm hh ((wave_growth n x _).resolve_right ?_)
  exact not_lt.mpr (card_le_card (hh.trans (filter_subset _ _)))

end
end Collatz.Histories
