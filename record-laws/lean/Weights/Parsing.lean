module

public import Weights.Rigidity

/-! Parse every record into regular blocks, groups of nine arbitrary gaps
and a final piece. Charge each group to the integer duration deficit. -/

@[expose] public section

namespace Collatz.Weights
namespace Clock

open B2 Histories Function Finset Squares.Distances
open scoped Classical

noncomputable section

variable {x n b k m j s d t i a : ℕ}

abbrev Mark := List ℕ × ℕ

def concat (p : Mark × Mark) : Mark :=
  (p.1.1 ++ p.2.1, p.1.2+p.2.2)

def join (S T : Finset Mark) : Finset Mark := (S ×ˢ T).image concat

def letters (m : ℕ) : Finset Mark := (range (m+1)).image fun i => ([i],0)

def short (m : ℕ) : ℕ → Finset Mark
  | 0 => {([],0)}
  | n+1 => {([],0)} ∪ join (letters m) (short m n)

def pieces (m : ℕ) : Finset Mark :=
  {([2,1,2,4],0)} ∪ join {([],1)} (short m 9)

def library (m : ℕ) : ℕ → Finset Mark
  | 0 => short m 8
  | n+1 => short m 8 ∪ join (pieces m) (library m n)

def codes (m n : ℕ) : Finset Mark :=
  join (letters m) (library m n)

lemma in_join {S T : Finset Mark} {a b : List ℕ} {i j : ℕ}
    (h : (a,i) ∈ S) (g : (b,j) ∈ T) : (a++b,i+j) ∈ join S T :=
  mem_image.mpr ⟨((a,i),(b,j)),mem_product.mpr ⟨h,g⟩,rfl⟩

lemma in_letters (hi : i ≤ m) : ([i],0) ∈ letters m :=
  mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩

lemma in_short {l : List ℕ} (hl : l.length ≤ k) (hm : l.sum ≤ m) :
    (l,0) ∈ short m k := by
  induction k generalizing l with
  | zero =>
    simp only [Nat.le_zero,List.length_eq_zero_iff] at hl
    simp [hl,short]
  | succ k ih =>
    rw [short]
    cases l with
    | nil => simp
    | cons a l =>
      rw [List.length_cons] at hl
      rw [List.sum_cons] at hm
      exact mem_union_right _ (in_join (in_letters (show a ≤ m by omega))
        (ih (by omega : l.length ≤ k) (by omega)))

lemma in_pieces {l : List ℕ} (hl : l.length ≤ 9) (hm : l.sum ≤ m) :
    (l,1) ∈ pieces m :=
  mem_union_right _ (in_join (mem_singleton_self ([],1)) (in_short hl hm))

lemma short_library {l : List ℕ} (hl : l.length ≤ 8) (hm : l.sum ≤ m) (j : ℕ) :
    (l,0) ∈ library m j := by
  cases j with
  | zero => exact in_short hl hm
  | succ j => exact mem_union_left _ (in_short hl hm)

lemma rest_append (n k j x : ℕ) :
    itinerary (k+j) (U^[n] x) =
      itinerary k (U^[n] x) ++ itinerary j (U^[n+k] x) := by
  rw [itinerary_append, Nat.add_comm n k,iterate_add_apply]

lemma rest_sum (n k x : ℕ) : dur (n+k) x = dur n x + (itinerary k (U^[n] x)).sum := by
  rw [dur,dur,itinerary_append,List.sum_append]
theorem PhaseOne.parse (h : PhaseOne n x b) (hw : Win (n+k) x) (hn : 0 < n)
    (hm : dur (n+k) x ≤ m) (hj : k ≤ j) :
    ∃ d : ℕ, (itinerary k (U^[n] x),d) ∈ library m j ∧
      4*dur (n+k) x + d ≤ 4*b + 9*k := by
  induction j generalizing n k b with
  | zero =>
    have hu : (itinerary k (U^[n] x)).sum ≤ m := by rw [rest_sum] at hm; omega
    exact ⟨0,short_library (by simp; omega) hu 0,h.span hw hn⟩
  | succ j ih =>
    by_cases hk : k ≤ 8
    · have hu : (itinerary k (U^[n] x)).sum ≤ m := by rw [rest_sum] at hm; omega
      exact ⟨0,short_library (by simpa) hu (j+1),h.span hw hn⟩
    rw [library]
    by_cases hr : regular n x
    · obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
      subst k
      have he : n+(4+u)=n+4+u := (Nat.add_assoc _ _ _).symm
      rw [he] at hw hm ⊢
      have hv := h.round (earlier hw (by omega) (by omega)) hn
      obtain ⟨d,hd,hs⟩ := ih hv hw (by omega) hm (by omega)
      rw [rest_append,regular_word hr]
      have ha : ([2,1,2,4],0) ∈ pieces m := mem_union_left _ (mem_singleton_self _)
      exact ⟨0+d,mem_union_right _ (in_join ha hd),by omega⟩
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (show 9 ≤ k by omega)
    subst k
    have he : n+(9+u)=n+9+u := (Nat.add_assoc _ _ _).symm
    rw [he] at hw hm ⊢
    have hv := h.skip (earlier hw (by omega) (by omega)) hn hr
    obtain ⟨d,hd,hs⟩ := ih hv hw (by omega) hm (by omega)
    rw [rest_append]
    have hm' : (itinerary 9 (U^[n] x)).sum ≤ m := by
      rw [rest_sum,rest_sum] at hm
      omega
    exact ⟨1+d,mem_union_right _ (in_join (in_pieces (by simp) hm') hd),by omega⟩

theorem parses (hw : Win n x) :
    ∃ d : ℕ, (itinerary n x,d) ∈ codes (3*n) n ∧ 4*dur n x+d < 9*n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n from hw.depth)
  subst n
  have hd := sharp_duration hw
  have hp := (initial (earlier hw (by decide) (by omega))).parse hw (by decide)
    (by omega : dur (1+k) x ≤ 3*(1+k)) (by omega : k ≤ 1+k)
  obtain ⟨d,h₁,h₂⟩ := hp
  have hs := rest_sum 1 k x
  have he : dur 1 x = exponent x := by simp [dur,itinerary]
  rw [itinerary_append]
  exact ⟨0+d,in_join (in_letters (by omega : exponent x ≤ 3*(1+k))) h₁,by omega⟩

end
end Clock
end Collatz.Weights
