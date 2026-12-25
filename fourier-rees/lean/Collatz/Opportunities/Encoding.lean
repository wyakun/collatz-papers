module

public import Collatz.Opportunities.Global

/-!
# Free bits read from the right and the reserved initial one
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Matching

variable {m j t r : ℕ}

def chosen (w : Bits m) := (range m).filter fun t => letter w t = true

def place (w : Bits m) : Word := insert 0 ((chosen w).image (m-·))

def mask (z : Bits m) (j : ℕ) := letter z (m-j)

lemma chosen_card (w : Bits m) : (chosen w).card = count w := by
  rw [chosen,card_eq_sum_ones,sum_filter,count,ones]
  apply sum_congr rfl
  intro t ht
  simp only [letter,dite_eq_left (mem_range.mp ht)]
  cases w ⟨t,mem_range.mp ht⟩ <;> simp

lemma place_bit (w : Bits m) (ht : t < m) :
    m-t ∈ place w ↔ letter w t = true := by
  rw [place,mem_insert,or_iff_right (by omega),mem_image]
  constructor
  · rintro ⟨x,hx,he⟩
    have hl := mem_range.mp (mem_filter.mp hx).1
    have : x = t := by omega
    exact this ▸ (mem_filter.mp hx).2
  intro h
  exact ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,h⟩,rfl⟩

theorem injective (m : ℕ) : Function.Injective (place (m := m)) := by
  intro w v he
  funext t
  have hh : letter w t.val = true ↔ letter v t.val = true := by
    rw [← place_bit w t.isLt,← place_bit v t.isLt,he]
  simp only [letter,dite_eq_left t.isLt] at hh
  exact Bool.eq_iff_iff.mpr hh

lemma place_card (w : Bits m) : (place w).card = count w+1 := by
  have hn : 0 ∉ (chosen w).image (m-·) := by
    intro h
    obtain ⟨t,ht,he⟩ := mem_image.mp h
    have := mem_range.mp (mem_filter.mp ht).1
    omega
  have hi : Set.InjOn (m-·) (chosen w) := by
    intro i hi j hj he
    have := mem_range.mp (mem_filter.mp hi).1
    have := mem_range.mp (mem_filter.mp hj).1
    dsimp at he
    omega
  rw [place,card_insert_of_notMem hn,card_image_of_injOn hi,chosen_card]

lemma place_mem (w : Bits m) (hw : count w = r) :
    place w ∈ words (r+1) (m+1) := by
  refine good.mpr ⟨?_,by rw [place_card,hw],mem_insert_self _ _⟩
  refine insert_subset (mem_range.mpr (Nat.succ_pos _)) ?_
  apply image_subset_iff.mpr
  exact fun _ _ => mem_range.mpr (by omega)

lemma rank_step (W : Word) (j : ℕ) :
    rank W (j+1) = rank W j + if j ∈ W then 1 else 0 := by
  by_cases h : j ∈ W
  · have he : W.filter (· < j+1) = insert j (W.filter (· < j)) := by
      ext u
      by_cases hu : u = j
      · simp [hu,h]
      simp only [mem_filter,mem_insert,or_iff_right hu]
      exact and_congr_right fun _ => by omega
    rw [rank,he,card_insert_of_notMem (by simp),ite_eq_left h,rank]
  have he : W.filter (· < j+1) = W.filter (· < j) := by
    ext u
    by_cases hu : u = j
    · simp [hu,h]
    simp only [mem_filter]
    exact and_congr_right fun _ => by omega
  rw [rank,he,ite_eq_right h,add_zero]
  rfl

lemma rank_prefix (w : Bits m) (ht : t ≤ m) :
    rank (place w) (m+1-t) + ones w t = count w+1 := by
  induction t with
  | zero =>
    have h := (good.mp (place_mem w rfl)).1
    rw [ones_zero,add_zero,Nat.sub_zero,rank,
      filter_true_of_mem (fun i hi => mem_range.mp (h hi)),place_card]
  | succ t ih =>
    specialize ih (by omega)
    rw [show m+1-t = (m-t)+1 by omega,rank_step] at ih
    simp only [place_bit w (show t < m from ht)] at ih
    rw [add_one w ht,show m+1-(t+1) = m-t by omega]
    cases hh : letter w t <;> simp [hh] at ih ⊢ <;> omega

end

end Collatz.Opportunities
