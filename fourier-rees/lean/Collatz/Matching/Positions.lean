module

public import Collatz.Fourier.Cancellation
public import Collatz.Rees.Transfer
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset

/-!
# Uniform words of fixed length and count starting with a one
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

abbrev Word := Finset ℕ

def words (s S : ℕ) := ((range S).powersetCard s).filter fun W => 0 ∈ W

variable {W : Word} {s S : ℕ}

lemma good : W ∈ words s S ↔ W ⊆ range S ∧ W.card = s ∧ 0 ∈ W := by
  rw [words,mem_filter,mem_powersetCard,and_assoc]

lemma inhabited (hs : 0 < s) (ht : s ≤ S) : (words s S).Nonempty :=
  ⟨range s,good.mpr ⟨range_mono ht,card_range _,mem_range.mpr hs⟩⟩

def sample {s S : ℕ} (hs : 0 < s) (ht : s ≤ S) : Sample Word :=
  Sample.uniform (words s S) (inhabited hs ht)

lemma cardinal (s S : ℕ) : (words (s+1) (S+1)).card = S.choose s := by
  let A := (range (S+1)).erase 0
  have hA : A.card = S := by
    unfold A
    rw [card_erase_of_mem (mem_range.mpr (Nat.succ_pos _)),card_range]
    rfl
  trans (A.powersetCard s).card
  swap
  · rw [card_powersetCard,hA]
  apply card_bij' (fun W _ => W.erase 0) (fun U _ => insert 0 U)
  · exact fun W hw => insert_erase (good.mp hw).2.2
  · exact fun U hu => erase_insert (fun h => notMem_erase _ _ ((mem_powersetCard.mp hu).1 h))
  · intro W hw
    obtain ⟨h₁,h₂,h₃⟩ := good.mp hw
    rw [mem_powersetCard,card_erase_of_mem h₃,h₂]
    exact ⟨erase_subset_erase _ h₁,rfl⟩
  · intro U hu
    obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hu
    have hn : 0 ∉ U := fun h => notMem_erase _ _ (h₁ h)
    apply good.mpr
    rw [card_insert_of_notMem hn,h₂]
    exact ⟨insert_subset (mem_range.mpr (Nat.succ_pos _)) (h₁.trans (erase_subset _ _)),
      rfl,mem_insert_self _ _⟩

end

end Collatz.Matching
