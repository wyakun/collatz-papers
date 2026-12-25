module

public import Collatz.Matching.Positions

/-!
# Enumerating the positions and adjoining the terminal length
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

def schedule (S : ℕ) (W : Word) : Schedule :=
  if hw : W ⊆ range S then
    { E := fun i => if hi : i < W.card then W.orderEmbOfFin rfl ⟨i,hi⟩
        else S+(i-W.card)
      inc := by
        apply strictMono_nat_of_lt_succ
        intro i
        split
        · rename_i hi
          split
          · rename_i hj
            exact (W.orderEmbOfFin rfl).strictMono
              (show (⟨i,hi⟩:Fin W.card) < ⟨i+1,hj⟩ from Nat.lt_succ_self i)
          have he := mem_range.mp (hw (W.orderEmbOfFin_mem rfl ⟨i,hi⟩))
          exact he.trans_le (Nat.le_add_right _ _)
        split
        · omega
        omega }
  else ⟨id,strictMono_id⟩

variable {W : Word} {s S i j : ℕ}

theorem position (hw : W ∈ words s S) (hi : i < s) :
    (schedule S W).E i = W.orderEmbOfFin (good.mp hw).2.1 ⟨i,hi⟩ := by
  obtain ⟨h₁,h₂,_⟩ := good.mp hw
  rw [schedule,dite_eq_left h₁]
  dsimp only
  rw [dite_eq_left (show i < W.card by omega),orderEmbOfFin_eq_orderEmbOfFin_iff]

lemma terminal (hw : W ∈ words s S) : (schedule S W).E s = S := by
  obtain ⟨h₁,h₂,_⟩ := good.mp hw
  simp [schedule,h₁,h₂]

lemma listed (hw : W ∈ words s S) (hi : i < s) : (schedule S W).E i ∈ W := by
  rw [position hw hi]
  exact orderEmbOfFin_mem _ _ _

theorem occurs (hw : W ∈ words s S) :
    j ∈ W ↔ ∃ i < s, (schedule S W).E i = j := by
  constructor
  · intro hj
    have h := W.image_orderEmbOfFin_univ (good.mp hw).2.1
    obtain ⟨i,_,he⟩ := mem_image.mp (h.symm ▸ hj :
      j ∈ univ.image (W.orderEmbOfFin (good.mp hw).2.1))
    exact ⟨i,i.isLt,(position hw i.isLt).trans he⟩
  rintro ⟨i,hi,rfl⟩
  exact listed hw hi

lemma first (hw : W ∈ words s S) : (schedule S W).E 0 = 0 := by
  obtain ⟨i,_,hi⟩ := (occurs hw).mp (good.mp hw).2.2
  exact Nat.eq_zero_of_le_zero (((schedule S W).inc.monotone (Nat.zero_le _)).trans_eq hi)

end

end Collatz.Matching
