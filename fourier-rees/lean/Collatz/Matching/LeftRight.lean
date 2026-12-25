module

public import Collatz.Matching.Block

/-!
# Both reading directions for a fixed word
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

def onY (s S h p : ℕ) (k : ℤ) (W : Word) := k * (schedule S W).Y s h p

def onX (s S h p : ℕ) (k : ℤ) (W : Word) := k * (schedule S W).X s h p

def right (S h p : ℕ) (k : ℤ) (i j : ℕ) :=
  k * ((deltaW (i+1+h) (S-(j+1)+p):ℝ) / M (i+1+h))

def left (S h p : ℕ) (k : ℤ) (i j : ℕ) :=
  k * ((deltaZ (i+1+h) (S-(j+1)+p):ℝ) / N (S-(j+1)+p+1))

variable {W : Word} {s S j : ℕ}

lemma moved_length (hw : W ∈ words s S) (hj : Free S j) (hm : Forward W j) :
    (schedule S (turn j W)).L s (rank W j) = S-(j+1) := by
  rw [Schedule.L,terminal (kept hj hw),(forward_swap hw hj hm).move,(rank_mem hw hm.1).2]

theorem formulaY (s S h p : ℕ) (k : ℤ) :
    Formula s S (onY s S h p k) (right S h p k) := by
  intro W hw j hj hm
  obtain ⟨q,hq,_⟩ := (forward_swap hw hj hm).phases h p
  rw [moved_length hw hj hm] at hq
  exact ⟨k*q,by rw [onY,onY,← mul_sub,hq,right,Int.cast_mul,mul_add]⟩

theorem formulaX (s S h p : ℕ) (k : ℤ) :
    Formula s S (onX s S h p k) (left S h p k) := by
  intro W hw j hj hm
  obtain ⟨q,_,hq⟩ := (forward_swap hw hj hm).phases h p
  rw [moved_length hw hj hm] at hq
  exact ⟨k*q,by rw [onX,onX,← mul_sub,hq,left,Int.cast_mul,mul_add]⟩

end

end Collatz.Matching
