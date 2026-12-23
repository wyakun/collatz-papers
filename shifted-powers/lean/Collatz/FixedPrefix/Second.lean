module

public import Collatz.FixedPrefix.Totals

/-!
# The odd-parameter layer for the shift by two
-/

@[expose] public section

namespace Collatz.FixedPrefix

open Finset Classical Powers Rates SquareProfile SquareProfile.Condition Collatz.Bridge Collatz.Bridge.Line Real Filter Topology

noncomputable section

variable {n t d k : ℕ}

def before (d k : ℕ) : Bits (d*k + zeros d) := fun i => Second.forced d k i.val

lemma glued (hf : d*k + zeros d + free d k t = t) (w : Bits (free d k t)) :
    Second.pattern d k t w = Fin.append (before d k) w ∘ Fin.cast hf.symm := by
  funext i
  rw [Second.pattern,Function.comp_apply]
  split_ifs with hi
  · rw [show Fin.cast hf.symm i =
      Fin.castAdd (free d k t) (⟨i.val,hi⟩ : Fin (d*k+zeros d)) from rfl,Fin.append_left]
    rfl
  have hj : i.val-(d*k+zeros d) < free d k t := by omega
  rw [show Fin.cast hf.symm i =
      Fin.natAdd (d*k+zeros d) (⟨_,hj⟩ : Fin (free d k t)) by
        apply Fin.ext
        simp only [Fin.val_cast,Fin.val_natAdd]
        omega,Fin.append_right]

lemma count_cast {l : ℕ} (hf : l = t) (v : Bits l) :
    count (v ∘ Fin.cast hf.symm) = count v := by subst t; rfl

lemma event_cast {l : ℕ} (hf : l = t) (v : Bits l) (c : Condition) :
    event c (v ∘ Fin.cast hf.symm) ↔ event c v := by subst t; rfl

lemma before_odd (d : ℕ) : before d 0 = allOdd (d*0+zeros d) := by
  funext i
  simp [before,Second.forced,allOdd]

lemma odd_test (ht : d*0 + zeros d ≤ t) (c : Condition) (w : Bits (free d 0 t)) :
    event c (Second.pattern d 0 t w) ↔ keep c (d*0+zeros d) (d*0+zeros d) t w := by
  have h := zeros_pos d
  have hf : d*0+zeros d+free d 0 t = t := Nat.add_sub_of_le ht
  rw [glued hf,event_cast hf,before_odd,
    viable (by omega : 0 < d*0+zeros d) _ w (allOdd_safe _) c,
    show count (allOdd (d*0+zeros d)) = d*0+zeros d from ones_allOdd le_rfl]
  exact (congrArg (fun j => keep c (d*0+zeros d) (d*0+zeros d) j w) hf).to_iff

def tally (c : Condition) (d t : ℕ) :=
  Second.contribution d 0 t (fun w => if event c w then 1 else 0)

def oddMass (c : Condition) (d t : ℕ) := (tally c d t:ℝ)/2^t

theorem odd_layer (hd : 0 < d) (ht : zeros d ≤ t) (c : Condition) :
    oddMass c d t = (1/2) * chance c (zeros d) (zeros d) t := by
  have hp := zeros_pos d
  have hf := free_le hd 0 t
  have hh : d*0+zeros d ≤ t := by simpa using ht
  have hs : (2:ℝ)^(t-0-1-free d 0 t)*2*2^free d 0 t = 2^t := by
    rw [← pow_succ,← pow_add]
    congr 1
    omega
  have he : chance c (zeros d) (zeros d) t =
      fair (L := free d 0 t) (keep c (d*0+zeros d) (d*0+zeros d) t) := by
    unfold chance Powers.free
    rw [Nat.mul_zero,Nat.zero_add]
  rw [oddMass,tally,Second.contribution,he,fair]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,odd_test hh,mul_sum,Finset.sum_div]
  apply sum_congr rfl
  intro w _
  split
  · rw [← hs]
    field_simp
  simp

end

end Collatz.FixedPrefix
