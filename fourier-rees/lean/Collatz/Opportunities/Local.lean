module

public import Collatz.Opportunities.Center

/-!
# The white pair and the selected pairs in its window
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

open Rees Precision Classical

def flag (P : Prop) : ℝ := if P then 1 else 0

lemma yes {P : Prop} (h : P) : flag P = 1 := ite_eq_left h

lemma no {P : Prop} (h : ¬P) : flag P = 0 := ite_eq_right h

lemma flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> norm_num

def markedAt (a b i l : ℕ) :=
  (b ≠ 0 ∧ ¬(2:ℤ) ∣ deltaW i l) ∨
  (b = 0 ∧ a ≠ 0 ∧ ¬(3:ℤ) ∣ deltaZ i l)

def mixed {n : ℕ} (w : Bits n) (t : ℕ) := letter w t ≠ letter w (t+1)

def successAt {n : ℕ} (a b i l : ℕ) (w z : Bits n) (k : ℕ) :=
  mixed w k ∧ letter z k = true ∧ letter z (k+1) = false ∧
  markedAt a b (i-ones w k) (l+k)

def hasMark (a b i l : ℕ) (w z : Bits 30) :=
  ∃ k, k < 29 ∧ successAt a b i l w z k

def prize (i l : ℕ) (w : Bits 30) := flag (δ < x i l ∧ mixed w 0)

variable {p : ℝ} {i l : ℕ}

lemma mixed_iff {n t : ℕ} (w : Bits n) (h : t+1 < n) :
    mixed w t ↔ ones w (t+2) = ones w t + 1 := by
  rw [add_one w h,add_one w (by omega : t < n),mixed]
  cases letter w t <;> cases letter w (t+1) <;> simp

lemma mixed_mean (hp : Bias p) :
    E p (fun w : Bits 30 => flag (mixed w 0)) ≤ 2*p := by
  have hb (w : Bits 30) : flag (mixed w 0) ≤ (ones w 2:ℝ) := by
    by_cases h : mixed w 0
    · have he : ones w 2 = 1 := by simpa using (mixed_iff w (by decide : 0+1 < 30)).mp h
      rw [yes h,he,Nat.cast_one]
    rw [no h]
    positivity
  apply (E_mono hp hb).trans
  rw [E_append 2 28]
  simp only [ones_append_left _ _ le_rfl,E_const]
  exact (mean p 2).le.trans_eq (by norm_num)

lemma prize_mean (hp : Bias p) (i l : ℕ) : E p (prize i l) ≤ 2*p := by
  apply le_trans _ (mixed_mean hp)
  apply E_mono hp
  intro w
  by_cases h : δ < x i l ∧ mixed w 0
  · rw [prize,yes h,yes h.2]
  rw [prize,no h]
  exact flag_nn _

lemma prize_dark (h : ¬δ < x i l) : E p (prize i l) = 0 := by
  unfold prize
  simp [flag,h]

end

end Collatz.Opportunities
