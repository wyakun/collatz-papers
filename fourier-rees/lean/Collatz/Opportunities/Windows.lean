module

public import Collatz.Opportunities.Joint

/-!
# Scores determined by the past and a fixed window
-/

@[expose] public section

namespace Collatz.Opportunities

open Finset Powers Rates Real

noncomputable section

variable {m n d t k : ℕ}

def letter (w : Bits n) (t : ℕ) := if h : t < n then w ⟨t,h⟩ else false

def crop (d : ℕ) (w : Bits n) (t : ℕ) : Bits d := fun j => letter w (t+j)

lemma crop_letter (w : Bits n) (t : ℕ) (hk : k < d) :
    letter (crop d w t) k = letter w (t+k) := dite_eq_left hk

lemma add_one (w : Bits n) (ht : t < n) :
    ones w (t+1) = ones w t + (letter w t).toNat := by
  rw [letter,dite_eq_left ht,ones_succ _ ht]

lemma crop_ones (w : Bits n) (ht : t+d ≤ n) (hk : k ≤ d) :
    ones w (t+k) = ones w t + ones (crop d w t) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,add_one w (by omega),ih (by omega),
      add_one _ hk,crop_letter _ _ hk,Nat.add_assoc]

lemma crop_left (u : Bits m) (v : Bits n) (h : t+d ≤ m) :
    crop d (Fin.append u v) t = crop d u t := by
  funext i
  have hi : t+i.val < m := by omega
  change letter (Fin.append u v) (t+i.val) = letter u (t+i.val)
  rw [letter,dite_eq_left (by omega : t+i.val < m+n),letter,dite_eq_left hi]
  exact Fin.append_left u v (⟨t+i,hi⟩ : Fin m)

lemma crop_right (u : Bits m) (v : Bits n) (h : d ≤ n) :
    crop d (Fin.append u v) m = crop d v 0 := by
  funext i
  have hi : i.val < n := by omega
  change letter (Fin.append u v) (m+i.val) = letter v (0+i.val)
  rw [zero_add,letter,dite_eq_left (by omega : m+i.val < m+n),letter,dite_eq_left hi]
  exact Fin.append_right u v (⟨i,hi⟩ : Fin n)

lemma crop_self (u : Bits m) : crop m u 0 = u := by
  funext i
  change letter u (0+i.val) = u i
  rw [zero_add,letter,dite_eq_left i.isLt]

abbrev Score (d : ℕ) := ℕ → ℕ → Bits d → Bits d → ℝ

def look (f : Score d) (s t : ℕ) (w z : Bits n) :=
  f (s-ones w t) (t+1) (crop d w t) (crop d z t)

lemma look_left (f : Score d) (s : ℕ) (w z : Bits m) (u v : Bits n)
    (h : t+d ≤ m) :
    look f s t (Fin.append w u) (Fin.append z v) = look f s t w z := by
  rw [look,ones_append_left w u (by omega),crop_left w u h,crop_left z v h]
  rfl

def Local (p : ℝ) (f : Score d) :=
  ∀ i l, pair p (fun w z => exp (f i l w z)) ≤ 1

theorem Local.next {f : Score d} {p : ℝ} (hf : Local p f) (s : ℕ)
    (w z : Bits m) (h : d ≤ n) :
    pair p (fun u v : Bits n =>
      exp (look f s m (Fin.append w u) (Fin.append z v))) ≤ 1 := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pair_append]
  simp only [look,ones_append_left w _ le_rfl,crop_right _ _ (Nat.le_add_right d r),
    crop_left _ _ (show 0+d ≤ d by omega),crop_self,pair_const]
  exact hf _ _

end

end Collatz.Opportunities
