module

public import Records.Cap

/-! Lower certificates. A reverse traversal checks every gap, both terminal parities and the two affine coefficients by natural-number arithmetic. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Examples

variable {n k y x z p r q g a : ℕ} {f m : ℝ}

def reverseWalk (x : ℕ) : ℕ → List ℕ → Bool
  | y, [] => decide (x = y ∧ y%2=1)
  | y, a :: w => decide (y%2=1 ∧ 0<a ∧ 2^a*y%3=1) && reverseWalk x (prev y a) w

def bottom : List ℕ → ℕ
  | [] => 1
  | a :: w => 2^a * bottom w

def top : List ℕ → ℕ
  | [] => 0
  | _ :: w => 3*top w+bottom w

lemma bottom_pos (w : List ℕ) : 0 < (bottom w:ℝ) := by
  induction w <;> rw [bottom] <;> push_cast <;> positivity

lemma from_walk {w : List ℕ} (h : reverseWalk x y w = true) :
    Path x y w.length (3^w.length/(bottom w:ℝ)) ((top w:ℝ)/bottom w) := by
  induction w generalizing y with
  | nil =>
    rw [reverseWalk,decide_eq_true_eq] at h
    obtain ⟨rfl,hy⟩ := h
    simpa [bottom,top] using Path.nil x hy
  | cons a w ih =>
    rw [reverseWalk,Bool.and_eq_true,decide_eq_true_eq] at h
    have hq := (ih h.2).snoc h.1.1 h.1.2.1 (legal_step h.1.2).2
    have hb := bottom_pos w
    rw [List.length_cons,top,bottom,pow_succ]
    push_cast
    convert hq using 1
    · unfold scale; ring
    · unfold up; field_simp

theorem exact_path (x y n g p q : ℕ) (w : List ℕ)
    (h : reverseWalk x y w.reverse = true ∧ w.reverse.length = n ∧
      3^n = g ∧ top w.reverse = p ∧ bottom w.reverse = q) :
    Path x y n ((g:ℝ)/q) ((p:ℝ)/q) := by
  have hp := from_walk h.1
  rw [h.2.1,h.2.2.2.1,h.2.2.2.2] at hp
  rw [← h.2.2.1,Nat.cast_pow,Nat.cast_ofNat]
  exact hp

end Examples

end
end Collatz.B2
