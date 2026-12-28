module

public import Histories.Representative
public import Mathlib.Data.Int.GCD

/-! Exact coding by positive exponent words, in both directions. The empty word is allowed. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def offset : List ℕ → ℕ
  | [] => 0
  | a :: w => 3^w.length + 2^a * offset w

def Positive (w : List ℕ) := ∀ a ∈ w, 0 < a
def Realizes (w : List ℕ) (x : ℕ) := x%2=1 ∧ itinerary w.length x = w

variable {w : List ℕ}

lemma positive_actual (hx : x%2=1) (n : ℕ) : Positive (itinerary n x) := by
  induction n generalizing x with
  | zero => simp [Positive,itinerary]
  | succ n ih =>
    simp only [Positive,itinerary,List.mem_cons]
    rintro a (rfl|h)
    · exact exp_pos' hx
    exact ih (odd_part x) a h

lemma offset_odd (ha : 0 < a) (w : List ℕ) : offset (a :: w) % 2 = 1 := by
  have h : 3^w.length%2 = 1 := by rw [Nat.pow_mod];simp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [offset,pow_succ',mul_assoc]
  omega

lemma coded (h : Realizes w x) :
    2^w.sum*U^[w.length] x = 3^w.length*x + offset w := by
  induction w generalizing x with
  | nil => simp [offset]
  | cons a w ih =>
    obtain ⟨_,h⟩ := h
    rw [List.length_cons,itinerary,List.cons.injEq] at h
    obtain ⟨rfl,h⟩ := h
    rw [List.sum_cons,List.length_cons,iterate_succ_apply,pow_add,mul_assoc,
      ih ⟨odd_part x,h⟩,offset,pow_succ]
    have he := exponent_eq x
    nlinarith only [congrArg (fun v : ℕ => 3^w.length*v) he]

lemma read_code (hw : Positive w) (hy : y%2=1)
    (he : 2^w.sum*y = 3^w.length*x + offset w) :
    Realizes w x ∧ U^[w.length] x = y := by
  induction w generalizing x with
  | nil =>
    simp [offset] at he
    subst x
    exact ⟨⟨hy,rfl⟩,rfl⟩
  | cons a w ih =>
    have ha := hw a (by simp)
    rw [List.sum_cons,List.length_cons,pow_add,mul_assoc,offset,pow_succ] at he
    have hs : 2^a * (2^w.sum*y) = 3^w.length*(3*x+1) + 2^a * offset w := by
      rw [he]; ring
    have hd : 2^a ∣ 3^w.length*(3*x+1) :=
      (Nat.dvd_add_iff_left (dvd_mul_right _ (offset w))).mpr
        ⟨_,hs.symm⟩
    obtain ⟨z,hz⟩ := (((by decide : Nat.Coprime 2 3).pow_left a).pow_right
      w.length).dvd_of_dvd_mul_left hd
    rw [hz,mul_left_comm (3^w.length),← mul_add] at hs
    have hh := Nat.eq_of_mul_eq_mul_left (by positivity) hs
    obtain ⟨⟨ho,hi⟩,hu⟩ := ih (fun b hb => hw b (List.mem_cons_of_mem _ hb)) hh
    obtain ⟨he',ha'⟩ := step_values hz.symm ho
    have hx := (legal_step (step_legal ha hz.symm).1).1
    rw [(step_legal ha hz.symm).2] at hx
    simp only [Realizes,List.length_cons,itinerary,ha',he',hi,hx,iterate_succ_apply,hu,
      and_self]

def CodeAt (w : List ℕ) (x : ℕ) :=
  3^w.length*x + offset w ≡ 2^w.sum [MOD 2^(w.sum+1)]

theorem code_iff (hw : Positive w) : Realizes w x ↔ CodeAt w x := by
  constructor
  · intro h
    rw [CodeAt,← coded h,pow_succ]
    have he : U^[w.length] x ≡ 1 [MOD 2] := odd_iter h.1 _
    simpa only [mul_one] using he.mul_left' (2^w.sum)
  intro h
  have hs : 2^w.sum ∣ 3^w.length*x+offset w := by
    apply Nat.modEq_zero_iff_dvd.mp
    exact (h.of_dvd (pow_dvd_pow 2 (Nat.le_succ _))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  obtain ⟨y,hy⟩ := hs
  unfold CodeAt at h
  rw [hy,pow_succ] at h
  have hy' : y ≡ 1 [MOD 2] := by
    apply Nat.ModEq.mul_left_cancel' (by positivity : 2^w.sum ≠ 0)
    rwa [mul_one]
  exact (read_code hw (y := y) hy' hy.symm).1

end
end Collatz.Histories
