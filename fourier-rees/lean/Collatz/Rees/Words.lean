module

public import Collatz.Rees.Schedule

/-!
# Words on a prescribed set of positions

The parity coding theorem of the basic library supplies a residue
class. We recover the actual affine map on it, keeping the multiples
of two before the first one and after the last one.
-/

@[expose] public section

namespace Collatz.Rees.Schedule

open Function

variable (F : Schedule)

def word (s : ℕ) : Bits (F.E s) :=
  fun t => decide (∃ i : Fin s, F.E i.val = t.val)

def Follows (s x : ℕ) := bits x (F.E s) = F.word s

lemma exists_start (s : ℕ) : ∃ x, x < N (F.E s) ∧ F.Follows s x := by
  obtain ⟨x,hx⟩ := (parity_bijective _).surjective (F.word s)
  exact ⟨x,x.isLt,hx⟩

variable {F} {s x i j k : ℕ}

lemma Follows.iff_mod (h : F.Follows s x) (y : ℕ) :
    F.Follows s y ↔ y ≡ x [MOD N (F.E s)] := by
  unfold Follows at *
  rw [← h,bits_iff]

lemma Follows.at_time (h : F.Follows s x) (hj : j < F.E s) :
    T^[j] x % 2 = 1 ↔ ∃ i, i < s ∧ F.E i = j := by
  have e := congrFun h ⟨j,hj⟩
  have he : T^[j] x % 2 = 1 ↔ ∃ i : Fin s, F.E i.val = j := by
    change decide (T^[j] x % 2 = 1) = decide (∃ i : Fin s, F.E i.val = j) at e
    constructor
    · intro h'
      exact of_decide_eq_true (by rw [← e]; exact decide_eq_true h')
    · intro h'
      exact of_decide_eq_true (by rw [e]; exact decide_eq_true h')
  rw [he]
  exact ⟨fun ⟨t,h⟩ => ⟨t,t.isLt,h⟩,fun ⟨t,ht,h⟩ => ⟨⟨t,ht⟩,h⟩⟩

lemma Follows.at_one (h : F.Follows s x) (hi : i < s) :
    T^[F.E i] x % 2 = 1 :=
  (h.at_time (F.inc hi)).mpr ⟨i,hi,rfl⟩

lemma Follows.between (h : F.Follows s x) (hi : i < s)
    (h₁ : F.E i < j) (h₂ : j < F.E (i+1)) : T^[j] x % 2 = 0 := by
  have hj := h₂.trans_le (F.inc.monotone hi)
  by_contra hn
  obtain ⟨t,_,rfl⟩ := (h.at_time hj).mp (by omega)
  have := F.inc.lt_iff_lt.mp h₁
  have := F.inc.lt_iff_lt.mp h₂
  omega

lemma even_stretch (h : i ≤ j) (he : ∀ t, i ≤ t → t < j → T^[t] x % 2 = 0) :
    N j * T^[j] x = N i * T^[i] x := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j hj ih =>
    rw [N_succ,iterate_succ_apply',Nat.mul_assoc,double_T_even (he j hj (Nat.lt_succ_self _))]
    exact ih (fun t ht ht' => he t ht (by omega))

lemma Follows.leading (h : F.Follows s x) : N (F.E 0) * T^[F.E 0] x = x := by
  have e (j : ℕ) (_ : 0 ≤ j) (hj : j < F.E 0) : T^[j] x % 2 = 0 := by
    by_contra hn
    have hj' := hj.trans_le (F.inc.monotone (Nat.zero_le s))
    obtain ⟨t,_,rfl⟩ := (h.at_time hj').mp (by omega)
    exact hj.not_ge (F.inc.monotone (Nat.zero_le _))
  simpa [N] using even_stretch (Nat.zero_le _) e

lemma Follows.next_value (h : F.Follows s x) (hi : i < s) :
    N (F.E (i+1)) * T^[F.E (i+1)] x = N (F.E i) * (3 * T^[F.E i] x + 1) := by
  have e := even_stretch (show F.E i + 1 ≤ F.E (i+1) from F.inc (Nat.lt_succ_self _))
    (fun _ h1 h2 => h.between hi h1 h2)
  rwa [N_succ,iterate_succ_apply',Nat.mul_assoc,double_T_odd (h.at_one hi)] at e

theorem Follows.gap_value (h : F.Follows s x) (hi : i < s) :
    N (F.gap i) * T^[F.E (i+1)] x = 3 * T^[F.E i] x + 1 := by
  apply Nat.eq_of_mul_eq_mul_left (N_pos (F.E i))
  rw [← Nat.mul_assoc,← N_add,← F.next,h.next_value hi]

theorem Follows.affine (h : F.Follows s x) (hk : k ≤ s) :
    N (F.E k) * T^[F.E k] x = M k * x + F.B k := by
  induction k with
  | zero => simp [h.leading,M]
  | succ k ih =>
    rw [h.next_value hk,M_succ,F.B_succ]
    linarith only [ih (by omega)]

end Collatz.Rees.Schedule
