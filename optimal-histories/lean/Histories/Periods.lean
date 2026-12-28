module

public import Histories.Code

/-! Positive starts and endpoints are two full congruence classes. They run in parallel from their least representatives. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

variable {w : List ℕ}

lemma linear_residue (hc : Nat.Coprime a m) (hm : 1 < m) (b c : ℕ) :
    ∃ x < m, a*x+b ≡ c [MOD m] := by
  obtain ⟨u,_,hu⟩ := Nat.exists_mul_mod_eq_one_of_coprime hc hm
  have he : a*u ≡ 1 [MOD m] := hu.trans (Nat.mod_eq_of_lt hm).symm
  let d := m*b+c-b
  let x := u*d%m
  refine ⟨x,Nat.mod_lt _ (by omega),?_⟩
  have hx : x ≡ u*d [MOD m] := Nat.mod_mod _ _
  apply ((hx.mul_left a).add_right b).trans
  rw [← mul_assoc]
  apply ((he.mul_right d).add_right b).trans
  have hle : b ≤ m*b+c := by
    have := Nat.le_mul_of_pos_left b (by omega : 0 < m)
    omega
  rw [one_mul,show d+b = m*b+c from Nat.sub_add_cancel hle]
  simp [Nat.ModEq]

lemma least_start (hw : Positive w) : ∃ x < 2^(w.sum+1), Realizes w x := by
  obtain ⟨x,hx,h⟩ := linear_residue (((by decide : Nat.Coprime 3 2).pow_left
    w.length).pow_right (w.sum+1)) (Nat.one_lt_pow (by omega) (by decide))
    (offset w) (2^w.sum)
  exact ⟨x,hx,(code_iff hw).mpr h⟩

lemma word_mod (hw : Positive w) (hx : Realizes w x) (hz : Realizes w z) :
    x ≡ z [MOD 2^(w.sum+1)] := by
  have hh := ((code_iff hw).mp hx).trans ((code_iff hw).mp hz).symm
  exact Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 2 3).pow_left (w.sum+1)).pow_right w.length)
    (hh.add_right_cancel' _)

lemma translate_word (hx : Realizes w x) (j : ℕ) :
    Realizes w (x+2^(w.sum+1)*j) ∧
    U^[w.length] (x+2^(w.sum+1)*j) = U^[w.length] x + (2*3^w.length)*j := by
  have h := translate w.length x j
  dsimp only at h
  rw [hx.2,show x+2^w.sum*(2*j) = x+2^(w.sum+1)*j by rw [pow_succ,mul_assoc]] at h
  refine ⟨⟨?_,h.2⟩,h.1.trans (by ring)⟩
  have ho := hx.1
  rw [pow_succ',mul_assoc]
  omega

theorem periods (hw : Positive w) :
    ∃ X Y : ℕ, X < 2^(w.sum+1) ∧ Y ∈ rows w.length ∧
    ∀ x y, (Realizes w x ∧ U^[w.length] x = y) ↔
      ∃ j : ℕ, x = X+2^(w.sum+1)*j ∧ y = Y+(2*3^w.length)*j := by
  obtain ⟨X,hlt,hX⟩ := least_start hw
  have hY : U^[w.length] X ∈ rows w.length := by
    rw [mem_rows,least_iff hX.1,dur,hX.2]
    exact ⟨hlt,odd_iter hX.1 _⟩
  refine ⟨X,_,hlt,hY,?_⟩
  intro x y
  constructor
  · rintro ⟨hx,rfl⟩
    have he := word_mod hw hX hx
    obtain ⟨j,rfl⟩ := (Nat.modEq_iff_exists_eq_add (he.le_of_lt_add (by omega))).mp he
    exact ⟨j,rfl,(translate_word hX j).2⟩
  rintro ⟨j,rfl,rfl⟩
  exact translate_word hX j

end
end Collatz.Histories
