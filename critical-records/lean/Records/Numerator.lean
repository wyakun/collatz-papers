module

public import Collatz.Exchange.FreeWord
public import Collatz.Opportunities.Comparison

/-! The affine numerator of arbitrary shortcut bits, including a leading zero.
The padded subset in B is read in increasing time order. -/

@[expose] public section

namespace Collatz.B2

open Rates Powers Exchange Exchange.FreeWord Matching Rees Opportunities Function

noncomputable section

variable {d l : ℕ}

/-- The encoding in Opportunities reads from the right. -/
def pad (w : Bits d) := place (revBits w)

lemma pad_mem (w : Bits d) : pad w ∈ words (count w + 1) (d+1) :=
  place_mem _ (count_rev w)

lemma pad_bit (w : Bits d) (j : Fin d) :
    j.val+1 ∈ pad w ↔ w j = true := by
  have ht := j.rev.isLt
  have he : d - j.rev.val = j.val+1 := by rw [Fin.val_rev]; omega
  have h := place_bit (revBits w) ht
  rw [he] at h
  simp only [letter, dite_eq_left ht] at h
  change j.val+1 ∈ place (revBits w) ↔ w j.rev.rev = true at h
  rw [Fin.rev_rev] at h
  exact h

def num (w : Bits d) := (localWord d (pad w)).B (count w)

lemma count_bits (x d : ℕ) : count (bits x d) = oddCount x d := ones_bits x le_rfl

lemma num_bits (x d : ℕ) : num (bits x d) = offset x d := by
  let w := bits x d
  let F := localWord d (pad w)
  have hf : F.E (count w) = d := local_end (pad_mem w)
  have ht (j : ℕ) (hj : j < d) :
      T^[j] x % 2 = 1 ↔ ∃ i < count w, F.E i = j := by
    rw [← local_bits (pad_mem w) j, pad_bit w ⟨j,hj⟩]
    simp [w,bits]
  have h : F.Follows (count w) x := by
    funext j
    apply decide_eq_decide.mpr
    rw [ht j.val (j.isLt.trans_eq hf)]
    exact ⟨fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩,fun ⟨i,e⟩ => ⟨i,i.isLt,e⟩⟩
  have he := h.affine (le_refl (count w))
  rw [hf,show M (count w) = 3^(oddCount x d) by rw [M,show count w = _ from count_bits x d]] at he
  exact Nat.add_left_cancel (he.symm.trans (affine x d))

lemma realize (w : Bits d) : ∃ x, bits x d = w := by
  obtain ⟨x,hx⟩ := (parity_bijective d).surjective w
  exact ⟨x.val,hx⟩

lemma append_bits (x l d : ℕ) :
    bits x (l+d) = Fin.append (bits x l) (bits (T^[l] x) d) := by
  funext i
  refine Fin.addCases (motive := fun j => bits x (l+d) j =
    Fin.append (bits x l) (bits (T^[l] x) d) j) ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    rfl
  · intro j
    rw [Fin.append_right]
    simp only [bits,Fin.val_natAdd,Nat.add_comm l,iterate_add_apply]

theorem num_append (u : Bits l) (v : Bits d) :
    num (Fin.append u v) = M (count v) * num u + N l * num v := by
  obtain ⟨x,hx⟩ := realize (Fin.append u v)
  rw [append_bits] at hx
  have hh := (Fin.appendEquiv l d).injective
    (show Fin.appendEquiv l d (bits x l,bits (T^[l] x) d) = Fin.appendEquiv l d (u,v) from hx)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hh
  have hc := count_append (bits x l) (bits (T^[l] x) d)
  rw [← append_bits,count_bits,count_bits,count_bits] at hc
  rw [← append_bits,num_bits,num_bits,num_bits,count_bits,M,N]
  have ha := affine x (l+d)
  rw [hc,Nat.pow_add,Nat.pow_add,show T^[l+d] x = T^[d] (T^[l] x) by
    rw [Nat.add_comm,iterate_add_apply]] at ha
  have hb := affine (T^[l] x) d
  have hj := affine x l
  linarith only [ha,congrArg (fun q => 2^l * q) hb,
    congrArg (fun q => 3^(oddCount (T^[l] x) d) * q) hj]

theorem num_injective {u v : Bits d} (hc : count u = count v) (hn : num u = num v) :
    u = v := by
  obtain ⟨x,rfl⟩ := realize u
  obtain ⟨y,rfl⟩ := realize v
  rw [count_bits,count_bits] at hc
  rw [num_bits,num_bits] at hn
  have h (z : ℕ) : 3^(oddCount z d) * z + offset z d ≡ 0 [MOD 2^d] := by
    rw [← affine]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have hx := h x
  rw [hc,hn] at hx
  exact (bits_iff x y d).mpr (Nat.ModEq.cancel_left_of_coprime (coprime _ _)
    ((hx.trans (h y).symm).add_right_cancel' _))

end
end Collatz.B2
