module

public import Collatz.Exchange.Interior

/-!
# Removing the fixed initial one

Encode an unrestricted block of length d by inserting one at position
zero and numbering the original letters from 1 to d. This is a bijection.
The new position is only a device for sampling and is never exchanged.
The original schedule is obtained by deleting it and reindexing from zero.
-/

@[expose] public section

namespace Collatz.Exchange.FreeWord

open Finset Rees Fourier Matching

noncomputable section

variable {s d h p i j : ℕ} {W : Word} {F : Schedule}

def blocks (s d : ℕ) : Finset Word := ((range (d+1)).erase 0).powersetCard s

lemma remove_mem (hw : W ∈ words (s+1) (d+1)) :
    W.erase 0 ∈ blocks s d := by
  obtain ⟨h₁,h₂,h₃⟩ := good.mp hw
  rw [blocks,mem_powersetCard,card_erase_of_mem h₃,h₂]
  exact ⟨erase_subset_erase _ h₁,rfl⟩

lemma zero_absent (hw : W ∈ blocks s d) : 0 ∉ W :=
  fun hc => notMem_erase _ _ ((mem_powersetCard.mp hw).1 hc)

lemma insert_mem (hw : W ∈ blocks s d) :
    insert 0 W ∈ words (s+1) (d+1) := by
  obtain ⟨h₁,h₂⟩ := mem_powersetCard.mp hw
  apply good.mpr
  rw [card_insert_of_notMem (zero_absent hw),h₂]
  exact ⟨insert_subset (mem_range.mpr (Nat.succ_pos _)) (h₁.trans (erase_subset _ _)),
    rfl,mem_insert_self _ _⟩

def padding (s d : ℕ) : ↥(blocks s d) ≃ ↥(words (s+1) (d+1)) where
  toFun W := ⟨insert 0 W.val,insert_mem W.property⟩
  invFun W := ⟨W.val.erase 0,remove_mem W.property⟩
  left_inv W := Subtype.ext (erase_insert (zero_absent W.property))
  right_inv W := Subtype.ext (insert_erase (good.mp W.property).2.2)

theorem erase_turn (hj : 0 < j) (W : Word) :
    (turn j W).erase 0 = turn j (W.erase 0) := by
  ext k
  rw [mem_erase,turn_iff,turn_iff,mem_erase]
  have hz : Equiv.swap j (j+1) 0 = 0 := Equiv.swap_apply_of_ne_of_ne hj.ne (by omega)
  rw [show Equiv.swap j (j+1) k ≠ 0 ↔ k ≠ 0 by
    conv_lhs => rhs; rw [← hz]
    exact (Equiv.swap j (j+1)).injective.ne_iff]

/-- The positions of the original ones, with the original endpoint. -/
def unpad (F : Schedule) : Schedule where
  E i := F.E (i+1) - 1
  inc := by
    intro i j hij
    change F.E (i+1) - 1 < F.E (j+1) - 1
    have hi : F.E 0 < F.E (i+1) := F.inc (Nat.zero_lt_succ i)
    have hj : F.E (i+1) < F.E (j+1) := F.inc (Nat.succ_lt_succ hij)
    omega

def localWord (d : ℕ) (W : Word) := unpad (schedule (d+1) W)

lemma shift (F : Schedule) (i : ℕ) : F.E (i+1) = 1 + (unpad F).E i := by
  change F.E (i+1) = 1 + (F.E (i+1) - 1)
  have ht : F.E 0 < F.E (i+1) := F.inc (Nat.zero_lt_succ i)
  omega

theorem local_bits (hw : W ∈ words (s+1) (d+1)) (j : ℕ) :
    j+1 ∈ W ↔ ∃ i < s, (localWord d W).E i = j := by
  rw [occurs hw]
  constructor
  · rintro ⟨i,hi,hj⟩
    cases i with
    | zero => rw [Matching.first hw] at hj; omega
    | succ i =>
      refine ⟨i,by omega,?_⟩
      rw [shift] at hj
      unfold localWord
      omega
  rintro ⟨i,hi,hj⟩
  refine ⟨i+1,by omega,?_⟩
  rw [shift]
  unfold localWord at hj
  omega

lemma local_end (hw : W ∈ words (s+1) (d+1)) : (localWord d W).E s = d := by
  change (schedule (d+1) W).E (s+1) - 1 = d
  rw [terminal hw]
  omega

lemma numerator (h0 : F.E 0 = 0) (s : ℕ) :
    F.B (s+1) = M s + 2 * (unpad F).B s := by
  induction s with
  | zero => rw [F.B_succ,F.B_zero,h0,Schedule.B_zero]; rfl
  | succ s ih =>
    rw [F.B_succ,ih,M_succ,Schedule.B_succ,shift,N_add]
    change 3 * (M s + 2 * (unpad F).B s) + 2 * _ = _
    ring

/-- The offset depends only on the two sizes and the two fixed exponents. -/
def offset (s d h p : ℕ) := Interior.angle (s+h) (d+1+p) (M s)

theorem triple_mod (hs : 0 < s) (h0 : F.E 0 = 0) (ht : F.E (s+1) = d+1) (h p : ℕ) :
    3 * F.source (s+1) h p ≡ 2 * (unpad F).source s h p +
      Interior.residue (s+h) (d+1+p) (M s) [MOD N (d+1+p)] := by
  have hu : (unpad F).E s = d := by
    change F.E (s+1) - 1 = d
    rw [ht]; omega
  have h₁ : M (s+h) * (3 * F.source (s+1) h p) + (M s + 2 * (unpad F).B s) ≡
      0 [MOD N (d+1+p)] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    refine ⟨F.target (s+1) h p,?_⟩
    rw [N_add,← ht,F.enlarged_pair,M_succ,numerator h0,M_add]
    ring
  have h₂ : M (s+h) * (2 * (unpad F).source s h p) + 2 * (unpad F).B s ≡
      0 [MOD N (d+1+p)] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    refine ⟨(unpad F).target s h p,?_⟩
    rw [N_add,N_succ,← hu,M_add]
    calc
      _ = 2 * (M s * M h * (unpad F).source s h p + (unpad F).B s) := by ring
      _ = _ := by rw [← Schedule.enlarged_pair]; ring
  have h₃ := h₂.add (Interior.residue_spec (by omega : 0 < s+h) (d+1+p) (M s))
  rw [zero_add,add_add_add_comm,← mul_add,add_comm (2*(unpad F).B s)] at h₃
  exact Nat.ModEq.cancel_left_of_coprime (coprime _ _)
    ((h₁.trans h₃.symm).add_right_cancel' _)

theorem triple (hs : 0 < s) (hw : W ∈ words (s+1) (d+1)) (h p : ℕ) :
    ∃ z : ℤ, 3 * (schedule (d+1) W).X (s+1) h p =
      (localWord d W).X s h p + offset s d h p + z := by
  obtain ⟨z,hz⟩ := Nat.modEq_iff_dvd.mp (triple_mod hs (Matching.first hw) (terminal hw) h p).symm
  refine ⟨z,?_⟩
  have he := congrArg (fun x : ℤ => (x:ℝ)) hz
  simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,Nat.cast_mul,Nat.cast_add,
    Nat.cast_ofNat] at he
  rw [Schedule.X,Schedule.X,offset,Interior.angle,terminal hw,local_end hw]
  rw [N_add (d+1) p,N_succ] at he ⊢
  push_cast at he ⊢
  have hn := N_real d
  have hp := N_real p
  unfold localWord
  field_simp
  linarith only [he]

end

end Collatz.Exchange.FreeWord
