module

public import Weights.Checks

/-! The witness consists of consecutive little-endian 32-bit words. This module fixes the bijection between the unit residues and the columns, and proves the round trip from finite tables to bytes. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

namespace Grid

def byteCount : ℕ := 4*(1152*nUnits)
abbrev Bytes := Fin byteCount → Fin 256

def residue (u : ℕ) := 3*(u/2)+1+u%2
def slot (r : ℕ) := r-1-r/3

variable {u r i j k : ℕ}

lemma residue_mem (hu : u < nUnits) : unit (residue u) := by
  change u < 354294 at hu
  change residue u < 531441 ∧ residue u % 3 ≠ 0
  unfold residue
  omega

lemma slot_residue (u : ℕ) : slot (residue u) = u := by
  unfold slot residue
  omega

lemma slot_lt (hr : unit r) : slot r < nUnits := by
  change r < 531441 ∧ r%3 ≠ 0 at hr
  change slot r < 354294
  unfold slot
  omega

lemma residue_slot (hr : unit r) : residue (slot r) = r := by
  unfold slot residue
  have := hr.2
  omega

def byte (b : Bytes) (i : ℕ) := (b ⟨i%byteCount, Nat.mod_lt _ (by decide)⟩).val

def word (b : Bytes) (j : ℕ) :=
  byte b (4*j) + 256*(byte b (4*j+1) + 256*(byte b (4*j+2) + 256*byte b (4*j+3)))

def flatten (v : Table) (j : ℕ) :=
  (v ⟨j/nUnits%1152,Nat.mod_lt _ (by decide)⟩ ⟨j%nUnits,Nat.mod_lt _ (by decide)⟩).val

def encode (v : Table) : Bytes := fun i =>
  ⟨flatten v (i.val/4) / 256^(i.val%4) % 256,Nat.mod_lt _ (by decide)⟩

lemma offset_lt (hi : i < 1152) (hu : u < nUnits) : i*nUnits+u < 1152*nUnits := by
  change u < 354294 at hu
  change i*354294+u < 1152*354294
  omega

lemma encode_byte (v : Table) (hj : j < 1152*nUnits) (hk : k < 4) :
    byte (encode v) (4*j+k) = flatten v j / 256^k % 256 := by
  have h : 4*j+k < byteCount := by unfold byteCount; omega
  simp only [byte,encode,Nat.mod_eq_of_lt h, show (4*j+k)/4=j by omega,
    show (4*j+k)%4 = k by omega]

lemma four_bytes (x : ℕ) (hx : x < 3*val) :
    x%256 + 256*(x/256%256 + 256*(x/65536%256 + 256*(x/16777216%256))) = x := by
  change x < 300000000 at hx
  omega

theorem word_encode (v : Table) (hj : j < 1152*nUnits) :
    word (encode v) j = flatten v j := by
  unfold word
  rw [show byte (encode v) (4*j) = flatten v j / 256^0 % 256 from
    encode_byte v hj (by decide : 0 < 4), encode_byte v hj (by decide : 1 < 4),
    encode_byte v hj (by decide : 2 < 4),encode_byte v hj (by decide : 3 < 4)]
  rw [pow_zero,Nat.div_one]
  exact four_bytes _ (v _ _).isLt

def wordSize (b : Bytes) := ∀ j < 1152*nUnits, word b j < 3*val

def decode (b : Bytes) (h : wordSize b) : Table := fun i u =>
  ⟨word b (i.val*nUnits+u.val),h _ (offset_lt i.isLt u.isLt)⟩

theorem encode_size (v : Table) : wordSize (encode v) := by
  intro j hj
  rw [word_encode v hj]
  exact (v _ _).isLt

lemma flatten_apply (v : Table) (i : Fin 1152) (u : Fin nUnits) :
    flatten v (i.val*nUnits+u.val) = (v i u).val := by
  have hr := u.isLt
  have hi := i.isLt
  have h1 : (i.val*nUnits+u.val)/nUnits%1152 = i.val := by
    change u.val < 354294 at hr
    change (i.val*354294+u.val)/354294%1152 = i.val
    omega
  have h2 : (i.val*nUnits+u.val)%nUnits = u.val := by
    change u.val < 354294 at hr
    change (i.val*354294+u.val)%354294 = u.val
    omega
  unfold flatten
  congr 2 <;> exact Fin.ext (by assumption)

theorem decode_encode (v : Table) : decode (encode v) (encode_size v) = v := by
  funext i u
  apply Fin.ext
  exact (word_encode v (offset_lt i.isLt u.isLt)).trans (flatten_apply v i u)

def readWord (b : Bytes) (i r : ℕ) := word b ((i-1)*nUnits+slot r)

theorem read_decode (b : Bytes) (h : wordSize b) (hi : cell i) (hr : unit r) :
    readV (decode b h) i r = readWord b i r := by
  have hl : i-1 < 1152 := by obtain ⟨_,_⟩ := hi; omega
  unfold readV decode readWord
  change word b ((i-1)%1152*nUnits+slot r%nUnits) = _
  rw [Nat.mod_eq_of_lt hl,Nat.mod_eq_of_lt (slot_lt hr)]

end Grid

end
end Collatz.Weights
