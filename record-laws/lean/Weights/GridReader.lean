module

public import Weights.GridSplit
public import Weights.RoundTrip

/-! Arithmetic of the streaming decoder. The argument z is a packed
little-endian integer. A step reads at most three new bytes. The
numerical layout theorem converts a given field count to a length. -/

@[expose] public section

namespace Collatz.Weights.Grid

open Finset Function

noncomputable section

variable {i n j a r s : ℕ}

/-- Bytes read upon completing the first j fields. -/
def octets (j : ℕ) := (22*j+7)/8

def residual (j : ℕ) := 8*octets j - 22*j

def toFetch (j : ℕ) := octets (j+1) - octets j

def carryAt (z j : ℕ) := z / 2^(22*j) % 2^(residual j)

def freshAt (z j : ℕ) := z / 2^(8*octets j) % 2^(8*toFetch j)

def bufferAt (z j : ℕ) := carryAt z j + 2^(residual j)*freshAt z j

theorem read_span (j : ℕ) : residual j < 8 ∧
    (toFetch j = 2 ∨ toFetch j = 3) ∧
    22*j+residual j = 8*octets j ∧
    residual j+8*toFetch j = 22+residual (j+1) := by
  unfold toFetch residual octets
  omega

lemma fill_octets (z k : ℕ) :
    z % 2^(8*(k+1)) = z % 256 + 256*((z/256) % 2^(8*k)) := by
  rw [show 8*(k+1)=8+8*k by omega,pow_add,Nat.mod_mul]
  rfl

lemma read_buffer (z j : ℕ) :
    bufferAt z j = z / 2^(22*j) % 2^(22+residual (j+1)) := by
  obtain ⟨_,_,he,hd⟩ := read_span j
  rw [← hd,pow_add,Nat.mod_mul,Nat.div_div_eq_div_mul,← pow_add,he]
  rfl

theorem read_field (z j : ℕ) :
    bufferAt z j % 2^22 = (extractField z j).val ∧
    bufferAt z j / 2^22 = carryAt z (j+1) ∧ bufferAt z j < 2^30 := by
  rw [read_buffer]
  refine ⟨?_,?_,(Nat.mod_lt _ (by positivity)).trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) (by have := (read_span (j+1)).1; omega))⟩
  · rw [pow_add,Nat.mod_mul_right_mod]; rfl
  · rw [pow_add,Nat.mod_mul_right_div_self,Nat.div_div_eq_div_mul,← pow_add,← Nat.mul_succ]
    rfl

theorem padding (hz : s < 2^(8*octets n)) :
    carryAt s n = 0 ↔ s < 2^(22*n) := by
  have hm : s / 2^(22*n) < 2^(residual n) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity),mul_comm,← pow_add,(read_span n).2.2.1]
    exact hz
  rw [carryAt,Nat.mod_eq_of_lt hm,Nat.div_eq_zero_iff,or_iff_right (by positivity)]

def streamed (z : ℕ) : ShortTable :=
  fun i u h => ⟨bufferAt z (serial ⟨(i,u),h⟩) % 2^22,Nat.mod_lt _ (by decide)⟩

theorem streamed_eq (z : ℕ) : streamed z = parse22 z := by
  funext i u h
  exact Fin.ext (read_field z (serial ⟨(i,u),h⟩)).1

theorem streamed_check (z : ℕ) :
    ShortCheck (parse22 z) ↔
      (∀ j < 1152, ∀ r, unit r →
       outlay (expand (streamed z)) (j+1) r < den * readV (expand (streamed z)) (j+1) r) ∧
      (∀ j < 128, ∀ r, unit r →
       splitCap (1025+j) (bandSum (expand (streamed z)) (1025+j) r)) := by
  rw [streamed_eq,short_iff,split_check]

theorem position_bound (x : Site) :
    22*serial x < 2^34 ∧ octets (serial x+1) < 2^31 := by
  have h : colBase nUnits ≤ nUnits*1152 := by
    have hh : colBase nUnits ≤ ∑ _ ∈ range nUnits, 1152 :=
      sum_le_sum fun _ _ => Nat.sub_le _ _
    simpa using hh
  have hp := serial_lt x
  change colBase nUnits ≤ 354294*1152 at h
  unfold octets
  omega

theorem reported_layout :
    octets 313677563 = 862613299 ∧ residual 313677563 = 6 ∧
    22*313677562/8 = 862613295 ∧ 22*313677562%8 = 4 := by decide

end
end Collatz.Weights.Grid
