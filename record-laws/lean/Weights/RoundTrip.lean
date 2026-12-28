module

public import Weights.Packed

/-! Unique recovery of natural-number witnesses from their bounded
encodings and the 32-bit window that contains a packed field. -/

@[expose] public section

namespace Collatz.Weights
namespace Grid

open Finset Function B2
open scoped Classical

noncomputable section

variable {n y k i r a : ℕ}

theorem field_window (z j : ℕ) :
    (z / 2^(8*(22*j/8)) % 2^32) / 2^(22*j%8) % 2^22 = (extractField z j).val := by
  let k := 22*j%8
  let v := z / 2^(8*(22*j/8))
  have hd : 2^k*2^22 ∣ (2:ℕ)^32 := by
    rw [← pow_add]
    exact pow_dvd_pow _ (by unfold k; omega)
  have hh (x : ℕ) : x / 2^k % 2^22 = x % (2^k*2^22) / 2^k := by
    rw [Nat.mod_mul_right_div_self]
  change v % 2^32 / 2^k % 2^22 = z / 2^(22*j) % 2^22
  rw [hh, Nat.mod_mod_of_dvd _ hd, ← hh]
  unfold v k
  rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.div_add_mod]

theorem fields_congr (n : ℕ) (f g : ℕ → Grid.Field)
    (h : ∀ i < n, f i = g i) : joinFields n f = joinFields n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [joinFields, joinFields,h 0 (Nat.succ_pos _), ih (fun i => f (i+1))
        (fun i => g (i+1)) (fun i hi => h _ (Nat.succ_lt_succ hi))]

theorem join_extract (n z : ℕ) (hz : z < 2^(22*n)) :
    joinFields n (extractField z) = z := by
  induction n generalizing z with
  | zero =>
    simp only [Nat.mul_zero,pow_zero] at hz
    rw [joinFields]; omega
  | succ n ih =>
    have h : z / 2^22 < 2^(22*n) := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2^22), ← pow_add, ← Nat.mul_succ]
      exact hz
    have he : (fun i => extractField z (i+1)) = extractField (z / 2^22) := by
      funext i
      apply Fin.ext
      simp only [extractField,Nat.mul_succ,add_comm (22*i),pow_add,Nat.div_div_eq_div_mul]
    rw [joinFields, he, ih _ h]
    simp only [extractField,Nat.mul_zero,pow_zero,Nat.div_one]
    exact Nat.mod_add_div z (2^22)

theorem code22_parse22 (z : ℕ) (hz : z < 2^(22*colBase nUnits)) :
    code22 (parse22 z) = z := by
  refine (fields_congr _ _ _ ?_).trans (join_extract _ _ hz)
  intro i hi
  obtain ⟨x,rfl⟩ := serial_onto hi
  exact serial_injective.extend_apply (fun s =>
    parse22 z s.val.1 s.val.2 s.property) (fun _ => 0) x

theorem byte_small (b : Bytes) (i : ℕ) : byte b i < 256 :=
  (b ⟨i%byteCount,Nat.mod_lt _ (by decide)⟩).isLt

theorem same_bytes (b c : Bytes) (j k : ℕ) (hk : k < 4)
    (h : word b j = word c j) : byte b (4*j+k) = byte c (4*j+k) := by
  have h0 := byte_small b (4*j)
  have h1 := byte_small b (4*j+1)
  have h2 := byte_small b (4*j+2)
  have h3 := byte_small b (4*j+3)
  have g0 := byte_small c (4*j)
  have g1 := byte_small c (4*j+1)
  have g2 := byte_small c (4*j+2)
  have g3 := byte_small c (4*j+3)
  unfold word at h
  interval_cases k
  all_goals try simp only [Nat.add_zero]
  all_goals omega

theorem byte_index (b : Bytes) (i : Fin byteCount) : byte b i.val = (b i).val := by
  simp [byte,Nat.mod_eq_of_lt i.isLt]

theorem encode_decode (b : Bytes) (hs : wordSize b) : encode (decode b hs) = b := by
  have hw (j : ℕ) (hj : j < 1152*nUnits) : word (encode (decode b hs)) j = word b j := by
    have hp : 0 < nUnits := by decide
    have ht : j/nUnits < 1152 := (Nat.div_lt_iff_lt_mul hp).mpr hj
    rw [word_encode _ hj]
    change word b (j/nUnits%1152*nUnits+j%nUnits) = word b j
    rw [Nat.mod_eq_of_lt ht,Nat.mul_comm,Nat.div_add_mod]
  funext i
  apply Fin.ext
  rw [← byte_index,← byte_index]
  have hh : i.val < 4*(1152*nUnits) := i.isLt
  have h := same_bytes _ _ (i.val/4) (i.val%4) (by omega) (hw _ (by omega))
  rwa [Nat.div_add_mod] at h

end
end Grid
end Collatz.Weights
