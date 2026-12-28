module

public import Weights.Bytes
public import Weights.Cells

/-! Exact agreement between the flat integer tests and the two predicates of the article. Includes cancellation of the large products used by the direct checker. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

namespace Grid

def keep (i y a : ℕ) := pre 13 y < wall i * (cutoff / divAt a)

instance keep_decidable (i y a : ℕ) : Decidable (keep i y a) :=
  inferInstanceAs (Decidable (pre 13 y < wall i * (cutoff / divAt a)))

def wireBound (b : Bytes) (i r k : ℕ) :=
  let a := k+1
  let y := half^[a] (3*r+1)
  if keep i y a then
    max (tip i a) ((range 1152).sup fun j =>
      if mesh j*2^a < wall i ∧ wall (i-1) < mesh (j+1)*2^a
      then word b (j*nUnits+slot (y%mod12)) else 0)
  else 0

def allowable (i : ℕ) :=
  (25*mesh (i-1)*rhoN*val - 29*512*den*val)/(25*mesh (i-1))

def wireSum (b : Bytes) (i r : ℕ) :=
  ∑ k ∈ range 9, tailWeight k *
    word b ((i-k*128-1)*nUnits+slot (half^[k] r % mod12))

structure Direct (b : Bytes) : Prop where
  size : wordSize b
  gap : ∀ i, cell i → ∀ u < nUnits,
    ∑ k ∈ range 10, coefficient i k * wireBound b i (residue u) k <
      den * word b ((i-1)*nUnits+u)
  cap : ∀ i, 1024 < i → i ≤ 1152 → ∀ r, unit r → wireSum b i r ≤ allowable i

variable {i r k a : ℕ} {b : Bytes}

lemma keep_iff (i y : ℕ) (ha : a ≤ 10) :
    keep i y a ↔ pre 13 y * divAt a < wall i * cutoff := by
  have h : divAt a ∣ cutoff := by
    change 2^9*2^a ∣ 2^44
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  have hd : 0 < divAt a := by unfold divAt; positivity
  unfold keep
  rw [← Nat.mul_lt_mul_right hd, mul_assoc (wall i), Nat.div_mul_cancel h]

lemma allowable_iff (h : 1024 < i) (s : ℕ) :
    s ≤ allowable i ↔ 25*mesh (i-1)*s + 29*512*den*val ≤ 25*mesh (i-1)*rhoN*val := by
  have hn := mesh_mono.monotone (show 1024 ≤ i-1 by omega)
  have hh : 29*512*den*val ≤ 25*mesh (i-1)*rhoN*val := by
    apply le_trans _ (Nat.mul_le_mul_right val (Nat.mul_le_mul_right rhoN (Nat.mul_le_mul_left 25 hn)))
    decide
  have hp := mesh_pos_nat (i-1)
  rw [allowable,Nat.le_div_iff_mul_le (by positivity),Nat.le_sub_iff_add_le hh,mul_comm s]

lemma bound_eq_wire (h : wordSize b) (i r : ℕ) (hk : k < 10) :
    boundAt (decode b h) i r k = wireBound b i r k := by
  have he : half^[k+1] (3*r+1) = target r k := by rw [iterate_succ_apply]; rfl
  simp only [boundAt,wireBound,he,keep_iff _ _ (show k+1 ≤ 10 by omega)]
  split
  · refine congrArg (max (tip i (k+1))) ?_
    refine Finset.sup_congr rfl ?_
    intro j hj
    have hcell : cell (j+1) := ⟨by omega, mem_range.mp hj⟩
    rw [read_decode _ h hcell (reduce_unit _ (target_unit r k))]
    rfl
  · rfl

lemma wire_sum_eq (h : wordSize b) (h1 : 1024 < i) (h2 : i ≤ 1152) (hr : unit r) :
    bandSum (decode b h) i r = wireSum b i r := by
  apply sum_congr rfl
  intro j hj
  have hl := mem_range.mp hj
  have hcell : cell (i-j*128) := by unfold cell; omega
  rw [read_decode _ h hcell (reduce_unit _ (many_unit hr.2 j))]
  rfl

lemma outlay_eq_wire (h : wordSize b) (i r : ℕ) :
    outlay (decode b h) i r =
      ∑ k ∈ range 10, coefficient i k * wireBound b i r k := by
  apply sum_congr rfl
  intro k hk
  rw [bound_eq_wire h _ _ (mem_range.mp hk)]

theorem direct_iff (h : wordSize b) : Direct b ↔ Checked (decode b h) := by
  constructor
  · intro a
    constructor
    · intro j hj r hr hz
      have hc : cell (j+1) := ⟨Nat.succ_pos _,mem_range.mp hj⟩
      have hu : unit r := ⟨mem_range.mp hr,hz⟩
      have hd := a.gap _ hc _ (slot_lt hu)
      rw [residue_slot hu] at hd
      rw [outlay_eq_wire,read_decode b h hc hu]
      exact hd
    · intro j hj r hr hz
      have h1 : 1024 < 1025+j := by omega
      have h2 : 1025+j ≤ 1152 := by have := mem_range.mp hj; omega
      have hu : unit r := ⟨mem_range.mp hr,hz⟩
      rw [wire_sum_eq h h1 h2 hu]
      simpa only [show 1025+j-1 = 1024+j by omega] using
        (allowable_iff h1 _).mp (a.cap _ h1 h2 r hu)
  · intro a
    refine ⟨h,?_,?_⟩
    · rintro (_|j) ⟨hi,hj⟩ u hu
      · omega
      have hr := residue_mem hu
      have hg := a.gap j (mem_range.mpr hj) _ (mem_range.mpr hr.1) hr.2
      rw [outlay_eq_wire,read_decode b h ⟨hi,hj⟩ hr,readWord,slot_residue] at hg
      exact hg
    · intro i h1 h2 r hr
      have ha := a.cap (i-1025) (mem_range.mpr (by omega)) r (mem_range.mpr hr.1) hr.2
      rw [show 1024+(i-1025) = i-1 by omega,show 1025+(i-1025) = i by omega,
        wire_sum_eq h h1 h2 hr] at ha
      exact (allowable_iff h1 _).mpr ha

theorem direct_equivalence : (∃ b : Bytes, Direct b) ↔ Certificate := by
  constructor
  · rintro ⟨b,h⟩
    exact ⟨decode b h.size,(direct_iff h.size).mp h⟩
  · rintro ⟨v,h⟩
    refine ⟨encode v,(direct_iff (encode_size v)).mpr ?_⟩
    rwa [decode_encode]

end Grid

end
end Collatz.Weights
