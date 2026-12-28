module

public import Weights.Bounds
public import Weights.PairedCuts

/-! Euclidean division in the independent cap comparison, and bounds
for its intermediate products and the direct 29-bit cutoff. -/

@[expose] public section

namespace Collatz.Weights.Grid

open Finset Function

noncomputable section

variable {i n j a r s : ℕ}

/-- Quotient and remainder form used by the two independent readers. -/
def splitCap (i s : ℕ) : Prop :=
  let d := rhoN*val-s
  let a := 25*mesh (i-1)
  s ≤ rhoN*val ∧ 29*512*val ≤ (d/den)*a+((d%den)*a)/den

lemma split_quotient (d a : ℕ) :
    (d/den)*a+((d%den)*a)/den = a*d/den := by
  rw [← Nat.mul_add_div (by decide : 0 < den)]
  rw [← Nat.mul_assoc,← add_mul,Nat.div_add_mod,mul_comm d]

theorem splitCap_iff (i s : ℕ) :
    splitCap i s ↔
       25*mesh (i-1)*s + 29*512*den*val ≤ 25*mesh (i-1)*rhoN*val := by
  let a := 25*mesh (i-1)
  have hp : 0 < a := Nat.mul_pos (by decide) (mesh_pos_nat _)
  change s ≤ rhoN*val ∧ _ ↔ a*s + 29*512*den*val ≤ a*rhoN*val
  rw [split_quotient,Nat.le_div_iff_mul_le (by decide : 0 < den),
    show 29*512*val*den=29*512*den*val by ring, Nat.mul_sub]
  change s ≤ rhoN*val ∧ _ ≤ a*(rhoN*val)-a*s ↔ _
  rw [mul_assoc a rhoN val]
  constructor
  · rintro ⟨hs,h⟩
    rw [add_comm]
    exact (Nat.le_sub_iff_add_le (Nat.mul_le_mul_left a hs)).mp h
  intro h
  have hu := (Nat.le_add_right (a*s) _).trans h
  exact ⟨Nat.le_of_mul_le_mul_left hu hp,(Nat.le_sub_iff_add_le hu).mpr (by rwa [add_comm])⟩

theorem split_allowable (hi : 1024 < i) (s : ℕ) :
    splitCap i s ↔ s ≤ allowable i :=
  (splitCap_iff i s).trans (allowable_iff hi s).symm

theorem split_limits (hi : i ≤ 1152) (s : ℕ) :
    let d := rhoN*val-s
    let a := 25*mesh (i-1)
    d < 2^58 ∧ (d/den)*a < 2^48 ∧ (d%den)*a < 2^51 ∧
    (d/den)*a+((d%den)*a)/den < 2^52 ∧ 29*512*val < 2^41 := by
  intro d a
  have ha : a ≤ 25 * mesh 1152 := Nat.mul_le_mul_left _ (mesh_mono.monotone (by omega))
  have hd : d ≤ rhoN*val := Nat.sub_le _ _
  have hq : (d/den)*a < 2^48 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.div_le_div_right hd) ha) (by decide)
  have hr : (d%den)*a < 2^51 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.mod_lt d (by decide : 0 < den)).le ha) (by decide)
  have hv := Nat.div_le_self ((d%den)*a) den
  exact ⟨lt_of_le_of_lt hd (by decide),hq,hr,by omega,by decide⟩

theorem floor29_bound (hn : n ≤ 13) (y : ℕ) :
    floorTable 29 n y < 300*2^29 := by
  have he : pre n y = 32768 * floorTable 29 n y := by
    have ht : (pre n y:ℝ) = 32768 * floorTable 29 n y := by
      rw [pre_exact hn,depth_thirteen hn]
      ring
    exact_mod_cast ht
  have hh := pre_limit hn y
  rw [he,show cutoff = 32768 * 2^29 by decide, mul_left_comm 300] at hh
  exact (Nat.mul_lt_mul_left (by decide : 0 < 32768)).mp hh

theorem floor29_limits (hn : n ≤ 13) (hi : i ≤ 1152) (ha : a ≤ 10) (y : ℕ) :
    2^29 + 3*floorTable 29 n y < 2^39 ∧
    floorTable 29 n y * divAt a < 2^57 ∧ wall i * 2^29 < 2^47 := by
  have hf := floor29_bound hn y
  have hv : divAt a ≤ 512*2^10 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ha)
  have hu : wall i ≤ wall 1152 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (mesh_mono.monotone hi)) 512
  exact ⟨by omega,lt_of_le_of_lt (Nat.mul_le_mul hf.le hv) (by decide),
    lt_of_le_of_lt (Nat.mul_le_mul_right _ hu) (by decide)⟩

lemma active29 (i r : ℕ) (h : j < 10) :
    active i r j ↔
      floorTable 29 13 (target r j)*divAt (j+1) < wall i*2^29 := by
  have hd : divAt (j+1) ∣ 2^29 := by
    change 2^9*2^(j+1) ∣ 2^29
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  have hp : 0 < divAt (j+1) := by unfold divAt; positivity
  rw [active,threshold,← keep_iff i _ (show j+1 ≤ 10 by omega),keep_29 i _ (by omega)]
  rw [← Nat.mul_lt_mul_right hp,mul_assoc (wall i),Nat.div_mul_cancel hd]

theorem split_check (v : Table) :
    Checked v ↔
      (∀ j < 1152, ∀ r, unit r → outlay v (j+1) r < den * readV v (j+1) r) ∧
      (∀ j < 128, ∀ r, unit r → splitCap (1025+j) (bandSum v (1025+j) r)) := by
  constructor
  · intro h
    refine ⟨fun j hj r hr => h.gap j (mem_range.mpr hj) r (mem_range.mpr hr.1) hr.2,?_⟩
    intro j hj r hr
    rw [splitCap_iff,show 1025+j-1=1024+j by omega]
    exact h.cap j (mem_range.mpr hj) r (mem_range.mpr hr.1) hr.2
  rintro ⟨gap,cap⟩
  refine ⟨fun j hj r hr hu => gap j (mem_range.mp hj) r ⟨mem_range.mp hr,hu⟩,?_⟩
  intro j hj r hr hu
  have h := (splitCap_iff _ _).mp (cap j (mem_range.mp hj) r ⟨mem_range.mp hr,hu⟩)
  rwa [show 1025+j-1=1024+j by omega] at h

end
end Collatz.Weights.Grid
