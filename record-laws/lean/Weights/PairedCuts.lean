module

public import Weights.Reverse
public import Weights.Realized

/-! The admissibility tests at exponents 2j+1 and 2j+2 coincide.
They form an initial segment. This removes all gap checks on rows
below the first cutoff for a given residue. -/

@[expose] public section

namespace Collatz.Weights
namespace Grid

open Finset Function B2
open scoped Classical

noncomputable section

variable {n y k i r a : ℕ}

lemma table_double_eq (hy : y % 3 = 1) (n : ℕ) :
    table (n+1) (2*y) = 2*table (n+1) y := by
  apply le_antisymm (table_double n y)
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ) < 2),table]
  apply sup'_le
  intro a ha
  rw [entry]
  split
  · rename_i he
    obtain ⟨_,hv⟩ := legal_step he
    have hu : 1 < a := by
      have hs := he.1
      have ht := he.2
      by_contra! hl
      rw [show a = 1 by omega,pow_one] at ht
      omega
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.1.ne'
    rw [pow_succ,mul_assoc] at hv
    have hd : b ≤ n+3 := by have := mem_range.mp ha; omega
    obtain ⟨hl,hp⟩ := step_legal (show 0 < b by omega) hv
    have hb := entry_le hd (2*y)
    rw [entry,ite_eq_left hl,hp,up] at hb
    rw [up,pow_succ,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right hb (by norm_num)
  exact div_nonneg (table_nn _ _) (by norm_num)

/-- The integer on the left of the strict cutoff test. -/
def threshold (r k : ℕ) := pre 13 (target r k) * divAt (k+1)

def active (i r k : ℕ) := threshold r k < wall i * cutoff

lemma target_next (r k : ℕ) : target r (k+1) = half (target r k) := by
  rw [target,iterate_succ_apply',target]

lemma target_step (r k : ℕ) :
    table 13 (target r k) = table 13 (2*target r (k+1)) := by
  rw [target_next]
  exact (table_period (half_spec _)).symm

lemma pre_half_le (r k : ℕ) : pre 13 (target r k) ≤ 2 * pre 13 (target r (k+1)) := by
  have hu := table_double 12 (target r (k+1))
  rw [← target_step] at hu
  have hv : (pre 13 (target r k) : ℝ) ≤ 2 * pre 13 (target r (k+1)) := by
    rw [pre_exact le_rfl, pre_exact le_rfl, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  exact_mod_cast hv

lemma threshold_mono (r : ℕ) : Monotone (threshold r) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [threshold,threshold,divAt,divAt,pow_succ 2 (k+1)]
  convert Nat.mul_le_mul_right (512*2^(k+1)) (pre_half_le r k) using 1
  ring

theorem active_left (h : active i r k) {j : ℕ} (hle : j ≤ k) :
    active i r j := (threshold_mono r hle).trans_lt h

lemma twice_mod (x : ℕ) : half (half x)%3 = x%3 := by
  have h (y : ℕ) : 2 * half y % 3 = y%3 :=
    Nat.ModEq.of_dvd (by decide : 3 ∣ modulus) (half_spec y)
  have he (a b c : ℕ) (h₁ : 2*b%3=a%3) (h₂ : 2*c%3=b%3) : c%3 = a%3 := by omega
  exact he _ _ _ (h x) (h (half x))

lemma target_zero' (r : ℕ) : target r 0 = half (3*r+1) := by
  rw [target,iterate_zero_apply,child,ite_eq_left rfl]

lemma target_jump (r k : ℕ) : target r (k+1+1)%3 = target r k % 3 := by
  rw [target_next r (k+1),target_next r k,twice_mod]

lemma target_even (r j : ℕ) : target r (2*j+1) % 3 = 1 := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,target_next r 0,target_zero',twice_mod]
    omega
  | succ j ih =>
    rw [show 2*(j+1)+1 = 2*j+1+2 by omega]
    exact (target_jump r (2*j+1)).trans ih

theorem threshold_pair (r j : ℕ) :
    threshold r (2*j+1) = threshold r (2*j) := by
  have hh : (2:ℝ) * pre 13 (target r (2*j+1)) = pre 13 (target r (2*j)) := by
    rw [pre_exact le_rfl, pre_exact le_rfl, target_step r (2*j),
      table_double_eq (target_even r j) 12, mul_left_comm]
  have h : 2 * pre 13 (target r (2*j+1)) = pre 13 (target r (2*j)) := by exact_mod_cast hh
  rw [threshold,threshold,divAt,divAt,pow_succ 2 (2*j+1),← h]
  ring

theorem active_pair (i r j : ℕ) :
    active i r (2*j+1) ↔ active i r (2*j) := by
  rw [active,active,threshold_pair]

lemma outlay_zero (v : Table) (h : ¬active i r 0) : outlay v i r = 0 := by
  apply sum_eq_zero
  intro k _
  have he : ¬active i r k := fun hh => h (active_left hh (Nat.zero_le _))
  unfold active threshold at he
  simp only [boundAt,ite_eq_right he,mul_zero]

lemma active_up (ha : active i r k) {j : ℕ} (hj : i ≤ j) :
    active j r k := by
  have h : wall i ≤ wall j := Nat.add_le_add_right
    (Nat.mul_le_mul_left 3 (mesh_mono.monotone hj)) _
  exact ha.trans_le (Nat.mul_le_mul_right _ h)

theorem keep_38 (i y : ℕ) (ha : a ≤ 10) :
    keep i y a ↔ floorTable 38 13 y < wall i * (2^38 / divAt a) := by
  have he : pre 13 y = 64 * floorTable 38 13 y := by
    have ht : (pre 13 y:ℝ) = 64 * floorTable 38 13 y := by
      rw [pre_exact le_rfl, floorTable_exact (by decide : 3*13 ≤ 38+1)]
      ring
    exact_mod_cast ht
  have hd : divAt a ∣ 2^38 := by
    change 2^9*2^a ∣ 2^38
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  rw [keep,he,show cutoff = 64*2^38 by decide, Nat.mul_div_assoc _ hd,
    mul_left_comm (wall i) 64]
  exact Nat.mul_lt_mul_left (by decide : 0 < 64)

theorem keep_29 (i y : ℕ) (ha : a ≤ 10) :
    keep i y a ↔ floorTable 29 13 y < wall i * (2^29 / divAt a) := by
  have he : pre 13 y = 32768 * floorTable 29 13 y := by
    have ht : (pre 13 y:ℝ) = 32768 * floorTable 29 13 y := by
      rw [pre_exact le_rfl, depth_thirteen le_rfl]
      ring
    exact_mod_cast ht
  have hd : divAt a ∣ 2^29 := by
    change 2^9*2^a ∣ 2^29
    rw [← pow_add]
    exact pow_dvd_pow _ (by omega)
  rw [keep,he,show cutoff = 32768*2^29 by decide, Nat.mul_div_assoc _ hd,
    mul_left_comm (wall i) 32768]
  exact Nat.mul_lt_mul_left (by decide : 0 < 32768)

end
end Grid
end Collatz.Weights
