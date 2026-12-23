module

public import Collatz.Basic.Affine
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Parity words and residue classes

Read the input bits of the shortcut map in time order. Every parity word
occurs on exactly one residue class modulo two to the length of the word.
-/

@[expose] public section

namespace Collatz

open Function

abbrev Bits (t : ℕ) := Fin t → Bool

def bits (x t : ℕ) : Bits t := fun i => decide (T^[i.val] x % 2 = 1)

lemma bits_succ_iff (x y t : ℕ) :
    bits x (t+1) = bits y (t+1) ↔ x%2 = y%2 ∧ bits (T x) t = bits (T y) t := by
  have h : ∀ z i, bits z (t+1) (Fin.succ i) = bits (T z) t i := by
    intro z i
    simp [bits,iterate_succ_apply]
    rfl
  constructor
  · intro he
    constructor
    · have hb := congrFun he 0
      change decide (x%2 = 1) = decide (y%2 = 1) at hb
      by_cases hx : x%2 = 1 <;> by_cases hy : y%2 = 1 <;> first | omega | simp [hx,hy] at hb
    funext i
    rw [← h,← h,he]
  · rintro ⟨hp,he⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [bits,hp]
      rfl
    rw [h,h,he]

lemma next_mod_iff {x y : ℕ} (h : x%2 = y%2) (t : ℕ) :
    T x ≡ T y [MOD 2^t] ↔ x ≡ y [MOD 2^(t+1)] := by
  rw [← Nat.ModEq.mul_left_cancel_iff' (by decide : 2 ≠ 0),← Nat.pow_succ']
  by_cases he : x%2 = 0
  · rw [double_T_even he,double_T_even (h.symm.trans he)]
  have ho : x%2 = 1 := by omega
  rw [double_T_odd ho,double_T_odd (h.symm.trans ho)]
  have hc : Nat.Coprime (2^(t+1)) 3 := (by decide : Nat.Coprime 2 3).pow_left _
  exact ⟨fun hh => Nat.ModEq.cancel_left_of_coprime hc (hh.add_right_cancel' 1),
    fun hh => (hh.mul_left 3).add_right 1⟩

theorem bits_iff (x y t : ℕ) : bits x t = bits y t ↔ x ≡ y [MOD 2^t] := by
  induction t generalizing x y with
  | zero => simp [Nat.ModEq,bits,funext_iff,Nat.mod_one]
  | succ t ih =>
    rw [bits_succ_iff,ih]
    constructor
    · rintro ⟨h,he⟩
      exact (next_mod_iff h t).mp he
    intro he
    have hp : x%2 = y%2 := he.of_dvd (by rw [Nat.pow_succ]; exact dvd_mul_left _ _)
    exact ⟨hp,(next_mod_iff hp t).mpr he⟩

theorem bits_card (t : ℕ) : Fintype.card (Bits t) = 2^t := by
  simp [Bits]

/-- Any parameterization reflecting equality modulo 2^t gives a uniform word. -/
theorem word_bijective {t : ℕ} (f : ℕ → Bits t)
    (h : ∀ u v, f u = f v ↔ u ≡ v [MOD 2^t]) :
    Bijective (fun i : Fin (2^t) => f i.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun u v he => Fin.ext ((h _ _).mp he |>.eq_of_lt_of_lt u.isLt v.isLt),?_⟩
  rw [Fintype.card_fin,bits_card]

theorem parity_bijective (t : ℕ) :
    Bijective (fun i : Fin (2^t) => bits i.val t) :=
  word_bijective (fun x => bits x t) (fun u v => bits_iff u v t)

/-- Count ones in a prefix, ignoring indices outside the word. -/
def ones {t : ℕ} (w : Bits t) (j : ℕ) :=
  ∑ i ∈ Finset.range j, if h : i < t then (w ⟨i,h⟩).toNat else 0

lemma ones_succ {t : ℕ} (w : Bits t) {j : ℕ} (hj : j < t) :
    ones w (j+1) = ones w j + (w ⟨j,hj⟩).toNat := by
  simp [ones,Finset.sum_range_succ,hj]

lemma ones_bits {t j : ℕ} (x : ℕ) (hj : j ≤ t) :
    ones (bits x t) j = oddCount x j := by
  induction j with
  | zero => simp [ones]
  | succ j ih =>
    rw [ones_succ _ hj,ih (by omega),oddCount]
    by_cases h : T^[j] x % 2 = 1
    · simp [bits,h]
    simp [bits,show T^[j] x%2 = 0 by omega]

end Collatz
