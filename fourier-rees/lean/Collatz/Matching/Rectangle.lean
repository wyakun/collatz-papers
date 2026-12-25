module

public import Collatz.Matching.Positive
public import Collatz.Rees.Orders
public import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# The raw frequencies are distinct modulo one
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

abbrev Index := ℕ × ℕ

def freq (S s h p : ℕ) (i : Index) := frequency S s h p i.1 i.2

def nonzero (h p : ℕ) := (rect (M h) (N p)).erase (0,0)

variable {s S h p : ℕ} {i j : Index}

theorem freq_inj (hi : i ∈ rect (M h) (N p)) (hj : j ∈ rect (M h) (N p))
    (he : Int.fract (freq S s h p i) = Int.fract (freq S s h p j)) : i = j := by
  have h₀ : Whole (freq S s h p i - freq S s h p j) := Int.fract_eq_fract.mp he
  have hh := whole_iff (coprime p h).symm (M_pos h) (N_pos p)
    ((↑(i.1*N S):ℤ) - ↑(j.1*N S)) ((↑(i.2*M s):ℤ) - ↑(j.2*M s))
  have hu : (((↑(i.1*N S):ℤ) - ↑(j.1*N S):ℤ):ℝ)/M h +
      (((↑(i.2*M s):ℤ) - ↑(j.2*M s):ℤ):ℝ)/N p = freq S s h p i - freq S s h p j := by
    unfold freq frequency
    push_cast
    ring
  rw [hu] at hh
  obtain ⟨h₁,h₂⟩ := hh.mp h₀
  have hm := Nat.ModEq.cancel_right_of_coprime (coprime S h).symm
    (Nat.modEq_iff_dvd.mpr h₁)
  have hn := Nat.ModEq.cancel_right_of_coprime (coprime p s)
    (Nat.modEq_iff_dvd.mpr h₂)
  simp only [rect,mem_product,mem_range] at hi hj
  exact Prod.ext (hm.eq_of_lt_of_lt hj.1 hi.1).symm (hn.eq_of_lt_of_lt hj.2 hi.2).symm

theorem freq_lattice (S s h p : ℕ) (i : Index) :
    Whole ((K h p:ℝ)*freq S s h p i) := by
  rw [freq,period]
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩

end

end Collatz.Matching
