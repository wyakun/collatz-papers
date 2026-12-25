module

public import Collatz.Matching.Multiple

/-!
# The r possible preimages of a fixed multiple modulo one
-/

@[expose] public section

namespace Collatz.Matching

open Finset Function Fourier Rees

noncomputable section

def branch (x : ℝ) (r : ℕ) := ⌊r*Int.fract x⌋₊

def triangle (R : ℕ) := (range (R+1)).sigma (fun r => range r)

lemma triangle_size (R : ℕ) : (triangle R).card = (R+1)*R/2 := by
  rw [triangle,card_sigma]
  simp only [card_range,sum_range_id,Nat.add_sub_cancel]

variable {x y : ℝ} {r t K R : ℕ} {d : ℤ}

lemma branch_lt (hr : 0 < r) (x : ℝ) : branch x r < r := by
  rw [branch,Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))]
  exact mul_lt_of_lt_one_right (by exact_mod_cast hr) (Int.fract_lt_one _)

lemma Multiple.decompose (h : Multiple x K r d) :
    (r:ℝ)*Int.fract x = branch x r + Int.fract ((d:ℝ)/K) := by
  obtain ⟨z,hz⟩ := h
  have he : Int.fract (r*Int.fract x) = Int.fract ((d:ℝ)/K) := by
    rw [Int.fract_eq_fract]
    refine ⟨z-r*⌊x⌋,?_⟩
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,← Int.self_sub_floor]
    linarith only [hz]
  rw [← he,branch,natCast_floor_eq_intCast_floor (mul_nonneg (Nat.cast_nonneg _)
      (Int.fract_nonneg _)),Int.floor_add_fract]

lemma branch_unique (hr : 0 < r) (hx : Multiple x K r d) (hy : Multiple y K t d)
    (he : (⟨r,branch x r⟩ : Σ _ : ℕ, ℕ) = ⟨t,branch y t⟩) :
    Int.fract x = Int.fract y := by
  have he₁ : r = t := congrArg Sigma.fst he
  have he₂ : branch x r = branch y t := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) he
  subst t
  apply mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r:ℝ) ≠ 0)
  rw [hx.decompose,hy.decompose,he₂]

end

end Collatz.Matching
