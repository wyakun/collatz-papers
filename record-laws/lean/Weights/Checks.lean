module

public import Weights.Flooring

/-! Soundness of the two natural-number tests. No table or coefficient inequality is imported as an analytic hypothesis. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

namespace Grid

lemma mesh_pos_nat (i : ℕ) : 0 < mesh i := by unfold mesh; positivity
lemma den_nat : 0 < den := by decide
lemma val_nat : 0 < val := by decide

lemma coeff_ok (i k : ℕ) :
    ((pu:ℚ)/den * ((gu:ℚ)/den)^k)^84 * (1+1/(3*t (i-1)))^41 ≤
      ((coefficient i k:ℚ)/den)^84 := by
  have hm := mesh_pos_nat (i-1)
  have hd := den_nat
  have hc : ((pu:ℚ)*gu^k)^84 * (wall (i-1):ℚ)^41 ≤
      (coefficient i k:ℚ)^84 * (((den:ℚ)^k)^84 * (3*mesh (i-1):ℚ)^41) := by
    have hh : (pu*gu^k)^84 * wall (i-1)^41 ≤
      coefficient i k ^84 * ((den^k)^84 * (3*mesh (i-1))^41) :=
        ceilRoot_bound _ (by positivity) (by decide)
    exact_mod_cast hh
  have hx : (1:ℚ)+1/(3*t (i-1)) = (wall (i-1):ℚ)/(3*mesh (i-1)) := by
    unfold t wall
    push_cast
    field_simp
  rw [hx,div_pow (gu:ℚ),div_mul_div_comm,div_pow,div_pow,div_pow,
    div_mul_div_comm,div_le_div_iff₀ (by positivity) (by positivity),mul_pow (den:ℚ)]
  linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (den:ℚ)^84)]

lemma powers_ok (k : ℕ) : ((gu:ℚ)/den)^k ≤ (tailWeight k:ℚ)/den := by
  have hd := den_nat
  rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have he : gu^k * den ≤ tailWeight k ^ 1 * den^k :=
    ceilRoot_bound _ (by positivity) (by decide)
  rw [pow_one] at he
  exact_mod_cast he

variable {v : Table} {i r : ℕ}

lemma Checked.fee (h : Checked v) (hi : cell i) (hr : unit r) :
    outlay v i r < den*readV v i r := by
  have he := h.gap (i-1) (mem_range.mpr (by unfold cell at hi; omega)) r
    (mem_range.mpr hr.1) hr.2
  rwa [Nat.sub_add_cancel hi.1] at he

lemma Checked.band (h : Checked v) (hl : 1024 < i) (hi : i ≤ 1152) (hr : unit r) :
    ∑ k ∈ range 9, ((tailWeight k:ℚ)/den) * V (readV v) (i-k*128) (half^[k] r) ≤
      (rhoN:ℚ)/den - (29/25)/t (i-1) := by
  have hn := h.cap (i-1025) (mem_range.mpr (by omega)) r (mem_range.mpr hr.1) hr.2
  rw [show 1024+(i-1025) = i-1 by omega,show 1025+(i-1025) = i by omega] at hn
  have hx := Nat.cast_le (α := ℚ) |>.mpr hn
  push_cast at hx
  have he : ∑ k ∈ range 9, ((tailWeight k:ℚ)/den) * V (readV v) (i-k*128) (half^[k] r) =
      (bandSum v i r:ℚ) / (den * val) := by
    simp only [V,div_mul_div_comm,bandSum,Nat.cast_sum,Nat.cast_mul,sum_div]
  rw [he,t]
  have hd := den_nat
  have hm := mesh_pos_nat (i-1)
  have hv := val_nat
  field_simp
  linarith only [hx]

theorem Checked.valid (h : Checked v) : Valid (pack v) where
  zero := rfl
  pred n _ y _ := pre_witness n y
  size i hi r hr := by
    change 0 < readV v i r ∧ readV v i r < 3*val
    refine ⟨?_,Fin.isLt _⟩
    by_contra! hz
    have hh := h.fee hi hr
    rw [Nat.eq_zero_of_le_zero hz,mul_zero] at hh
    exact Nat.not_lt_zero _ hh
  coeff i _ k _ := by dsimp only [pack]; exact coeff_ok i k
  low i _ r _ k _ hcut j hj hl hr := by
    dsimp only [pack] at hcut ⊢
    exact bound_low v hcut hj hl hr
  high i _ r _ k _ hcut hh := by
    dsimp only [pack] at hcut ⊢
    exact bound_tip v hcut hh
  gap _ hi _ hr := by dsimp only [pack]; exact h.fee hi hr
  powers k _ := by dsimp only [pack]; exact powers_ok k
  cap _ hl hi _ hr := by dsimp only [pack]; exact h.band hl hi hr

theorem build_data (h : Certificate) : ∃ d : Data, Valid d := by
  obtain ⟨v,hv⟩ := h
  exact ⟨pack v,hv.valid⟩

end Grid

end
end Collatz.Weights
