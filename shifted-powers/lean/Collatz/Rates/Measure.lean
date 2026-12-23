module

public import Collatz.Rates.Layers
public import Collatz.Rates.Zeros

/-!
# Exact reweighting of a valuation layer

The factor for a word of given excess separates into a time scale,
a fixed prefix cost, and two geometric factors.
-/

@[expose] public section

namespace Collatz.Rates

open Finset Classical Powers

variable {q : ℝ} {d k t r m h L : ℕ}

noncomputable def cost (d : ℕ) (q : ℝ) := 1 / (2 * B q ^ zeros d)

lemma cost_pos (hq : Tilt q) (d : ℕ) : 0 < cost d q :=
  div_pos zero_lt_one (mul_pos (by norm_num) (pow_pos hq.bpos _))

lemma fair_word (hq : Tilt q) (w : Bits L) :
    B q^L * Z q^count w * wt q w = 1/2^L := by
  have h1 := hq.bias.1
  have h2 := hq.bias.compl.1
  have he : Z q^count w * wt q w = (1-q)^L := by
    rw [wt,← mul_assoc,← mul_pow,show Z q * q = 1-q by rw [Z,div_mul_cancel₀ _ h1.ne'],
      ← pow_add,Nat.add_sub_of_le (count_le w)]
  rw [mul_assoc,he,← mul_pow,show B q * (1-q) = 1/2 by unfold B; field_simp,
    div_pow,one_pow]

lemma tilt_factor (hq : Tilt q) (hf : m + r + L = t) (w : Bits L)
    (hc : m+count w = bar t + h) :
    scale q t * Z q ^ h * (2*q)^m * wt q w = B q ^ r * (1 / 2^L) := by
  rw [scale,mul_assoc (B q^t),← pow_add,← hc,← hf,pow_add,pow_add,pow_add]
  calc
    _ = (B q * Z q * (2*q))^m * B q^r * (B q^L * Z q^count w * wt q w) := by
      rw [mul_pow,mul_pow]
      ring
    _ = _ := by rw [fair_word hq,tilt_cancel hq,one_pow,one_mul]

theorem tilted_word (hq : Tilt q) (hf : d*k + zeros d + L = t) (w : Bits L)
    (hc : d*k+count w = bar t + h) :
    1/2^(k+1:ℕ) * (1/2^L) =
      scale q t * cost d q * rho d q ^ k * Z q ^ h * wt q w := by
  have hb := hq.bpos
  have he := tilt_factor hq hf w hc
  calc
    _ = 1/2^(k+1:ℕ) * (B q ^ zeros d * (1/2^L)) / B q ^ zeros d := by
      field_simp
    _ = _ := by
      rw [← he,rho_pow,pow_succ,cost]
      field_simp

def Slice (d k t h : ℕ) (P : Bits t → Prop) (w : Bits (free d k t)) : Prop :=
  d*k + count w = bar t + h ∧ P (pattern d k t w)

noncomputable def mass (q : ℝ) (d k t h : ℕ) (P : Bits t → Prop) :=
  prob q (Slice d k t h P)

lemma mass_nonneg (hq : Tilt q) (d k t h : ℕ) (P : Bits t → Prop) :
    0 ≤ mass q d k t h P := prob_nonneg hq.bias _

lemma count_pattern (hf : d*k + zeros d + free d k t = t) (w : Bits (free d k t)) :
    count (pattern d k t w) = d*k + count w := by
  unfold count pattern
  rw [ones_fill w le_rfl,min_eq_right (by omega : d*k ≤ t)]
  rfl

lemma part_sum (d k t : ℕ) (P : Bits t → Prop) :
    part d k t P = ∑ w : Bits (free d k t),
      if P (pattern d k t w) then (1:ℝ)/2^(k+1) * (1/2^free d k t) else 0 := by
  rw [← sum_filter,sum_const,nsmul_eq_mul,part,conditionalShell,shellCount]
  ring

lemma part_word (hq : Tilt q) (hf : d*k + zeros d + free d k t = t)
    {P : Bits t → Prop} (hp : ∀ u, P u → High u) (w : Bits (free d k t)) :
    (if P (pattern d k t w) then (1:ℝ)/2^(k+1) * (1/2^free d k t) else 0) =
      ∑ h ∈ range (t+1), scale q t * cost d q * rho d q ^ k * Z q ^ h *
        (if Slice d k t h P w then wt q w else 0) := by
  by_cases hw : P (pattern d k t w)
  · have he := (high_iff _).mp (hp _ hw)
    rw [count_pattern hf] at he
    have hc := count_le w
    let j := d*k+count w-bar t
    have hj : d*k+count w = bar t + j := by unfold j; omega
    rw [ite_eq_left hw,sum_eq_single_of_mem j (mem_range.mpr (by unfold j; omega)),
      ite_eq_left (show Slice d k t j P w from ⟨hj,hw⟩)]
    · exact tilted_word hq hf w hj
    intro i _ hi
    have hn : ¬Slice d k t i P w := fun h => hi (by have := h.1; omega)
    rw [ite_eq_right hn,mul_zero]
  simp [hw,Slice]

theorem measure_change (hq : Tilt q) (hf : d*k + zeros d + free d k t = t)
    {P : Bits t → Prop} (hp : ∀ u, P u → High u) :
    part d k t P = ∑ h ∈ range (t+1),
      scale q t * cost d q * rho d q ^ k * Z q ^ h * mass q d k t h P := by
  rw [part_sum]
  simp only [part_word hq hf hp,mass,prob_sum,mul_sum]
  rw [sum_comm]

lemma term_lower (hq : Tilt q) (hf : d*k + zeros d + free d k t = t)
    {P : Bits t → Prop} (hp : ∀ u, P u → High u) (hh : h ≤ t) :
    scale q t * cost d q * rho d q ^ k * Z q ^ h * mass q d k t h P ≤ part d k t P := by
  rw [measure_change hq hf hp]
  apply single_le_sum _ (mem_range.mpr (Nat.lt_succ_of_le hh))
  intro i _
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (scale_pos hq _).le
    (cost_pos hq _).le) (pow_pos (hq.rpos _) _).le) (pow_pos hq.odds.1 _).le)
      (mass_nonneg hq _ _ _ _ _)

lemma mass_high {P : Bits t → Prop} (hq : Tilt q) (d k h : ℕ) :
    mass q d k t h P ≤ atom q (free d k t) (bar t + h - d*k) := by
  apply prob_mono hq.bias
  intro w hw
  have := hw.1
  omega

lemma mass_hit {P : Bits t → Prop} (hq : Tilt q)
    (hf : d*k + zeros d + free d k t = t) (h : ℕ) :
    mass q d k t h P ≤ hit q (t-zeros d-(bar t+h)) (free d k t) := by
  apply prob_mono hq.bias
  intro w hw
  have := hw.1
  unfold zc
  omega

end Collatz.Rates
