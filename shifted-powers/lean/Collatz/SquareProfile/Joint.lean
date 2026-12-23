module

public import Collatz.SquareProfile.Shell

/-!
# Joint mass of valuation and endpoint excess on the input block
-/

@[expose] public section

namespace Collatz.SquareProfile

open Finset Classical Powers Rates

noncomputable section

variable {t k h : ℕ} {P : Bits t → Prop}

def test (P : Bits t → Prop) (h : ℕ) (w : Bits t) : ℕ :=
  if P w ∧ count w = bar t+h then 1 else 0

def joint (P : Bits t → Prop) (k h : ℕ) : ℝ :=
  (layer t k (fun m => test P h (wordAt 2 t m)) : ℝ) / 2^t

lemma joint_nonneg (P : Bits t → Prop) (k h : ℕ) : 0 ≤ joint P k h := by
  unfold joint
  positivity

lemma joint_zero (P : Bits t → Prop) (h₀ : t < k ∨ t < h) : joint P k h = 0 := by
  rcases h₀ with hk|hh
  · simp [joint,layer_formula,not_lt.mpr hk.le,hk.ne]
  have hv (w : Bits t) : test P h w = 0 := by
    have := count_le w
    simp [test,show count w ≠ bar t+h by omega]
  simp [joint,layer,hv]

lemma joint_upper (P : Bits t → Prop) (k h : ℕ) : joint P k h ≤ 1/2^k := by
  by_cases hk : k ≤ t
  · have hb := layer_size hk (fun m => test P h (wordAt 2 t m))
      (by intro m; unfold test; split <;> decide)
    unfold joint
    rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    apply le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr hb) (by positivity))
    rw [Nat.cast_pow,Nat.cast_ofNat,← pow_add,Nat.sub_add_cancel hk]
  rw [joint_zero P (Or.inl (lt_of_not_ge hk))]
  positivity

lemma test_total (hp : ∀ w, P w → High w) (w : Bits t) :
    ∑ h ∈ range (t+1), test P h w = if P w then 1 else 0 := by
  by_cases hw : P w
  · have hb := (high_iff _).mp (hp _ hw)
    have hl := count_le w
    rw [sum_eq_single_of_mem (count w - bar t) (mem_range.mpr (by omega))]
    · simp [test,hw,Nat.add_sub_of_le hb]
    · intro h _ hh
      simp [test,show count w ≠ bar t+h by omega]
  · simp [test,hw]

lemma joint_box (hp : ∀ w, P w → High w) :
    (∑ k ∈ range (t+1), ∑ h ∈ range (t+1), joint P k h) = probability 2 t P := by
  rw [sum_comm]
  simp only [joint,← sum_div,← Nat.cast_sum,layer_total]
  rw [sum_comm]
  simp only [test_total hp, probability,eventCount,card_filter]

def array (P : Bits t → Prop) (z : ℕ × ℕ) := joint P z.1 z.2

lemma supported (P : Bits t → Prop) (z : ℕ × ℕ)
    (hz : z ∉ range (t+1) ×ˢ range (t+1)) : array P z = 0 := by
  simp only [mem_product,mem_range] at hz
  exact joint_zero P (by omega)

lemma array_sum (P : Bits t → Prop) : Summable (array P) :=
  summable_of_ne_finset_zero (s := range (t+1) ×ˢ range (t+1)) (supported P)

theorem joint_total (hp : ∀ w, P w → High w) :
    ∑' z, array P z = probability 2 t P := by
  rw [tsum_eq_sum (supported P),sum_product]
  exact joint_box hp

end

end Collatz.SquareProfile
