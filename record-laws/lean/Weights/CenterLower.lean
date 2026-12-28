module

public import Weights.Charge

/-! A diffusive family of disjoint terminal counts in one bit cylinder. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates

lemma twice_top : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
  tendsto_atTop_mono (f := id) (by intro n; simp only [id]; omega) tendsto_id

lemma twice_rt (n : ℕ) : rt (2*n) ≤ 2 * rt n := by
  have e := rt_sq (2*n)
  push_cast at e
  nlinarith [rt_pos n, rt_sq n]

lemma center_pay {L : ℕ} {K : ℝ} (h : Band.Budgets K L) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, a * (rt n)⁻¹ ≤ bill Rates.slope K L n (2*n) := by
  let v := varBit Rates.slope
  have hv : 0 < v := varBit_pos slope_bias
  refine ⟨(v/512)^2/128,by positivity,?_⟩
  filter_upwards [twice_top.eventually (Band.large_rt (512+64*((L:ℝ)+3))),
    eventually_gt_atTop 0] with n hl hn
  let S := 2*n
  let t := (S:ℝ)*Rates.slope
  let d := ⌊v*rt S/256⌋₊
  let s := Ico (⌊t⌋₊+3+d) (⌊t⌋₊+3+2*d)
  have ht : 0 ≤ t := mul_nonneg (by positivity) slope_bias.1.le
  have he : (⌊t⌋₊:ℝ) ≤ t := Nat.floor_le ht
  have hf : t < (⌊t⌋₊:ℝ)+1 := Nat.lt_floor_add_one _
  have ht' : n ≤ ⌊t⌋₊ := by
    apply Nat.le_floor
    unfold t S
    push_cast
    nlinarith [slope_bounds.1]
  have hp := rt_pos S
  have hd : (d:ℝ) ≤ v*rt S/256 := Nat.floor_le (by positivity)
  change 512+64*((L:ℝ)+3) ≤ v * rt S at hl
  have hd' : v/512*rt S ≤ (d:ℝ) := by
    have he' : v*rt S/256 < (d:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  have hs {j : ℕ} (hj : j ∈ s) :
      n ≤ j ∧ (L:ℝ)+2+d ≤ distance (j+L) S ∧
        |((j+L:ℕ):ℝ)-((S:ℝ)+1)*Rates.slope| ≤ (L:ℝ)+3+2*d := by
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    refine ⟨by omega,?_⟩
    have h₃ : (⌊t⌋₊:ℝ)+3+d ≤ j := by exact_mod_cast h₁
    have h₄ : (j:ℝ) < (⌊t⌋₊:ℝ)+3+2*d := by exact_mod_cast h₂
    rw [distance, Nat.cast_add, add_mul, one_mul, ← show t = (S:ℝ)*Rates.slope from rfl]
    constructor
    · linarith
    rw [abs_le]
    constructor <;> linarith [slope_bounds.1,slope_bounds.2]
  have hm (j : ℕ) (hj : j ∈ s) : (d:ℝ)*Bridge.decay S/64 ≤
      prob Rates.slope (good K L j S) := by
    have hx := (hs hj).2.1
    apply le_trans _ (Band.clean_mass h (n := j+L) rfl (by unfold distance at hx; linarith)
      (hs hj).2.2 (by change _ ≤ v * rt S; linarith))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by unfold distance at hx; linarith) (Bridge.decay_pos S).le) (by norm_num)
  apply le_trans _ ((sum_le_sum hm).trans (charge slope_bias hn h.hl s fun j hj =>
    ⟨(hs hj).1,by linarith [(hs hj).2.1]⟩))
  have hc : s.card = d := by unfold s; rw [Nat.card_Ico]; omega
  rw [sum_const,hc,nsmul_eq_mul]
  have hr := rt_pos n
  calc
    _ ≤ (v/512)^2/64 * (rt S)⁻¹ := by
      rw [← div_eq_mul_inv,← div_eq_mul_inv,div_le_div_iff₀ hr hp]
      nlinarith only [mul_le_mul_of_nonneg_left (twice_rt n) (sq_nonneg (v/512))]
    _ = (v/512*rt S)^2 * (Bridge.decay S/64) := by unfold Bridge.decay; field_simp
    _ ≤ (d:ℝ)^2 * (Bridge.decay S/64) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd' _) (by have := Bridge.decay_pos S; positivity)
    _ = _ := by ring

theorem center_lower : ∃ u c : ℝ, 0 < u ∧ 0 < c ∧
    ∀ᶠ n in atTop, c*(rt n)⁻¹ ≤ survive Rates.slope u n := by
  obtain ⟨K,L,h⟩ := Band.budgets_exist
  obtain ⟨a,ha,he⟩ := center_pay h
  obtain ⟨b,hb,hz⟩ := center_upper
  apply charged_lower slope_bias le_rfl h.hl ha hb (fun n => (rt n)⁻¹)
    (fun n => inv_nonneg.mpr (rt_pos n).le) (K := K)
  filter_upwards [he,eventually_gt_atTop 0] with n hhn hn
  exact ⟨hhn,hz n hn _ le_rfl⟩

end
end Collatz.Weights
