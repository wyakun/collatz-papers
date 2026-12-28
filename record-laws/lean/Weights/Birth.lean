module

public import Weights.Left

/-! Arrivals and all future arrivals have the same asymptotic size. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates Histories
open Bridge (decay decay_pos)
variable {n j : ℕ}

lemma theta_lt_one : theta < 1 := by
  by_contra! ht
  exact Energy.lambda_lt.not_ge (one_le_rpow (by norm_num) (sub_nonneg.mpr ht))

theorem law_one (cert : Grid.Certificate) : Law 1 (orderAt 1) := by
  obtain ⟨ε,he,_,h⟩ := left_law cert
  exact h 1 (by linarith only [theta_lt_one,he]) one_lt_critical

lemma birth_eq (n : ℕ) : births n = admitted 1 (n+1) := by
  simp [admitted,births]

def future (n : ℕ) := ∑' j, births (j+n)
lemma future_summable (n : ℕ) : Summable (fun j => births (j+n)) :=
  (summable_nat_add_iff _).mpr summable_births

lemma future_lower (n : ℕ) : births n ≤ future n := by
  simpa only [zero_add,future] using (future_summable n).le_tsum 0 (fun j _ => births_nn _)

lemma earlier_order (n j : ℕ) : orderAt 1 (j+n+1) ≤ orderAt 1 n * Energy.lambda^j := by
  rw [order_one,order_one,pow_succ,pow_add]
  have hp := Energy.lambda_pos
  apply (mul_le_mul (mul_le_of_le_one_right (by positivity) Energy.lambda_lt.le)
    (decay_antitone (by omega : n ≤ j+n+1)) (decay_pos _).le (by positivity)).trans
  exact le_of_eq (by ring)

lemma next_order (n : ℕ) :
    (Energy.lambda/rt 1^3) * orderAt 1 n ≤ orderAt 1 (n+1) := by
  have ht := rt_pos 1
  have hp := Energy.lambda_pos
  rw [order_one,order_one,pow_succ]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (shift_back n 1)
    (by positivity : 0 ≤ Energy.lambda^n)) (by positivity : 0 ≤ Energy.lambda/rt 1^3)).trans
  exact le_of_eq (by field_simp; ring)

theorem all_births (cert : Grid.Certificate) :
    ∃ l C : ℝ, 0 < l ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      l * orderAt 1 n ≤ births n ∧ births n ≤ future n ∧ future n ≤ C * orderAt 1 n := by
  obtain ⟨_,l,C,_,hl,hC,H⟩ := law_one cert
  obtain ⟨N,hN⟩ := eventually_atTop.1 H
  have hp := Energy.lambda_pos
  have ht := rt_pos 1
  have hu := sub_pos.mpr Energy.lambda_lt
  refine ⟨l*(Energy.lambda/rt 1^3),C*(1-Energy.lambda)⁻¹,by positivity,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ⟨?_,future_lower n,?_⟩
  · rw [mul_assoc,birth_eq]
    exact (mul_le_mul_of_nonneg_left (next_order n) hl.le).trans (hN _ (by omega)).2.1
  have h (j : ℕ) : births (j+n) ≤ (C*orderAt 1 n) * Energy.lambda^j := by
    have h₁ := (hN (j+n+1) (by omega)).2.2
    rw [birth_eq, mul_assoc]
    exact (h₁.1.trans h₁.2).trans (mul_le_mul_of_nonneg_left (earlier_order n j) hC.le)
  have hs := summable_geometric_of_lt_one hp.le Energy.lambda_lt
  apply ((future_summable n).tsum_le_tsum h (hs.mul_left (C*orderAt 1 n))).trans
  rw [tsum_mul_left,tsum_geometric_of_lt_one hp.le Energy.lambda_lt,mul_right_comm]

end
end Collatz.Weights
