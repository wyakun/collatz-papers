module

public import Histories.ShortTest

/-! Shortest vetoes. The dyadic test narrows the search to one integer per pair of clocks. The endpoint and both clocks are still tested. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def Shortest (n x k z : ℕ) := Witness n x k z ∧
  ∀ a b, Witness n x a b → k ≤ a

theorem shortest_exists (h : Vetoed n x) : ∃ k z, Shortest n x k z := by
  have h' : ∃ k, ∃ z, Witness n x k z := h
  obtain ⟨z,hz⟩ := Nat.find_spec h'
  exact ⟨Nat.find h', z,hz,fun _ b hb => Nat.find_min' h' ⟨b,hb⟩⟩

theorem witness_price (hx : x%2 = 1) (hz : z%2 = 1) (he : U^[k] z = U^[n] x) :
    cost n x ≤ cost k z ↔ gain k z * z ≤ gain n x * x := by
  rw [energy_gain hx,energy_gain hz,he,sub_le_sub_iff_left,
    log_le_log_iff (mul_pos (gain_pos _ _) (real_pos hz))
      (mul_pos (gain_pos _ _) (real_pos hx))]

lemma drop_price (k z : ℕ) :
    gain k (U z) * U z = gain (k+1) z * (z+1/3:ℝ) := by
  have he : (2:ℝ)^exponent z * U z = 3*z+1 := by exact_mod_cast exponent_eq z
  rw [Nat.add_comm k 1,gain_add,iterate_one,
    show gain 1 z = (3:ℝ)/2^exponent z by simp [gain,dur,itinerary]]
  field_simp
  linear_combination gain k (U z) * he

theorem shortest_strip (hx : x%2 = 1) (h : Shortest n x k z) :
    (z:ℝ) ≤ gain n x * x / gain k z ∧ gain n x * x / gain k z < (z:ℝ)+1/3 := by
  obtain ⟨⟨hk,hz,he,hc⟩,hmin⟩ := h
  have hp := (witness_price hx hz he).mp hc
  rw [le_div_iff₀ (gain_pos k z), div_lt_iff₀ (gain_pos k z),mul_comm (z:ℝ),
    mul_comm ((z:ℝ)+1/3)]
  refine ⟨hp,?_⟩
  cases k with
  | zero =>
    rw [cost_zero] at hc
    exact ((cost_pos hx hk).not_ge hc).elim
  | succ k =>
    rw [iterate_succ_apply] at he
    rw [← drop_price]
    exact lt_of_not_ge fun h' => (Nat.lt_succ_self k).not_ge (hmin k (U z)
      ⟨by omega,odd_part _,he,(witness_price hx (odd_part z) he).mpr h'⟩)

lemma relative_price (h : k ≤ n) (x z : ℕ) :
    gain n x * x / gain k z = 3^(n-k)*(x:ℝ)*2^dur k z / 2^dur n x := by
  have ht : (3:ℝ)^n = 3^(n-k)*3^k := by rw [← pow_add,Nat.sub_add_cancel h]
  rw [gain,gain,ht]
  field_simp

lemma strip_integer (hu : u%2 = 1) (hz : z%2 = 1)
    (hl : (z:ℝ) ≤ u*2^t/2^s) (hh : (u:ℝ)*2^t/2^s < z+1/3) :
    t ≤ s ∧ s-t ≠ 1 ∧ z = u / 2^(s-t) := by
  have ht : t ≤ s := by
    by_contra! h
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le h.le
    rw [ha,pow_add,show (u:ℝ)*(2^s*2^a)/2^s = u*2^a by field_simp] at hl hh
    have h₁ : z ≤ u*2^a := by exact_mod_cast hl
    have h₂ : u*2^a < z+1 := by
      exact_mod_cast (show (u:ℝ)*2^a < z+1 by linarith only [hh])
    obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    rw [hb,pow_succ,← mul_assoc] at h₁ h₂
    omega
  let e := s-t
  have hs : (2:ℝ)^s = 2^e * 2^t := by rw [← pow_add,show e+t=s by unfold e;omega]
  rw [hs,mul_div_mul_right _ _ (by positivity)] at hl hh
  have ha : z * 2^e ≤ u := by
    exact_mod_cast (le_div_iff₀ (by positivity)).mp hl
  have hb : 3*u < (3*z+1)*2^e := by
    have h := (div_lt_iff₀ (by positivity)).mp hh
    exact_mod_cast (show (3:ℝ)*u < (3*z+1)*2^e by linarith only [h])
  refine ⟨ht,?_,?_⟩
  · change e ≠ 1
    intro he
    rw [he,pow_one] at ha hb
    omega
  symm
  apply Nat.div_eq_of_lt_le ha
  rw [add_mul,one_mul]
  rw [add_mul,one_mul,mul_assoc] at hb
  omega

theorem shortest_clocks (hx : x%2 = 1) (h : Shortest n x k z) :
    dur k z ≤ dur n x ∧ dur n x - dur k z ≠ 1 ∧
      z = 3^(n-k)*x / 2^(dur n x - dur k z) := by
  obtain ⟨hl,hh⟩ := shortest_strip hx h
  rw [relative_price h.1.1.le] at hl hh
  have ho : 3^(n-k)%2 = 1 := by
    generalize n-k = d
    induction d with
    | zero => decide
    | succ d ih => rw [pow_succ];omega
  apply strip_integer (by rw [Nat.mul_mod,ho,hx]) h.1.2.1
    <;> push_cast <;> assumption

end
end Collatz.Histories
