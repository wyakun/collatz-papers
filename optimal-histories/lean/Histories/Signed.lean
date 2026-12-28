module

public import Histories.Extrema

/-! First and same-length competition. A positive signed gap at a nontrivial endpoint either wins or is strictly dominated by a winner smaller than half the input. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

def Admissible (x : ℕ) := x%2 = 1 ∧ 1 < x ∧ U x ≠ 1

lemma Win.admissible (hw : Win n x) (hx : 1 < x) : Admissible x := by
  refine ⟨hw.1,hx,?_⟩
  intro h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.depth.ne'
  exact hx.ne' (only_one hw (by rw [iterate_succ_apply,h,fixed]))

lemma Win.signed_eq (hw : Win n x) : signed n x = score n x := by rw [score,ite_eq_left hw]

lemma Win.signed_pos (hw : Win n x) : 0 < signed n x := by
  rw [hw.signed_eq]; exact score_pos.mpr hw

lemma signed_positive (hx : x%2 = 1) :
    0 < signed n x ↔ table (n-1) (U^[n] x) < bias n x := by
  rw [signed,sub_pos,value,energy_gain hx,sub_lt_sub_iff_left,
    log_lt_log_iff (mul_pos (gain_pos _ _) (real_pos hx))
      (sub_pos.mpr (table_lt (odd_iter hx n) _)),bias]
  constructor <;> intro h <;> linarith

lemma twice_small : 2 * toll 3 < toll 1 := by
  have h : (1+1/(3*(3:ℝ)))^2 < 1+1/(3*(1:ℝ)) := by norm_num
  have he := log_lt_log (by positivity) h
  rw [log_pow] at he
  norm_num [toll] at he ⊢
  exact he

theorem signed_endpoint (hx : Admissible x) (hn : 0 < n) (hp : 0 < signed n x) :
    U^[n] x ≠ 1 := by
  intro h
  have hu := hx.2.2
  by_cases hn' : n = 1
  · subst n
    exact hu h
  have h₁ : toll x ≤ toll 3 := toll_anti (by decide)
    (by have := hx.1; have := hx.2.1; omega)
  have h₂ : toll (U x) ≤ toll 3 := toll_anti (by decide) (by have := odd_part x; omega)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  have hb := cost_bound (odd_iter hx.1 2) k
  rw [signed,h,value_one,Nat.cast_sub hn,Nat.cast_one,hk,cost_add,
    show cost 2 x = toll x + toll (U x) by simp [cost_cons]] at hp
  push_cast at hp
  linarith only [h₁,h₂,twice_small,hb,hp]

lemma price_interval (hx : x%2 = 1) (hp : 0 < signed n x)
    (hw : Win n z) (he : U^[n] z = U^[n] x) :
    gain n z*z ≤ gain n x*x ∧ gain n x*x < gain n z*((z:ℝ)+1/3) := by
  have h₁ := (actual hx n).le_table le_rfl
  have h₂ := (signed_positive hx).mp hp
  rw [← he,← hw.2.1,bias,bias,he] at h₁
  rw [bias,← he] at h₂
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.depth.ne'
  have h₃ := margin_le (actual hw.1 k.succ)
  rw [bias] at h₃
  rw [Nat.succ_sub_one] at h₂
  constructor <;> linarith only [h₁,h₂,h₃]

lemma compare_dyadic (hx : x%2 = 1) (hz : z%2 = 1)
    (h₁ : gain n z*z ≤ gain n x*x) (h₂ : gain n x*x < gain n z*((z:ℝ)+1/3)) :
    z = x ∨ 2*z < x := by
  by_cases h : dur n x ≤ dur n z
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le h
    have hg : gain n x = gain n z * 2^d := by
      rw [gain,gain,hd,pow_add]
      field_simp
    rw [hg,mul_assoc] at h₁ h₂
    have hle := (mul_le_mul_iff_right₀ (gain_pos n z)).mp h₁
    have hlt := (mul_lt_mul_iff_right₀ (gain_pos n z)).mp h₂
    have ha : z ≤ 2^d*x := by exact_mod_cast hle
    have hb : 2^d*x < z+1 := by
      exact_mod_cast (show (2:ℝ)^d*x < z+1 by linarith only [hlt])
    have he : 2^d*x=2^0*z := by simp;omega
    exact Or.inl (dyadic_unique hx hz he).1.symm
  have hg : 2*gain n x ≤ gain n z := by
    rw [gain,gain,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    have ht := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show dur n z+1 ≤ dur n x by omega)
    rw [pow_succ] at ht
    linarith only [mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 3^n)]
  have hle : 2*z ≤ x := by
    have hm := (mul_le_mul_of_nonneg_right hg (real_pos hz).le).trans h₁
    have he : (2:ℝ)*z ≤ x := (mul_le_mul_iff_right₀ (gain_pos n x)).mp (by
      linarith only [hm])
    exact_mod_cast he
  exact Or.inr (by omega)

theorem signed_dominance (hx : Admissible x) (hn : 0 < n) (hp : 0 < signed n x) :
    Win n x ∨ ∃ z, 1 < z ∧ 2*z < x ∧ Win n z ∧ U^[n] z = U^[n] x ∧
      signed n x < score n z := by
  have hu := signed_endpoint hx hn hp
  have h : 0 < inc n (U^[n] x) := by
    rw [inc]
    unfold signed at hp
    linarith only [cost_le hx.1 (le_refl n),hp]
  obtain ⟨z,hw,he⟩ := row_exists (odd_iter hx.1 n) h
  obtain ⟨h₁,h₂⟩ := price_interval hx.1 hp hw he
  rcases compare_dyadic hx.1 hw.1 h₁ h₂ with h'|h'
  · subst z; exact Or.inl hw
  have hne : z ≠ 1 := fun e => hu (he.symm.trans (by rw [e,fixed]))
  refine Or.inr ⟨z,by have := hw.1; omega,h',hw,he,?_⟩
  have ht : cost n x < cost n z := by
    have heq : cost n x ≤ cost n z := by rw [hw.cost_eq,he]; exact cost_le hx.1 le_rfl
    apply lt_of_le_of_ne heq
    intro hh
    have hc : cost n x = value n (U^[n] x) := hh.trans (hw.cost_eq.trans (by rw [he]))
    have hw' := win_iff.mpr ⟨hx.1,hc,h⟩
    have := row_unique hw hw' he
    omega
  rw [← hw.signed_eq,signed,signed,he]
  exact sub_lt_sub_right ht _

end
end Collatz.Histories
