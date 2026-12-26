module

public import Records.Parameters

/-! The protected reserves and gap clocks in Section 6. The clipping and floor losses are accounted for here. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Scale

variable {δ α κ C D : ℝ} {n S p m J l f : ℕ} {z : Params}

structure Clocks (δ α : ℝ) (n p m J l f : ℕ) : Prop where
  fit : 4*(p:ℝ) ≤ α*n
  start : δ*n ≤ p
  space : 2*p ≤ n
  positive : 0 < m
  small : 2*m < n
  reserve : 4*(m+1) ≤ p
  jle : J ≤ m
  jlow : δ*n ≤ J
  lle : l ≤ m
  early : (l:ℝ) ≤ α*n/2
  slack : 2*(J:ℝ)+2*(δ*n) ≤ l
  first : δ*n ≤ l
  gap : δ*n+f ≤ α*n/4
  lower : δ*n ≤ f

lemma clocks (hα : 0 < α) (hu : α ≤ 1) :
    ∀ᶠ n : ℕ in atTop,
    let m := ⌊α*n/100⌋₊
    Clocks (α/5000) α n ⌊α*n/4⌋₊ m (m/10) (m/2) ⌊α*n/8⌋₊ := by
  have he : ∀ᶠ n : ℕ in atTop, 10000 ≤ α*n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (10000/α))]
      with n h
    rwa [mul_comm,← div_le_iff₀ hα]
  filter_upwards [he] with n he
  let m := ⌊α*n/100⌋₊
  let p := ⌊α*n/4⌋₊
  let f := ⌊α*n/8⌋₊
  have ha := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) n)
  have h₁ : (m:ℝ) ≤ α*n/100 := Nat.floor_le (by positivity)
  have h₂ : α*n/100 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have h₃ : (p:ℝ) ≤ α*n/4 := Nat.floor_le (by positivity)
  have h₄ : α*n/4 < (p:ℝ)+1 := Nat.lt_floor_add_one _
  have h₅ : (f:ℝ) ≤ α*n/8 := Nat.floor_le (by positivity)
  have h₆ : α*n/8 < (f:ℝ)+1 := Nat.lt_floor_add_one _
  have hj : 10*((m/10:ℕ):ℝ) ≤ m := by exact_mod_cast (show 10*(m/10) ≤ m by omega)
  have hj' : (m:ℝ) ≤ 10*((m/10:ℕ):ℝ)+9 := by exact_mod_cast (show m ≤ 10*(m/10)+9 by omega)
  have hl : 2*((m/2:ℕ):ℝ) ≤ m := by exact_mod_cast (show 2*(m/2) ≤ m by omega)
  have hl' : (m:ℝ) ≤ 2*((m/2:ℕ):ℝ)+1 := by exact_mod_cast (show m ≤ 2*(m/2)+1 by omega)
  change Clocks _ α n p m _ _ f
  refine ⟨by linarith,by linarith,?_,?_,?_,?_,by omega,by linarith,by omega,
    by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · exact_mod_cast (show 2*(p:ℝ) ≤ n by linarith)
  · exact_mod_cast (show (0:ℝ)<m by linarith)
  · exact_mod_cast (show 2*(m:ℝ)<n by linarith)
  exact_mod_cast (show 4*((m:ℝ)+1) ≤ p by linarith)

lemma duration (_hD : 0 ≤ D) :
    ∀ᶠ n : ℕ in atTop, ∀ S : ℕ, |n*log 3-S*log 2| ≤ D → n ≤ S ∧ (S:ℝ) ≤ 3*n := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  have h₄ : log 3 < 3*log 2 := by
    have hh := log_lt_log (by norm_num : (0:ℝ)<3) (show (3:ℝ)<2^3 by norm_num)
    rwa [log_pow,Nat.cast_ofNat] at hh
  filter_upwards [log_small (sub_pos.mpr h₃) D 0,log_small (sub_pos.mpr h₄) D 0] with n h h'
  intro S hs
  rw [pow_zero] at h h'
  constructor
  · exact_mod_cast (show (n:ℝ) ≤ S from (mul_le_mul_iff_left₀ h₂).mp
      (by linarith only [h,(abs_le.mp hs).2]))
  exact (mul_le_mul_iff_left₀ h₂).mp (by linarith only [h',(abs_le.mp hs).1])

lemma Good.short (h : Good δ κ C n z) (ht : Clocks δ α n p m J l f)
    (hs : (S:ℝ) ≤ 3*n) :
    ShortBudget S n m J l z.L z.E (trial n) z.Q z.H z.R (z.u J) z.B z.U z.ε (a n) := by
  refine ⟨h.positive,h.eps,ht.lle,?_,le_rfl,?_,h.upper,h.reverse,h.span S hs,
    h.diagonal S l hs (by have := ht.small; have := ht.lle; omega)⟩
  · have hh := h.Lsmall
    unfold Params.H at hh
    push_cast at hh
    unfold Params.u
    exact_mod_cast (show 2*(J:ℝ)+z.E+z.L+z.Q*trial n ≤ (l:ℝ) by
      linarith only [hh,h.leave,ht.slack])
  unfold Params.u
  rw [pow_add,pow_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 2^2) _)
    h.lower (exp_pos _).le (by positivity)
end Scale

end
end Collatz.B2
