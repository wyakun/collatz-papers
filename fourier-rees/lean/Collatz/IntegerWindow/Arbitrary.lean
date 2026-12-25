module

public import Collatz.IntegerWindow.Predecessor

/-!
# Translated integer counts with unrestricted first letter

All three refined starting classes have the same expected count.
The extra cost of a factor three in the interval budget is absorbed
by reducing the exponential width once.
-/

@[expose] public section

namespace Collatz.IntegerWindow

open Finset Filter Rees GapLaw Precision

noncomputable section

variable {s S h p : ℕ} {v u X L C ε A : ℝ}

def fullExpected (s S h p : ℕ) (L : ℝ) :=
  (S.choose s:ℝ) * (L/N S) / K h p

theorem third (s S h p : ℕ) (L : ℝ) :
    expected (s+1) (S+1) h p (2*L/3) = fullExpected s S h p L / 3 := by
  rw [expected,fullExpected,Nat.add_sub_cancel,Nat.add_sub_cancel,N_succ]
  push_cast
  ring

lemma three_radius (hu : 0 < u) :
    ∀ᶠ s : ℕ in atTop, 3 * radius (u/2) s ≤ radius u (s+1) := by
  have h : 1 < (2:ℝ)^(u/2) := Real.one_lt_rpow (by norm_num) (by positivity)
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt h).eventually
    (eventually_ge_atTop (3:ℝ))] with s hs
  change 3 ≤ radius (u/2) s at hs
  refine (mul_le_mul_of_nonneg_right hs (radius_pos _ _).le).trans ?_
  rw [radius_eq,radius_eq,← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith

lemma before_fits (hk : FitsInterval v s S h p L)
    (hr : 3 * radius v s ≤ radius u (s+1)) (hl : 0 < L) :
    FitsInterval u (s+1) (S+1) h p (2*L/3) := by
  constructor
  · exact le_trans hk.1 (by linarith [radius_pos v s])
  have hlen : 0 < (2*L/3)/(N (S+1):ℝ) := by positivity
  apply hk.2.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hr hlen.le)
  rw [N_succ]
  push_cast
  apply le_of_eq
  have := N_real S
  field_simp

lemma sum_three (f : ℕ → ℝ) {e b : ℝ}
    (he : ∀ i ∈ range 3, |f i - b/3| ≤ e*(b/3)) :
    |(∑ i ∈ range 3, f i) - b| ≤ e*b := by
  calc
    _ = |∑ i ∈ range 3, (f i - b/3)| := by
      rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
      norm_num
      rw [show 3 * (b / 3) = b by ring]
    _ ≤ ∑ _i ∈ range 3, e*(b/3) := (abs_sum_le_sum_abs _ _).trans (sum_le_sum he)
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; push_cast; ring

/-- Both initial parities are allowed, with the same exponent budget
as for an initial one. No upper bound on S/s or the translation. -/
theorem all_starts (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) (ha : 0 < A) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ S : ℕ, (1+ε)*s ≤ S →
        ∀ h p : ℕ, ∀ X L : ℝ, 0 ≤ X → 0 < L → FitsInterval v s S h p L →
          ∀ a b : ℕ,
          |((unrestricted s S h p a b X L).card:ℝ) - fullExpected s S h p L| ≤
            C * loss A s * fullExpected s S h p L := by
  obtain ⟨u,C,hu,hC,H⟩ := translated lines logs (show 0 < ε/2 by positivity) ha
  obtain ⟨D,hD⟩ := eventually_atTop.mp H
  refine ⟨u/2,C,by positivity,hC,?_⟩
  filter_upwards [eventually_ge_atTop D,eventually_gt_atTop (0:ℕ),three_radius hu]
    with s hd hs hr
  intro S hS h p X L hx hl hk a b
  have h₁ : (1:ℝ) ≤ s := by exact_mod_cast hs
  have h₂ : (1+ε/2)*((s+1:ℕ):ℝ) ≤ ((S+1:ℕ):ℝ) := by push_cast; nlinarith
  have h₃ := before_fits hk hr hl
  have h₄ : loss A (s+1) ≤ loss A s :=
    one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.le_succ s) ha.le)
  rw [split_class,Nat.cast_sum]
  apply sum_three
  intro i _
  obtain ⟨r,b',Y,hY,eq⟩ := predecessor_count s S h p (a%M h + M h*i) b X L hx
  have e := hD (s+1) (by omega) _ h₂ h p Y (2*L/3) hY (by positivity) h₃ r b'
  rw [third] at e
  rw [eq]
  refine e.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₄ hC.le) ?_)
  unfold fullExpected
  positivity

end

end Collatz.IntegerWindow
