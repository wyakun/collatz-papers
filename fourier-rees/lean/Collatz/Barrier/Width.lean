module

public import Collatz.Barrier.Horizon

/-!
# Choosing the width uniformly as the drift crosses zero
-/

@[expose] public section

namespace Collatz.Barrier

open Finset Fourier Moment

noncomputable section

variable {n L m r x : ℝ}

def factor (L r : ℝ) := 1 + 1/r + (1+L*(1+L/r))/r

lemma factor_ge (hL : 0 ≤ L) (hr : 0 < r) : 1 ≤ factor L r := by
  unfold factor
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))

lemma width (hn : 1 ≤ n) (hm : 0 ≤ m) (hm' : m ≤ L) (hr : 0 < r) :
    ∃ a K : ℝ, 0 < a ∧ 0 ≤ K ∧ a*m ≤ r ∧ 1+n/a*m ≤ K*r ∧
      1/a + K/n*(a+L) ≤ factor L r * (1/Real.sqrt n+m) := by
  have hn' : 0 < n := by linarith
  have hL := hm.trans hm'
  let h := 1/Real.sqrt n
  have hh : 0 < h := by unfold h; positivity
  have hh' : h ≤ 1 := by
    apply (div_le_one (by positivity : 0 < Real.sqrt n)).mpr
    exact Real.one_le_sqrt.mpr hn
  have hh2 : 1/n = h^2 := by unfold h; rw [div_pow,one_pow,Real.sq_sqrt hn'.le]
  let d := h + m/r
  let a := 1/d
  have hd : 0 < d := by unfold d; positivity
  have ha : 0 < a := by unfold a; positivity
  have had : a*d = 1 := one_div_mul_cancel hd.ne'
  have he : 1/a = d := one_div_one_div d
  have hr' : m ≤ d*r := by unfold d; rw [add_mul,div_mul_cancel₀ _ hr.ne']; exact le_add_of_nonneg_left (by positivity)
  have he' : a*m ≤ r := by
    rw [show a = 1/d from rfl, div_mul_eq_mul_div, one_mul, div_le_iff₀ hd]
    rwa [mul_comm r]
  let K := (1+n/a*m)/r
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨a,K,ha,hk,he', (div_mul_cancel₀ _ hr.ne').symm.le, ?_⟩
  have hd' : d ≤ 1+L/r := add_le_add hh' (div_le_div_of_nonneg_right hm' hr.le)
  have hd'' : h ≤ d := le_add_of_nonneg_right (by positivity)
  have u : K/n = (h^2+d*m)/r := by
    unfold K
    rw [← he,← hh2]
    field_simp
  have e : (h^2+d*m)*(a+L) ≤ (h+m)*(1+L*(1+L/r)) := by
    calc
      _ ≤ (d*h+d*m)*(a+L) := by rw [sq]; gcongr
      _ = (h+m)*(1+L*d) := by
        rw [← mul_add, mul_comm d, mul_assoc, mul_add d, mul_comm d a, had, mul_comm d L]
      _ ≤ _ := by gcongr
  rw [u,div_mul_eq_mul_div,he]
  refine (add_le_add (le_refl _) (div_le_div_of_nonneg_right e hr.le)).trans ?_
  unfold d factor
  apply sub_nonneg.mp
  convert add_nonneg hm (div_nonneg hh.le hr.le) using 1
  unfold h
  ring

end

end Collatz.Barrier
