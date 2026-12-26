module

public import Records.Weak

/-! The same killed renewal estimate without an endpoint condition. Survival is required only up to the witnessing time. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Classical Filter

noncomputable section

open Real
variable {a h R b : ℝ} {n j : ℕ}

def deep (a h b : ℝ) (x : Bits n) :=
  ∃ i ≤ n, level x i ≤ -b ∧ ∀ k, 0 < k → k ≤ i → a ≤ flow h x k

lemma deep_tail {u : Bits j} {v : Bits n} (hb : R < b)
    (hd : dropAt R u) (hw : deep a h b (Fin.append u v)) :
    live a h u ∧ deep a (flow h u j) (b+level u j) v := by
  obtain ⟨i,hi,hh,hs⟩ := hw
  have hj : j ≤ i := by
    by_contra! ht
    rw [level_left u v ht.le] at hh
    linarith [hd.2 i ht]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [level_right u v (by omega)] at hh
  refine ⟨?_,k,by omega,by linarith,?_⟩
  · intro t ht ht'
    rw [← flow_left u v ht']
    exact hs t ht (by omega)
  intro t ht ht'
  rw [← flow_right u v (by omega : t ≤ n)]
  exact hs _ (by omega) (by omega)

def Gauge.upper (g : Gauge a) (b : ℝ) := exp (g.κ*(g.R-b))

lemma Gauge.free_bound (g : Gauge a) (n : ℕ) :
    ∀ h b : ℝ, 0 ≤ h → prob slope (deep a h b (n := n)) ≤ g.upper b * (g.L+h) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h b hh
    have hL : 1 ≤ g.L+h := g.hL.trans (le_add_of_nonneg_right hh)
    by_cases hb : b ≤ g.R
    · apply (prob_le_one slope_bias _).trans
      exact one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (mul_nonneg g.hκ.le (sub_nonneg.mpr hb))) hL
    have hb' := lt_of_not_ge hb
    have hf : 0 < g.upper b := exp_pos _
    have hs := g.step_pos
    have he (x : Bits n) : ¬(deep a h b x ∧ Above slope 1 g.R x) := by
      rintro ⟨⟨i,hi,ht,_⟩,ha⟩
      have hk : 0 ≤ g.R + level x i := ha i hi
      linarith
    apply (stop_cover g.R _).trans
    rw [prob_empty _ he,zero_add]
    apply le_trans _ (show g.upper b * g.step * (g.δ * (g.L+h)) ≤ g.upper b * (g.L+h) by
      have ht : g.step*g.δ < 1 := g.slack
      linarith only [mul_le_mul_of_nonneg_right ht.le
        (mul_nonneg hf.le (zero_le_one.trans hL))])
    apply le_trans _ (mul_le_mul_of_nonneg_left (g.free h hh n) (mul_pos hf hs).le)
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ (mem_range.mp hj))
    apply stop_step _ (fun _ hu _ hw => (deep_tail hb' hu hw).1)
    intro u hu
    have hj' := (hu.1.before g.hR).1
    have hh' := flow_nn hh u j
    apply (prob_mono slope_bias (fun _ hw => (deep_tail hb' hu.1 hw).2)).trans
    apply (ih k (by omega) _ _ hh').trans
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (zero_le_one.trans g.hL) hh')
    rw [Gauge.upper,Gauge.upper,Gauge.step,← exp_add,exp_le_exp,← mul_add]
    apply mul_le_mul_of_nonneg_left _ g.hκ.le
    linarith [(hu.1.before g.hR).2.1,g.hR]

theorem Gauge.deep_bound (g : Gauge a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h b : ℝ), 0 ≤ h →
      prob slope (deep a h b (n := n)) ≤ C*(1+h)*exp (-g.κ*b) := by
  have hl := one_pos.trans_le g.hL
  refine ⟨exp (g.κ*g.R)*g.L,mul_pos (exp_pos _) hl,?_⟩
  intro n h b hh
  apply (g.free_bound n h b hh).trans
  apply (mul_le_mul_of_nonneg_left (potential_le g.hL hh) (exp_pos _).le).trans
  apply le_of_eq
  rw [mul_sub,sub_eq_add_neg,exp_add,neg_mul]
  ring

theorem deep_survival (ha : 0 < a) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ (n : ℕ) (h b : ℝ), 0 ≤ h →
      prob slope (deep a h b (n := n)) ≤ C*(1+h)*exp (-κ*b) := by
  obtain ⟨g⟩ := gauge_exists ha
  obtain ⟨C,hC,h⟩ := g.deep_bound
  exact ⟨C,g.κ,hC,g.hκ,h⟩

end
end Collatz.B2
