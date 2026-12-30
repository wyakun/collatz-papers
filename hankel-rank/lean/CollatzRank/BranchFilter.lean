module

public import CollatzRank.ThreeTails

/-! A periodic word makes period differences geometric in each phase. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

variable {y : ℕ → ℚ} {s p : ℕ}

theorem branch_difference (hf : FormalState y)
    (hw : ∀ i, branch y (s+i) = branch y (s+p+i)) (j : ℕ) :
    2*(y (s+p+(j+1))-y (s+(j+1))) =
      (if branch y (s+j) then 3 else 1)*(y (s+p+j)-y (s+j)) := by
  rw [← Nat.add_assoc,← Nat.add_assoc s j,mul_sub, branch_step hf (s+p+j),
      branch_step hf (s+j), ← hw]
  split <;> ring

theorem branches_filter (hf : FormalState y)
    (hw : ∀ i, branch y (s+i) = branch y (s+p+i)) :
    ∃ h ≤ p, act ((X^s*(X^p-C (3^h/2^p)))*(X^p-1)) y = 0 := by
  let z (j : ℕ) := y (s+p+j)-y (s+j)
  let g (j : ℕ) : ℚ := if branch y (s+j) then 3 else 1
  have hs (j : ℕ) : 2*z (j+1) = g j*z j := branch_difference hf hw j
  have he (j : ℕ) : ∃ h ≤ j, 2^j*z j = 3^h*z 0 := by
    induction j with
    | zero => exact ⟨0,le_rfl,by ring⟩
    | succ j ih =>
      obtain ⟨h,hh,hh'⟩ := ih
      rw [pow_succ,mul_assoc,hs]
      unfold g
      split
      · exact ⟨h+1,by omega,by rw [pow_succ];linear_combination 3*hh'⟩
      · exact ⟨h,by omega,by simpa using hh'⟩
  obtain ⟨h,hh,h₀⟩ := he p
  have hper (j : ℕ) : z (p+j) = (3^h/2^p)*z j := by
    induction j with
    | zero =>
      rw [Nat.add_zero,div_mul_eq_mul_div,eq_div_iff (by positivity),mul_comm]
      exact h₀
    | succ j ih =>
      have hg : g (p+j) = g j := by simp only [g,← Nat.add_assoc,← hw j]
      have h₁ := hs (p+j)
      rw [hg,ih] at h₁
      rw [← Nat.add_assoc]
      apply mul_left_cancel₀ (show (2:ℚ) ≠ 0 by decide)
      linear_combination h₁-(3^h/2^p)*hs j
  refine ⟨h,hh,?_⟩
  have ha (t : ℕ) : act (X^p-1) y (s+t) = z t := by
    have ht : act (X^p-1) y = act (X^p) y-y := by
      simp only [act,map_sub,map_one,LinearMap.sub_apply]
      rfl
    rw [ht,Pi.sub_apply,act_X_pow,show s+t+p=s+p+t by omega]
  funext j
  rw [act_mul,act_period,Nat.add_assoc s p j,ha,ha,hper,sub_self]; rfl

end
end CollatzRank
