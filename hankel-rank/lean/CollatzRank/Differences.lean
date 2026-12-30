module

public import CollatzRank.CycleRank

/-! No nonzero difference of a positive cycle loses any of its period. -/

@[expose] public section
namespace CollatzRank
open Polynomial
noncomputable section

variable {x : ℤ} {a p j k : ℕ} {F : ℚ[X]}

theorem FirstReturn.distinct (h : FirstReturn x a p) (s : ℕ)
    (hj : 0 < j) (hjp : j < p) : orbit x (s+j) ≠ orbit x s := by
  intro he
  have hd := (h.least s j hj (return_period he)).2
  exact (not_le_of_gt hjp) (Nat.le_of_dvd hj hd)

private theorem sum_step {i j k l : ℕ}
    (hx : 0 < x) (hk : orbit x k ≠ orbit x i)
    (h : orbit x i + orbit x l = orbit x j + orbit x k)
    (h' : orbit x (i+1) + orbit x (l+1) = orbit x (j+1) + orbit x (k+1)) :
    orbit x j % 2 = 0 ↔ orbit x i % 2 = 0 := by
  have hi := orbit_pos hx i
  have hj' := orbit_pos hx j
  have hk' := orbit_pos hx k
  have hl := orbit_pos hx l
  rw [orbit,orbit,orbit,orbit] at h'
  split_ifs at h' <;> omega

theorem first_difference_period (hx : 0 < x) (hf : FirstReturn x a p)
    (hj : 0 < j) (hjp : j < p) (hk : 0 < k) (hkp : k < p) :
    ¬ ∀ t, orbit x (a+t)+orbit x (a+t+j+k) =
      orbit x (a+t+j)+orbit x (a+t+k) := by
  intro h
  apply hf.distinct a hj hjp
  apply parity_unique
  intro t
  rw [show a+j+t = a+t+j by omega]
  refine sum_step hx (hf.distinct _ hk hkp) (h t) ?_
  convert h (t+1) using 2 <;> congr 1 <;> omega

def NoMixedPeriod (F : ℚ[X]) (p : ℕ) : Prop :=
  ∀ j k : ℕ, 0 < j → j < p → 0 < k → k < p →
    ¬ F ∣ (X^j-1)*(X^k-1)

theorem no_mixed_period (hx : 0 < x) (hf : FirstReturn x a p)
    (h : act (X^a*F) (fun i => (orbit x i:ℚ)) = 0) : NoMixedPeriod F p := by
  intro j k hj hjp hk hkp hd
  apply first_difference_period hx hf hj hjp hk hkp
  have he : act (X^a*((X^j-1)*(X^k-1))) (fun i => (orbit x i:ℚ)) = 0 := by
    obtain ⟨R,hr⟩ := hd
    rw [hr,← mul_assoc,mul_comm,act_mul,h,map_zero]
  intro t
  have hs (n : ℕ) (v : ℕ → ℚ) (i : ℕ) : act (X^n-1) v i = v (i+n) - v i := by
    rw [act,map_sub,map_one,LinearMap.sub_apply,Pi.sub_apply]
    change act (X^n) v i - v i = _
    rw [act_X_pow]
  have hv := congrFun he t
  rw [act_mul,act_X_pow,act_mul,hs,hs,hs,Pi.zero_apply,Nat.add_comm t a] at hv
  have h₀ : (orbit x (a+t):ℚ)+orbit x (a+t+j+k) =
      (orbit x (a+t+j):ℚ)+orbit x (a+t+k) := by linarith
  exact_mod_cast h₀

end
end CollatzRank
