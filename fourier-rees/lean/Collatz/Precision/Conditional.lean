module

public import Collatz.Precision.Condition

/-!
# Uniform conditional law on every set of odd endpoint classes
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

variable {ε A : ℝ}

theorem conditional_law (he : 0 < ε) (ha : 0 < A) (hx : Exchange) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧
      ∀ᶠ s : ℕ in atTop, ∀ (hs : 0 < s) (d : Law), d.Valid ε s →
        ∀ h p, Fits v s h p → 0 < p → ∀ a,
          0 < prob hs d (start s h a) ∧
          ∀ Y ⊆ range (N p), (∀ b ∈ Y, b%2=1) →
            |prob hs d (fun G => start s h a G ∧ target s p Y G) / prob hs d (start s h a) -
              Y.card*(2/(N p:ℝ))| ≤ C*loss A s*(Y.card*(2/(N p:ℝ))) := by
  obtain ⟨v,C,hv,hC,ht⟩ := pairs he ha hx
  refine ⟨v,4*C,hv,by positivity,?_⟩
  filter_upwards [ht,make_small ha (by norm_num : (0:ℝ)<1/2) C] with s ht' hu hs d hd h p hk hp a
  have h₁ := (ht' hs d hd h 1 (restrict_bits hk hp) a 1).2 one_pos rfl
  rw [initial_event hs,K,Nat.cast_mul,show N 1 = 2 by rfl,Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h₁
  have hm : (0:ℝ) < M h := by exact_mod_cast M_pos h
  refine ⟨denominator hm hu h₁,?_⟩
  intro Y hY hodd
  rw [mul_assoc 4 C]
  exact conditional_sum he hs hd hu Y hY h₁
    (fun b hb => (ht' hs d hd h p hk a b).2 hp (hodd b hb))

end

end Collatz.Precision
