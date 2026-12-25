module

public import Collatz.Precision.Sets

/-!
# The singleton bound for the dyadic digit push-forward
-/

@[expose] public section

namespace Collatz.Precision

open Filter Topology Function Finset Fourier Rees Matching Real GapLaw
open Classical

noncomputable section

variable {s p : ℕ} {ε c : ℝ} {d : Law}

/-- For positive ε and c this width works for every μ ≥ 1+ε
and every allowed error at least c, also at p = 0. -/
theorem rees_four_one (he : 0 < ε) (hc : 0 < c) (hx : Exchange) :
    ∃ w : ℝ, 0 < w ∧ ∀ (s : ℕ) (hs : 0 < s) (d : Law), d.Valid ε s →
      ∀ p : ℕ, (p:ℝ) ≤ w*s → ∀ b,
        |prob hs d (DigitTest s p b) - 1/(N p:ℝ)| ≤ c/(N p:ℝ) := by
  obtain ⟨v,C,hv,hC,ht⟩ := unreduced he one_pos hx
  obtain ⟨w,hw,hwv,h⟩ := all_lengths hv (ht.and (make_small one_pos hc C))
  refine ⟨w,hw,?_⟩
  intro s hs d hd p hps b
  rw [rees_test]
  rcases eq_zero_or_pos p with h₀|hp
  · subst p
    have h₁ : Raw s 0 0 0 b = fun _ => True := by
      funext G
      simp [Raw,N,M,Nat.modEq_one]
    rw [h₁,prob_all he hs hd]
    simpa [N] using hc.le
  obtain ⟨hl,hr⟩ := h s p hp hps
  have hd' := (hl hs d hd 0 p
    (fits_binary (hps.trans (mul_le_mul_of_nonneg_right hwv (Nat.cast_nonneg _))))).2
  have he' := (hd' 0 b).trans hr
  rw [K,show M 0 = 1 by rfl,one_mul] at he'
  have hn : (0:ℝ) < N p := by exact_mod_cast N_pos p
  rw [le_div_iff₀ hn,mul_comm,← show ∀ x : ℝ, |(N p:ℝ)*x| = (N p:ℝ)*|x| from
    fun x => by rw [abs_mul,abs_of_pos hn],mul_sub,mul_one_div,div_self hn.ne']
  exact he'

end

end Collatz.Precision
