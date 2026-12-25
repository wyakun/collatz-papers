module

public import Collatz.Continuation.Main

/-!
# A decrease from the least representative after the specified steps

For p/4 ≤ j ≤ p this gives the decrease factor in Rees (4.2.2).
The available width is decreased so that 4p further bits fit.
-/

@[expose] public section

namespace Collatz.Continuation

open Function Filter Rees GapLaw Precision Real

noncomputable section

/-- Failure at any of the indicated odd times. -/
def fails (p y : ℕ) : Prop :=
  ∃ j : ℕ, p ≤ 4*j ∧ j ≤ p ∧ (2:ℝ)^(-((j:ℝ)/5)) * y ≤ U^[j] y

lemma rate_comparison (j : ℕ) :
    (2:ℝ)^((j:ℝ)/5) ≤ (6/5:ℝ)^j := by
  apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by positivity)
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show (j:ℝ)/5 * ((5:ℕ):ℝ) = j by push_cast; ring,
    rpow_natCast,← pow_mul,mul_comm j 5,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

lemma rate_budget {p J : ℕ} (hj : p ≤ 4*J) :
    (997/1000:ℝ)^J ≤ (2:ℝ)^(-((p:ℝ)/1024)) := by
  apply le_of_pow_le_pow_left₀ (by decide : (1024:ℕ) ≠ 0) (by positivity)
  rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    show -((p:ℝ)/1024) * ((1024:ℕ):ℝ) = -(p:ℝ) by push_cast; ring,
    rpow_neg (by norm_num : (0:ℝ) ≤ 2),rpow_natCast,← inv_pow,
    ← pow_mul,show J*1024 = 256*(4*J) by omega,pow_mul]
  apply le_trans _ (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num) hj)
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

variable {s p m : ℕ} {ε η : ℝ}

theorem Predictions.decrease (he : 0 < ε) {hs : 0 < s} {d : Law}
    (hd : d.Valid ε s) {E : Schedule → Prop}
    (ht : Predictions hs d E m η) (hp : 0 < p) (hm : 4*p ≤ m) :
    after hs d E (fails p) ≤ 1400 * (2:ℝ)^(-((p:ℝ)/1024)) := by
  let D : Source := ⟨s,hs,ε,he,d,hd,E,ht.1⟩
  let J := (p+3)/4
  have hj : p ≤ 4*J := by unfold J; omega
  have hJ : 1 ≤ J := by unfold J; omega
  apply le_trans _ (mul_le_mul_of_nonneg_left (rate_budget hj) (by norm_num))
  apply le_trans _ (ht.2.2.2.2 J hJ)
  change D.pr (fails p) ≤ D.pr (fun y => ∃ j : ℕ, J ≤ j ∧ 4*j ≤ m ∧ high j y)
  apply D.mono
  rintro y _ ⟨j,h₁,h₂,h₃⟩
  refine ⟨j,by unfold J; omega,by omega,?_⟩
  rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2),inv_mul_le_iff₀ (by positivity)] at h₃
  exact h₃.trans (mul_le_mul_of_nonneg_right (rate_comparison j) (Nat.cast_nonneg _))

theorem start_zero (s : ℕ) :
    Precision.start s 0 0 = (fun _ => True) := by
  ext G
  simp [Precision.start,M,Nat.ModEq,Nat.mod_one]

theorem rees_decrease (lines : Collatz.Subspace.External.Schlickewei23)
    (logs : Collatz.Separation.External.BLS) (he : 0 < ε) :
    ∃ v : ℝ, 0 < v ∧ ∀ (s : ℕ) (hs : 0 < s) (d : Law), d.Valid ε s →
      ∀ p : ℕ, (p:ℝ) ≤ v*s →
        prob hs d (fun G => fails p (U^[s] (G.initial s))) ≤
          s * (2:ℝ)^(-((p:ℝ)/1024)) := by
  obtain ⟨u,C,hu,_,H⟩ := starting_class lines logs he (show (0:ℝ)<1 by norm_num)
  obtain ⟨v,hv,hvu,hv'⟩ := all_lengths (show 0 < u/5 by positivity)
    (H.and (eventually_ge_atTop 1400))
  refine ⟨v,hv,?_⟩
  intro s hs d hd p hp
  have h₁ := prob_all he hs hd
  by_cases h : p = 0
  · subst p
    let D : Source := ⟨s,hs,ε,he,d,hd,fun _ => True,by rw [h₁]; norm_num⟩
    have ht := D.at_most_one (fails 0)
    change after hs d (fun _ => True) (fails 0) ≤ 1 at ht
    simp only [after,true_and,h₁,div_one] at ht
    simpa using ht.trans (show (1:ℝ) ≤ s by exact_mod_cast hs)
  have hp' := Nat.pos_of_ne_zero h
  obtain ⟨H',hs'⟩ := hv' s p hp' hp
  have hk : Fits u s 0 (4*p+1) := by
    apply fits_binary
    have hpos : (1:ℝ) ≤ p := by exact_mod_cast hp'
    have hw := mul_le_mul_of_nonneg_right hvu (Nat.cast_nonneg s)
    push_cast
    linarith
  have ht := (H' hs d hd 0 (4*p) hk 0).decrease he hd hp' le_rfl
  rw [start_zero,after] at ht
  simp only [true_and,h₁,div_one] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs') (by positivity))

end

end Collatz.Continuation
