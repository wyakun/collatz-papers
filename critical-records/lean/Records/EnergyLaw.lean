module

public import Records.Immediate
public import Records.Delayed

/-! Joint quantifiers for the computable coefficient, truncated main term, single-step attrition and delayed survival. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

lemma value_loss (D u : ℝ) (hn : 0 < n) (l : ℕ) :
    loss D n l u + delayed D n l 1 ≤ value D n l := by
  rw [loss,sum_filter,delayed,← sum_add_distrib]
  apply sum_le_sum
  intro X _
  split
  · rename_i h
    simp [term,h.2]
  rw [zero_add]
  exact term_prefix hn 1 X

structure Results (D u a b c B K L M : ℝ) (n : ℕ) : Prop where
  hn : 0 < n
  range_le : ∀ l : ℕ, (l:ℝ) ≤ a*n → 2*l ≤ n
  scale : c*Band.densityScale n ≤ coefficient D n ∧
    coefficient D n ≤ B*Band.densityScale n
  approximate : ∀ l : ℕ, (l:ℝ) ≤ a*n →
    |value D n l-prediction D n l| ≤ K * prediction D n l * err n
  attrition : ∀ l : ℕ, (l:ℝ) ≤ a*n →
    L * (l+1:ℝ) * Band.densityScale n ≤ loss D n l u
  future : ∀ l k : ℕ, 0 < k → (l:ℝ)+k ≤ a*n →
    delayed D n l k ≤ surviving D n l k ∧
    surviving D n l k ≤ M * exp (-b*k) * (l+1:ℝ) * Band.densityScale n

theorem energy_law (lines : Subspace.External.Schlickewei23) (logs : Separation.External.BLS) :
    ∃ D₀ u a b : ℝ, 0 < D₀ ∧ 0 < u ∧ u ≤ 1/3 ∧ 0 < a ∧ 0 < b ∧
    ∀ D ≥ D₀, ∃ c B K L M : ℝ, 0 < c ∧ 0 < B ∧ 0 < K ∧ 0 < L ∧ 0 < M ∧
      ∀ᶠ n in atTop, Results D u a b c B K L M n := by
  obtain ⟨D₀,u,hd,hu,hu',h⟩ := prepare lines logs
  obtain ⟨v,δ,hv,hδ,h₀⟩ := h (1/8) (by norm_num) (by norm_num)
  refine ⟨D₀,u,reach v,lifeRate δ,hd,hu,hu',reach_pos hv,lifeRate_pos hδ,?_⟩
  intro D hD
  have hd' := hd.le.trans hD
  obtain ⟨c,B,C,hc,hB,hC,h₁⟩ := h₀ D hD
  have hr := mul_pos hC (ratio_pos hd' hc)
  obtain ⟨H,p,ht⟩ := trigger_exists hr hδ
  refine ⟨u*c,B/3,_,_,_,by positivity,by positivity,div_pos
    (budgetC_pos hd' hc hC hu) log2,lossC_pos D hc hu p,delayC_pos D hB hr,?_⟩
  filter_upwards [h₁,capacity hd' hv p] with n hh r
  have hn := hh.valid.hn
  exact ⟨hn,fun _ => short,coefficient_bounds hn hu.le hh.band,
    fun _ => stock_estimate hh r hu,fun _ => loss_estimate hh r ht hu,
    fun _ _ => delay_estimate hh r hu.le⟩

end Energy

end
end Collatz.B2
