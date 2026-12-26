module

public import Records.Capacity
public import Records.StripLaw

/-! The truncated energy of the least positive representatives, including its leading coefficient and relative error. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

lemma frame_shell (hn : 0 < n) (S j : ℕ) :
    frame (window j S) n S 0 =
      (Ico (side S j) (2*side S j)).filter (fun X => X ∈ base n S) := by
  ext X
  rw [mem_frame hn,in_window,mem_filter,mem_Ico,base_iff hn]
  exact ⟨fun h => ⟨h.1,h.1.2.trans_le (side_limit _ _),h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

lemma in_strip (hn : 0 < n) (S j : ℕ) :
    (∑ X ∈ frame (window j S) n S 0, term n X) = stripValue n S (side S j) := by
  rw [frame_shell hn,sum_filter,stripValue]
  apply sum_congr rfl
  intro X _
  by_cases hx : X ∈ base n S <;> simp [hx,term,score]

lemma shell_sum (hn : 0 < n) (D : ℝ) (j : ℕ) :
    (∑ X ∈ shell D n j 0, term n X) =
      ∑ S ∈ Band.slots D n, stripValue n S (side S j) := by
  have hd : (↑(Band.slots D n) : Set ℕ).PairwiseDisjoint
      (fun S => frame (window j S) n S 0) := by
    intro S _ T _ h
    apply Finset.disjoint_left.mpr
    intro X hx hy
    exact h (((mem_frame hn).mp hx).2.2.symm.trans ((mem_frame hn).mp hy).2.2)
  rw [shell,pool,sum_biUnion hd]
  exact sum_congr rfl fun _ _ => in_strip hn _ _

lemma stock_sum (D : ℝ) (hn : 0 < n) (hl : l ≤ n) (f : ℕ → ℝ) :
    (∑ X ∈ stock D n l, f X) =
      ∑ j ∈ range (l+1), ∑ X ∈ shell D n j 0, f X := by
  rw [stock,sum_biUnion (disjoint_shell D hn hl)]

lemma stock_filter (D : ℝ) (hn : 0 < n) (hl : l ≤ n) (P : ℕ → Prop)
    [DecidablePred P] (f : ℕ → ℝ) :
    (∑ X ∈ (stock D n l).filter P, f X) =
      ∑ j ∈ range (l+1), ∑ X ∈ (shell D n j 0).filter P, f X := by
  simp_rw [sum_filter]
  exact stock_sum D hn hl _

def value (D : ℝ) (n l : ℕ) := ∑ X ∈ stock D n l, term n X
def prediction (D : ℝ) (n l : ℕ) := (l+1:ℝ)*log 2*coefficient D n

lemma in_reach (hl : (l:ℝ) ≤ reach v*n) (hj : j ∈ range (l+1)) :
    (j:ℝ) ≤ reach v*n := (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj))).trans hl

theorem stock_estimate (h : Ready α D v δ u c B C n) (r : Capacity D v n p)
    (hu : 0 < u) (hl : (l:ℝ) ≤ reach v*n) :
    |value D n l - prediction D n l| ≤
      (budgetC C D c u/log 2)*prediction D n l*err n := by
  have hn := h.valid.hn
  have hl' : l ≤ n := by have := short hl; omega
  have he : prediction D n l = ∑ _ ∈ range (l+1), log 2*coefficient D n := by
    rw [prediction,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  conv_lhs => rw [value,stock_sum D hn hl',he,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b := ∑ _ ∈ range (l+1), budgetC C D c u * coefficient D n * err n)
  · apply sum_le_sum
    intro j hj
    rw [shell_sum hn]
    exact strip_sum h hu (fun _ hs => r.strip hs (in_reach hl hj))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,prediction]
  have := log2
  exact le_of_eq (by field_simp)

theorem energy (lines : Subspace.External.Schlickewei23) (logs : Separation.External.BLS) :
    ∃ D₀ a : ℝ, 0 < D₀ ∧ 0 < a ∧ ∀ D ≥ D₀, ∃ K : ℝ, 0 < K ∧
    ∀ᶠ n : ℕ in atTop, ∀ l : ℕ, (l:ℝ) ≤ a*n →
      |value D n l - prediction D n l| ≤ K*prediction D n l*err n := by
  obtain ⟨D₀,u,hd,hu,_,h⟩ := prepare lines logs
  obtain ⟨v,δ,hv,_,h₀⟩ := h (1/8) (by norm_num) (by norm_num)
  refine ⟨D₀,reach v,hd,reach_pos hv,?_⟩
  intro D hD
  have hd' := hd.le.trans hD
  obtain ⟨c,B,C,hc,_,hC,h₁⟩ := h₀ D hD
  refine ⟨_,div_pos (budgetC_pos hd' hc hC hu) log2,?_⟩
  filter_upwards [h₁,capacity hd' hv 0] with n hh r
  exact fun _ => stock_estimate hh r hu

end Energy

end
end Collatz.B2
