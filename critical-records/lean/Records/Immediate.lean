module

public import Records.ShellPrice
public import Records.Eviction

/-! Positive next-step attrition even after a fixed positive lower threshold on the original margin. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

def lost (n : ℕ) (u : ℝ) (X : ℕ) := u ≤ margin n X ∧ margin (n+1) X = 0
def loss (D : ℝ) (n l : ℕ) (u : ℝ) :=
  ∑ X ∈ (stock D n l).filter (lost n u), term n X
def lossC (D c u : ℝ) (p : ℕ) := (c/(3*N p:ℝ))*u/(4*inflation D)

lemma lossC_pos (D : ℝ) (hc : 0 < c) (hu : 0 < u) (p : ℕ) : 0 < lossC D c u p := by
  have := N_real p
  have := inflation_pos D
  unfold lossC; positivity

lemma chosen_sub {R : ℝ} (hn : 0 < n) (hu : 0 < u) (e : Trigger R δ H p) (D : ℝ) (j : ℕ) :
    chosen (shell D n j u) n p H ⊆ (shell D n j 0).filter (lost n u) := by
  intro X hx
  obtain ⟨hf,hh⟩ := mem_filter.mp hx
  obtain ⟨hp,hw⟩ := mem_filter.mp hf
  obtain ⟨hs,hx,hr⟩ := (mem_shell hn).mp hp
  exact mem_filter.mpr ⟨(mem_shell hn).mpr ⟨hs,hx,retained_mono hr hu.le⟩,
    (margin_iff hu).mpr hr,margin_zero (e.eliminate hw hh)⟩

lemma immediate_shell (h : Ready α D v δ u c B C n) (r : Capacity D v n p)
    (e : Trigger (C*ratio D c) δ H p) (hu : 0 < u) (hj : (j:ℝ) ≤ reach v*n) :
    lossC D c u p * Band.densityScale n ≤
    ∑ X ∈ (shell D n j 0).filter (lost n u), term n X := by
  have hn := h.valid.hn
  have hj' : j ≤ n := by have := short hj; omega
  have hh := shell_law (k := p) h r hj (by linarith) hu.le le_rfl
  have hw := part_pos j
  have ht : c/(3*N p:ℝ)*portionSize j*Band.size n ≤
      (chosen (shell D n j u) n p H).card := by
    apply le_trans _ (e.many hh)
    have := N_real p
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (h.band u le_rfl).lower hw.le]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (chosen_sub hn hu e D j)
    (fun X _ _ => term_nn n X))
  exact lift_lower hn hj' hu.le (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1) ht

theorem loss_estimate (h : Ready α D v δ u c B C n) (r : Capacity D v n p)
    (e : Trigger (C*ratio D c) δ H p) (hu : 0 < u) (hl : (l:ℝ) ≤ reach v*n) :
    lossC D c u p * (l+1:ℝ) * Band.densityScale n ≤ loss D n l u := by
  have hl' : l ≤ n := by have := short hl; omega
  rw [loss,stock_filter D h.valid.hn hl']
  apply le_trans _ (sum_le_sum (fun j hj => immediate_shell h r e hu (in_reach hl hj)))
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  exact le_of_eq (by ring)

end Energy

end
end Collatz.B2
