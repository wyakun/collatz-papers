module

public import Records.ShellPrice

/-! Delayed loss of energy from the original set of representatives. Later arrivals are excluded. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Energy
open Starts Rees Exchange Fourier

variable {n k j l S X Y L p : ℕ} {D H t u α v b c B C δ : ℝ}

def delayed (D : ℝ) (n l k : ℕ) :=
  ∑ X ∈ stock D n l, term (n+k) X
def surviving (D : ℝ) (n l k : ℕ) :=
  ∑ X ∈ remain (stock D n l) n k, term n X
def delayC (D B R : ℝ) := lifeC R*(4*B/3)*inflation D

lemma delayC_pos (D : ℝ) (hB : 0 < B) {R : ℝ} (hR : 0 < R) :
    0 < delayC D B R := by
  have := lifeC_pos hR
  have := inflation_pos D
  unfold delayC; positivity

lemma delayed_le (D : ℝ) (hn : 0 < n) (l k : ℕ) :
    delayed D n l k ≤ surviving D n l k := by
  rw [surviving,remain,sum_filter]
  apply sum_le_sum
  intro X _
  split
  · exact term_prefix hn k X
  rename_i h
  exact (term_zero h).le

lemma delayed_shell (h : Ready α D v δ u c B C n) (r : Capacity D v n p)
    (hu : 0 ≤ u) (hk : 0 < k) (hj : (j:ℝ)+k ≤ reach v*n) :
    (∑ X ∈ remain (shell D n j 0) n k, term n X) ≤
      delayC D B (C*ratio D c)*exp (-lifeRate δ*k)*Band.densityScale n := by
  have hj' : (j:ℝ) ≤ reach v*n := by linarith
  have hr := h.hC
  have hr' := ratio_pos h.hd h.hc
  have h₁ := lifeC_pos (mul_pos hr hr')
  have hw := part_pos j
  have hp := shell_law (k := k) h r hj' (by linarith) le_rfl hu
  have ha := hp.lifespan hk (Nat.sub_le _ _)
  let a := lifeC (C*ratio D c)*exp (-lifeRate δ*k)*(4*B/3)
  have ht : ((remain (shell D n j 0) n k).card:ℝ) ≤ a * portionSize j * Band.size n := by
    apply ha.trans
    apply le_trans (mul_le_mul_of_nonneg_left hp.count.2 (by positivity))
    have hb := mul_le_mul_of_nonneg_left (h.band _ hu).upper hw.le
    unfold a
    linarith only [mul_le_mul_of_nonneg_left hb
      (show 0 ≤ lifeC (C*ratio D c)*exp (-lifeRate δ*k) by positivity)]
  have hjn : j ≤ n := by have := short hj'; omega
  apply (lift_upper h.valid.hn hjn (filter_subset _ _) ht).trans
  exact le_of_eq (by unfold delayC a; ring)

theorem delay_estimate (h : Ready α D v δ u c B C n) (r : Capacity D v n p)
    (hu : 0 ≤ u) (hk : 0 < k) (hl : (l:ℝ)+k ≤ reach v*n) :
    delayed D n l k ≤ surviving D n l k ∧
    surviving D n l k ≤ delayC D B (C*ratio D c)*exp (-lifeRate δ*k)*
      (l+1:ℝ)*Band.densityScale n := by
  have hn := h.valid.hn
  have hl' : (l:ℝ) ≤ reach v*n := by linarith
  have hl'' : l ≤ n := by have := short hl'; omega
  refine ⟨delayed_le D hn l k,?_⟩
  rw [surviving,remain,stock_filter D hn hl'']
  apply le_trans (sum_le_sum (fun j hj => delayed_shell (j := j) h r hu hk
    ((add_le_add_left (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj))) _).trans hl)))
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  exact le_of_eq (by ring)

end Energy

end
end Collatz.B2
