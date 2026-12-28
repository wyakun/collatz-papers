module

public import Weights.Stopped

/-! Two elementary estimates for the first passage kernel. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open B2 Rates
open Bridge (decay decay_pos)

def stretch := exp (3*P)
def shrink := stretch*damp 2
def fixed := stretch*bank 2
def heightFn (_ : ℕ) (x : ℝ) := x

lemma stretch_pos : 0 < stretch := exp_pos _
lemma fixed_pos : 0 < fixed := mul_pos stretch_pos (one_pos.trans_le (bank_ge (by norm_num)))
lemma shrink_bias : Bias shrink := by
  refine ⟨mul_pos stretch_pos (exp_pos _),?_⟩
  rw [shrink,stretch,damp,← exp_add,exp_lt_one_iff]
  linarith only [Grid.P_upper,log3pos]

variable {r n : ℕ} {x C : ℝ} {F : ℕ → ℝ → ℝ}

lemma stopped_mono (hf : ∀ r y, pass r y → F r y ≤ C*y)
    (r : ℕ) (x : ℝ) (n : ℕ) :
    stopped F r x n ≤ C * stopped heightFn r x n := by
  rw [stopped,stopped,← E_mul]
  apply E_mono slope_bias
  intro w
  by_cases h : dropAt 2 w ∧ test r x w
  · simp only [h.1,gain,h.2,ite_true,heightFn]
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left (hf _ _ h.2.last) (exp_pos _).le
  by_cases ht : dropAt 2 w
  · simp [ht,gain,show ¬test r x w from fun a => h ⟨ht,a⟩]
  · simp [ht]

lemma stopped_flow (hx : 0 ≤ x) (r n : ℕ) :
    stopped heightFn r x n ≤ stretch * toll 2 (1/4) 0 x n := by
  rw [stopped,toll,← E_mul]
  apply E_mono slope_bias
  intro w
  have hh := flow_nn hx w n
  by_cases hw : dropAt 2 w ∧ test r x w
  · have he : exp (-P*level w n) ≤ stretch := by
      apply exp_le_exp.mpr
      linarith only [mul_lt_mul_of_pos_left (hw.1.before (by norm_num)).2.1 P_pos]
    have hu : crossing 2 (1/4) x w := ⟨hw.1,hw.2.live⟩
    simp only [hu,hw.1,gain,hw.2,ite_true,heightFn,zero_add]
    exact mul_le_mul_of_nonneg_right he hh
  have he : (if dropAt 2 w then gain heightFn r x w else 0) = 0 := by
    by_cases ht : dropAt 2 w
    · simp [gain,ht,show ¬test r x w from fun a => hw ⟨ht,a⟩]
    simp [ht]
  rw [he,zero_add]
  exact mul_nonneg stretch_pos.le (ite_nonneg hh le_rfl)

lemma stopped_flow_sum (hx : 0 ≤ x) (r n : ℕ) :
    ∑ j ∈ range (n+1), stopped heightFn r x j ≤ shrink*x + fixed := by
  apply le_trans (sum_le_sum fun j _ => stopped_flow hx r j)
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (toll_sum (by norm_num : (0:ℝ) ≤ 2) hx (1/4) 0 n)
    stretch_pos.le).trans
  exact le_of_eq (by unfold shrink fixed; ring)

def kernelCost := stretch * (damp 2 * (constantB*(2+1+1)*(0+2)) + 4*inputCost 2)

lemma kernelCost_pos : 0 < kernelCost := by
  have hd : 0 < damp 2 := exp_pos _
  have := constantB_pos
  have h₂ := inputCost_pos (by norm_num : (0:ℝ) ≤ 2)
  have he := stretch_pos
  unfold kernelCost
  positivity

lemma stopped_flow_le (hx : 1/4 < x) (r n : ℕ) :
    stopped heightFn r x n ≤ kernelCost * decay n * x := by
  have hx' : 0 ≤ x := by linarith
  have hd : 0 < damp 2 := exp_pos _
  have ht := toll_le (by norm_num : (0:ℝ) ≤ 2) hx' (1/4) 0 n
  rw [zero_mul,zero_add] at ht
  have hc := mul_le_mul_of_nonneg_left (drop_cost (by norm_num : (0:ℝ) ≤ 2) n)
    (mul_nonneg hd.le hx')
  have hi := le_mul_of_one_le_right (mul_nonneg (inputCost_pos (by norm_num : (0:ℝ) ≤ 2)).le
    (decay_pos n).le) (show 1 ≤ 4*x by linarith)
  apply (stopped_flow hx' r n).trans
  apply (mul_le_mul_of_nonneg_left (ht.trans (add_le_add hc hi)) stretch_pos.le).trans
  exact le_of_eq (by unfold kernelCost; ring)

namespace Barrier

def boost (g : Barrier) (T : ℝ) (r : ℕ) (x : ℝ) := T*g.F r x + 4*x

variable (g : Barrier) {T : ℝ}

lemma boosted (ht : 0 < T) (ha : pass r x) :
    1 ≤ g.boost T r x ∧ x ≤ g.boost T r x ∧ g.boost T r x ≤ (T*g.K+4)*x := by
  have h₁ := mul_nonneg ht.le (g.nn r _ ha.pos)
  have h₂ := mul_le_mul_of_nonneg_left (g.upper _ _ ha) ht.le
  unfold boost
  constructor
  · linarith [ha.floor]
  exact ⟨by linarith [ha.pos],by linarith only [h₂]⟩

lemma stopped_boost (r : ℕ) (x T : ℝ) (j : ℕ) :
    stopped (g.boost T) r x j = T*stopped g.F r x j + 4*stopped heightFn r x j := by
  rw [stopped,stopped,stopped,← E_mul,← E_mul,← E_add]
  apply E_congr
  intro w
  by_cases hd : dropAt 2 w
  · by_cases ht : test r x w <;> simp [hd,gain,ht,boost,heightFn]
    ring
  simp [hd]

end Barrier

end
end Collatz.Weights
