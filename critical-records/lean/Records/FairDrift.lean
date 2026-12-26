module

public import Records.Fair

/-! A drift estimate for fair bits. A block of 32 zeros eliminates all states whose square root is at most 3000. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Starts
open Rees Exchange Fourier

variable {h : ℝ}

def average (n : ℕ) (h : ℝ) :=
  E (1/2) (fun w : Bits n => √(flow h w n))

lemma root_step (hh : 0 ≤ h) : average 1 h ≤ (49/50)*√h+1 := by
  have hx := Real.sqrt_nonneg h
  have ht := Real.sq_sqrt hh
  have hp : √((3*h+1)/2) ≤ 123/100*√h+1 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith⟩
  have hm : √(h/2) ≤ 71/100*√h := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith⟩
  rw [average,fair_one]
  norm_num [flow,input] at hp hm ⊢
  linarith

lemma average_step (hh : 0 ≤ h) (n : ℕ) :
    average (n+1) h ≤ 49/50*average n h+1 := by
  rw [average,E_append n 1]
  apply le_trans (b := E (1/2) (fun w : Bits n => 49/50*√(flow h w n)+1))
  · apply E_mono fair_bias
    intro w
    have he := root_step (flow_nn hh w n)
    simp only [flow_right _ _ le_rfl]
    exact he
  rw [E_add,E_mul,E_const,average]

lemma average_bdd (hh : 0 ≤ h) (n : ℕ) : average n h ≤ √h+50 := by
  induction n with
  | zero => simp [average,flow]
  | succ n ih => linarith [average_step hh n,Real.sqrt_nonneg h]

lemma weak_fair (hh : 0 ≤ h) (hl : √h ≤ 3000) :
    prob (1/2) (live (1/4) h (n := 32)) ≤ 1-1/2^32 := by
  let w : Bits 32 := fun _ => false
  have hn : ¬ live (1/4) h w := by
    intro hw
    have hu := hw 32 (by decide) le_rfl
    unfold w at hu
    rw [zero_flow] at hu
    nlinarith [Real.sq_sqrt hh,Real.sqrt_nonneg h]
  have he : prob (1/2) (fun x : Bits 32 => x ≠ w) = 1-1/2^32 := by
    rw [fair_prob]
    have hd : (@Finset.filter (Bits 32) (fun x => x ≠ w) (fun _ => Classical.propDecidable _) univ) = univ.erase w := by
      ext x; simp
    rw [hd,card_erase_of_mem (mem_univ w),card_univ]
    norm_num [N,Bits,Fintype.card_fun]
  rw [← he]
  exact prob_mono fair_bias (fun _ hx e => hn (e ▸ hx))

def reserve (h : ℝ) := 2^40 + √h
def contraction : ℝ := 1-1/2^40

lemma reserve_pos (h : ℝ) : 0 < reserve h := by unfold reserve; positivity
lemma contraction_pos : 0 < contraction := by norm_num [contraction]
lemma contraction_lt : contraction < 1 := by norm_num [contraction]

theorem killed (hh : 0 ≤ h) :
    E (1/2) (fun w : Bits 32 => if live (1/4) h w then reserve (flow h w 32) else 0) ≤
      contraction*reserve h := by
  apply le_trans (b := E (1/2) (fun w : Bits 32 =>
    2^40*(if live (1/4) h w then 1 else 0) + √(flow h w 32)))
  · apply E_mono fair_bias
    intro w
    split <;> simp [reserve,Real.sqrt_nonneg]
  rw [E_add,E_mul]
  change 2^40 * prob (1/2) (live (1/4) h (n := 32)) + average 32 h ≤ _
  have ha : average 32 h ≤ 49/50*√h+50 := by
    linarith only [average_step hh 31,average_bdd hh 31]
  unfold contraction reserve
  rcases le_or_gt (√h) 3000 with hl|hl
  · linarith only [ha,weak_fair hh hl,Real.sqrt_nonneg h]
  linarith only [ha,hl,prob_le_one fair_bias (live (1/4) h (n := 32))]

end Starts

end
end Collatz.B2
