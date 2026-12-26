module

public import Records.Cancel

/-! Equal-depth and equal-duration displacements from a single endpoint comparison. No bound on the number of steps or on the intermediate offsets is needed. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

variable {n m S k D X Z i j a e : ℕ} {w : Bits S} {t B U ε : ℝ}

def peakBudget (S : ℕ) (B : ℝ) := S * exp B / 3

lemma barrier_cost {J : ℕ} (h : barriers m J B U w) :
    flow 0 w S ≤ gain w * peakBudget S B := by
  have hg := gain_pos w
  rw [flow_expansion w le_rfl,mul_zero,zero_add]
  calc
    _ ≤ ∑ _i ∈ range S, (gain w * exp B)/3 := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      rw [term_log]
      rcases input_binary w hi' with ht|ht
      · rw [ht,zero_div,zero_mul]; positivity
      have hb := (h i hi'.le (.inr ht)).1
      rw [ht]
      linarith only [mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (show -walk w i ≤ B by linarith)) hg.le]
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; unfold peakBudget; ring

lemma witness.bound {J : ℕ} (h : witness n m t ε w X Z k D)
    (hb : barriers m J B U w) :
    biasTerm X S ≤ rate X S * peakBudget S B ∧
    biasTerm Z D ≤ biasTerm X S + rate Z D/3 ∧
    ε * rate X S ≤ rate Z D * (1+((n-k:ℕ):ℝ))^2 := by
  obtain ⟨hX,_,_,_,hk,f,b,_,hf,hb',hg,hu,_⟩ := h
  have he : rate Z D = f := by rw [rate_eq,hk,hf]
  have hd : biasTerm Z D = b := by rw [biasTerm,flow_num,hb']
  rw [hd,he,rate,biasTerm,hX.1]
  exact ⟨barrier_cost hb,hu,hg⟩

lemma suffix_window (X i j : ℕ) :
    let g := rate (T^[i] X) j
    let Y : ℝ := T^[i+j] X
    Y - biasTerm X (i+j) ≤ g * (T^[i] X:ℝ) ∧ g * (T^[i] X:ℝ) ≤ Y := by
  dsimp only
  rw [bias_split,iterate_split,bits_affine (T^[i] X)]
  exact ⟨by linarith only [mul_nonneg (bias_nn X i) (rate_pos (T^[i] X) j).le],
    le_add_of_nonneg_right (bias_nn _ _)⟩

lemma paired_window {s d : ℕ} (hend : T^[j+d] Z = T^[i+s] X)
    (hc : oddCount (T^[i] X) s = oddCount (T^[j] Z) d)
    (ht : a+d=e+s) (h₁ : biasTerm X (i+s) ≤ U) (h₂ : biasTerm Z (j+d) ≤ U) :
    rate (T^[j] Z) d * |(initialDifference (T^[i] X) (T^[j] Z) a e:ℝ)| ≤ 2^a * U := by
  have he : rate (T^[j] Z) d * 2^e = rate (T^[i] X) s * 2^a := by
    rw [rate_eq,rate_eq,hc]
    have hh : (2:ℝ)^a*2^d=2^e*2^s := by rw [← pow_add,← pow_add,ht]
    field_simp
    linarith only [hh]
  obtain ⟨hx,hx'⟩ := suffix_window X i s
  obtain ⟨hz,hz'⟩ := suffix_window Z j d
  rw [hend] at hz hz'
  have hh : |rate (T^[j] Z) d*(T^[j] Z:ℝ) - rate (T^[i] X) s*(T^[i] X:ℝ)| ≤ U := by
    rw [abs_le]
    constructor <;> linarith only [hx,hx',hz,hz',h₁,h₂]
  rw [← abs_of_pos (rate_pos (T^[j] Z) d),← abs_mul]
  have hmul : rate (T^[j] Z) d * (initialDifference (T^[i] X) (T^[j] Z) a e:ℝ) =
      2^a * (rate (T^[j] Z) d*(T^[j] Z:ℝ) - rate (T^[i] X) s*(T^[i] X:ℝ)) := by
    unfold initialDifference
    push_cast
    linear_combination -(T^[i] X:ℝ)*he
  rw [hmul,abs_mul,abs_of_pos (by positivity : (0:ℝ)<2^a)]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

def spanCost (n S : ℕ) (B ε : ℝ) := peakBudget S B * (1+n)^2 / ε + 1/3

lemma peak_nn (S : ℕ) (B : ℝ) : 0 ≤ peakBudget S B := by unfold peakBudget; positivity

theorem depth_offset {s J : ℕ} {v : Bits (i+s)}
    (hw : witness n m t ε v X Z k D) (hb : barriers m J B U v)
    (hc : oddCount (T^[i] X) s = k) (ht : a+D=e+s) (hε : 0 < ε) :
    |(initialDifference (T^[i] X) Z a e:ℝ)| ≤ 2^a * spanCost n (i+s) B ε := by
  obtain ⟨hx,hz,hg⟩ := hw.bound hb
  have hp := rate_pos Z D
  have hm := peak_nn (i+s) B
  have hq : biasTerm X (i+s) ≤ rate Z D * (peakBudget (i+s) B * (1+n)^2 / ε) := by
    apply hx.trans
    rw [← mul_div_assoc,le_div_iff₀ hε]
    have hv : (1+((n-k:ℕ):ℝ))^2 ≤ (1+(n:ℝ))^2 := by gcongr; omega
    have hu := hg.trans (mul_le_mul_of_nonneg_left hv hp.le)
    linarith only [mul_le_mul_of_nonneg_right hu hm]
  have h₁ : biasTerm X (i+s) ≤ rate Z D * spanCost n (i+s) B ε := by
    unfold spanCost; linarith only [hq,hp]
  have h₂ : biasTerm Z D ≤ rate Z D * spanCost n (i+s) B ε := by
    unfold spanCost; linarith only [hq,hz]
  have H := paired_window (j := 0) (X := X) (Z := Z) (i := i) (s := s) (d := D)
    (by simpa using hw.2.2.2.1) (by simpa using hc.trans hw.2.2.2.2.1.symm)
    ht h₁ (by simpa using h₂)
  simp only [iterate_zero_apply] at H
  rw [mul_left_comm ((2:ℝ)^a)] at H
  exact (mul_le_mul_iff_right₀ hp).mp H

end
end Collatz.B2
