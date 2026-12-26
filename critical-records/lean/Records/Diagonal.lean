module

public import Records.ShortShift
public import Records.RunLaw

/-! On a balanced run the common endpoint bounds the actual difference using just one prefix height. The full veto rules out equality after divisibility. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

variable {n m p S k D X Z i j J l L E b Q H R u d : ℕ}
    {w : Bits S} {t B U ε a : ℝ}

lemma rate_quiet (hx : bits X S=w) (hl : l ≤ S) (hi : i ≤ l)
    (hg : ¬highPast a (front l w)) : rate X i ≤ exp (4*a*l*log 3) := by
  subst w
  rw [front_bits hl] at hg
  have hq : Exchange.quiet slope a l i (bits X l) :=
    Classical.byContradiction fun hh => hg ⟨i,mem_range.mpr (by omega),hh⟩
  have hh := (abs_le.mp hq).2
  rw [← prefix_rate X l hi,walk_eq,exp_le_exp]
  apply mul_le_mul_of_nonneg_right _ (log_pos (by norm_num : (1:ℝ)<3)).le
  unfold Rates.height
  linarith only [hh]

lemma balanced_size {x : Bits (i+d)}
    (hw : witness n m t ε x X Z k (j+d)) (hb : barriers m J B U x)
    (hf : rate Z (j+d) ≤ rate X (i+d) * (2^L*exp B))
    (hc : oddCount (T^[i] X) d = oddCount (T^[j] Z) d) :
    |(T^[j] Z:ℝ)-(T^[i] X:ℝ)| ≤
      rate X i * (peakBudget (i+d) B + 2^L*exp B/3) := by
  obtain ⟨hx,hz,_⟩ := hw.bound hb
  let c := peakBudget (i+d) B + 2^L*exp B/3
  have he : rate (T^[i] X) d = rate (T^[j] Z) d := by rw [rate_eq,rate_eq,hc]
  have hu : biasTerm X (i+d) ≤ rate X (i+d) * c := by
    unfold c
    apply hx.trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (rate_pos _ _).le
  have hv : biasTerm Z (j+d) ≤ rate X (i+d) * c := by
    unfold c
    linarith only [hf,hx,hz]
  have H := paired_window (a := 0) (e := 0) hw.2.2.2.1 hc rfl hu hv
  rw [← he,rate_split X i d] at H
  simp only [initialDifference,pow_zero,one_mul,Int.cast_sub,Int.cast_natCast] at H
  apply (mul_le_mul_iff_right₀ (rate_pos (T^[i] X) d)).mp
  exact H.trans (le_of_eq (by unfold c; ring))

theorem no_balanced_run (h : ShortBudget S n m J l L E b Q H R u B U ε a)
    (hs : screen n p m J t B U ε w) (hw : witness n m t ε w X Z k D)
    (hm : 0 < m) (hl : l ≤ S) (hi : i ≤ l) (hg : ¬highPast a (front l w))
    (hf : rate Z D ≤ rate X S * (2^L*exp B))
    (hS : i+d=S) (hD : j+d=D)
    (hc : oddCount (T^[i] X) d = oddCount (T^[j] Z) d)
    (hr : bits (T^[i] X) b = bits (T^[j] Z) b) : False := by
  have ht := protected_cancel hs hw hm (hi.trans h.protect) hS hD
  have hx := rate_quiet hw.1.1 hl hi hg
  subst S D
  have hb := balanced_size hw hs.2.2.1 hf hc
  have hp := peak_nn (i+d) B
  have he := (hb.trans (mul_le_mul_of_nonneg_right hx (by positivity))).trans_lt h.diagonal
  obtain ⟨h₁,h₂⟩ := abs_lt.mp he
  have h₃ : (T^[i] X:ℝ) < T^[j] Z + (2:ℝ)^b := by linarith
  have h₄ : (T^[j] Z:ℝ) < T^[i] X + (2:ℝ)^b := by linarith
  have h₅ : T^[i] X < T^[j] Z + 2^b := by exact_mod_cast h₃
  have h₆ : T^[j] Z < T^[i] X + 2^b := by exact_mod_cast h₄
  have h₇ : 0 < (2:ℕ)^b := by positivity
  exact ht (State.diagonal hr (by omega) (by omega))

end
end Collatz.B2
