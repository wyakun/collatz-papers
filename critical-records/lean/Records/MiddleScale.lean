module

public import Records.Parameters

/-! Absorb the two survival costs. The two bridge factors at positive fractions of the input retain all three inverse powers. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Scale

variable {δ κ C D : ℝ} {n S m J : ℕ} {z : Params}

def rateV (n : ℕ) := x n^5 / (n:ℝ)^2
def midC (δ C D : ℝ) := 4*constantB^2*(2*C/log 3+D/log 3+4)^5/δ^3

lemma midC_pos (hd : 0 < δ) (hc : 0 < C) (hD : 0 ≤ D) : 0 < midC δ C D := by
  have := constantB_pos
  have := log_pos (by norm_num : (1:ℝ) < 3)
  unfold midC
  positivity

lemma unit_le (hn : 0 < n) (ht : 1 ≤ x n) : unit n ≤ rateV n := by
  have ho : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hh : unit n = 1/(n:ℝ)^3 := by
    rw [unit,neg_mul,exp_neg,one_div]
    congr 1
    simpa using exp_nat_mul (x n) 3 |>.trans
      (congrArg (fun y : ℝ => y^3) (exp_log (show 0 < (n:ℝ) by positivity)))
  rw [hh,rateV]
  exact (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ ho
    (by decide : 2 ≤ 3))).trans (div_le_div_of_nonneg_right (one_le_pow₀ ht) (by positivity))

lemma bridge_pair (h₁ : δ*n ≤ J) (h₂ : δ*n ≤ m) (hd : 0 < δ) (hn : 0 < n) :
    Bridge.decay J * Bridge.decay m ≤ 1/(δ*n)^3 := by
  have h (j : ℕ) (hj : δ*n ≤ j) : √(δ*n) ≤ rt j :=
    sqrt_le_sqrt (by linarith)
  rw [Bridge.decay,Bridge.decay,one_div_mul_one_div,← mul_pow]
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_left₀ (by positivity)
  have hw := mul_le_mul (h J h₁) (h m h₂) (sqrt_nonneg _) (rt_pos J).le
  rwa [Real.mul_self_sqrt (by positivity)] at hw

lemma bridge_one (j : ℕ) : Bridge.decay j ≤ 1 := by
  have hh : 1 ≤ rt j := by
    unfold rt
    simp
  rw [Bridge.decay,one_div]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hh)

lemma Good.mid (h : Good δ κ C n z) (hc : 0 < C) (hD : 0 ≤ D)
    (hs : |n*log 3-S*log 2| ≤ D) (ht : 1 ≤ x n) :
    middleCost (z.B/log 3) (z.U/log 3+1) (n-S*slope) ≤
      constantB^2*(2*C/log 3+D/log 3+4)^5*x n^5 := by
  have hx := zero_lt_one.trans_le ht
  have hl := log_pos (by norm_num : (1:ℝ) < 3)
  have hB := h.b0
  have hU := h.u0
  have hy : n-S*slope ≤ D/log 3 := by
    rw [Rates.slope]
    field_simp
    linarith only [(abs_le.mp hs).2]
  let T := (2*C/log 3+D/log 3+4)*x n
  have h₁ : z.B/log 3 + (z.U/log 3+1)+2 ≤ T := by
    unfold T
    field_simp
    linarith only [h.ba,h.ua,hl,mul_le_mul_of_nonneg_left ht hl.le,
      mul_nonneg hD hx.le]
  have h₂ : max 0 (z.B/log 3+(n-S*Rates.slope))+2 ≤ T := by
    rcases le_total (z.B/log 3+(n-S*Rates.slope)) 0 with hm|hm
    · rw [max_eq_left hm]
      linarith [show 0 ≤ z.B/log 3 by positivity,show 0 ≤ z.U/log 3 by positivity]
    rw [max_eq_right hm]
    apply le_trans (show z.B/log 3+(n-S*Rates.slope)+2 ≤ z.B/log 3+D/log 3+2 by gcongr)
    unfold T
    field_simp
    linarith only [h.ba,hl,mul_le_mul_of_nonneg_left ht hl.le,
      mul_le_mul_of_nonneg_left ht hD,mul_pos hc hx]
  have hb := constantB_pos
  have hh := le_max_left (0:ℝ) (z.B/log 3+(n-S*Rates.slope))
  have hT : 0 < T := by unfold T; positivity
  have h₃ : z.B/log 3+(z.U/log 3+1)+1 ≤ T := by linarith only [h₁]
  have h₄ : z.B/log 3+1 ≤ T := by linarith [show 0 ≤ z.U/log 3 by positivity]
  apply le_trans (b := constantB*T*T*(T*(constantB*T*T)))
  · unfold middleCost
    gcongr
  unfold T
  exact le_of_eq (by ring)

lemma Good.middle (h : Good δ κ C n z) (hc : 0 < C) (hD : 0 ≤ D)
    (hd : 0 < δ) (hn : 0 < n) (ht : 1 ≤ x n) (hs : |n*log 3-S*log 2| ≤ D)
    (hS : (S:ℝ) ≤ 3*n) (hj : δ*n ≤ J) (hm : δ*n ≤ m) :
    middlePrice S n J m z.B z.U ≤ midC δ C D * rateV n := by
  have hl := log_pos (by norm_num : (1:ℝ)<3)
  have hx := zero_lt_one.trans_le ht
  have hB := h.b0
  have hU := h.u0
  have hm' := middle_nn (show 0 ≤ z.B/log 3 by positivity)
    (show 0 ≤ z.U/log 3+1 by positivity) (n-S*slope)
  have hh := mul_le_mul (show (S:ℝ)+1 ≤ 4*n by
    linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]) (h.mid hc hD hs ht) hm' (by positivity)
  rw [middlePrice,mul_assoc _ (Bridge.decay J)]
  apply (mul_le_mul hh (bridge_pair hj hm hd hn)
    (mul_nonneg (Bridge.decay_pos _).le (Bridge.decay_pos _).le) (by positivity)).trans
  unfold midC rateV
  exact le_of_eq (by field_simp)
end Scale

end
end Collatz.B2
