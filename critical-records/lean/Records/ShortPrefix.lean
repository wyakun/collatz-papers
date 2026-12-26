module

public import Records.CodeCost

/-! Exponential tightness of the duration of the retained prefix, with a survival exponent chosen after the weight ratio. -/

@[expose] public section

namespace Collatz.B2

open Rates Finset Filter Classical Function Real

noncomputable section

namespace Band
open Collatz.Bridge (decay_pos)
local notation "db" => Collatz.Bridge.decay

variable {S n L t r : ℕ} {K y κ a u : ℝ}

lemma flexible (ha : 0 < a) {q : ℝ} (hq : 0 < q) (hu : q < 1) :
    ∃ g : Gauge a, q * exp g.κ < 1 := by
  obtain ⟨g⟩ := gauge_exists ha
  let v := min g.κ (-log q/2)
  have hn := log_neg hq hu
  have hv : 0 < v := lt_min g.hκ (by linarith)
  have ht : v ≤ g.κ := min_le_left _ _
  have he : exp (v*(2*(g.R+1))) * g.δ < 1 := by
    apply lt_of_le_of_lt _ g.slack
    have hr := g.hR
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right ht (by positivity))) g.hδ.1.le
  refine ⟨{g with κ := v, hκ := hv, slack := he},?_⟩
  change q * exp v < 1
  rw [← exp_log hq,← exp_add,exp_lt_one_iff]
  linarith [show v ≤ -log q/2 from min_le_right _ _]

def liveC (g : Gauge (1/4)) := g.cost*g.L

lemma liveC_pos (g : Gauge (1/4)) : 0 < liveC g :=
  mul_pos g.cost_pos (one_pos.trans_le g.hL)

lemma record_upper (g : Gauge (1/4)) (hn : 0 < n) (t : ℕ) (u : ℝ) :
    prob slope (actual n u (S := t)) ≤ liveC g*exp (g.κ*(n-t*slope))*db t := by
  have hf : 0 < g.factor (n-t*slope) 0 := exp_pos _
  have hc := g.cost_pos
  have hl := one_pos.trans_le g.hL
  apply le_trans _ ((g.survival t 0 (n-t*slope) 0 le_rfl).trans _)
  · apply prob_mono slope_bias
    intro x hx
    exact ⟨actual_live hn hx,by rw [level_last,hx.1],0,Nat.zero_le _,by simp [level]⟩
  apply le_trans (mul_le_mul_of_nonneg_left (decay_antitone (Nat.le_add_right t g.M))
    (by positivity))
  exact le_of_eq (by rw [liveC,Gauge.factor,sub_zero,add_zero,mul_right_comm g.cost])

def tailC (g : Gauge (1/4)) (K y : ℝ) (L : ℕ) :=
  codeC K L * liveC g * exp (g.κ*y)

lemma tailC_pos (g : Gauge (1/4)) (K y : ℝ) (L : ℕ) : 0 < tailC g K y L :=
  mul_pos (mul_pos (codeC_pos _ _) (liveC_pos _)) (exp_pos _)

lemma record_shift (g : Gauge (1/4)) (hn : 0 < n) (ht : t+r = S+extra L)
    (hy : (n:ℝ)-S*slope ≤ y) (u : ℝ) :
    prob slope (actual n u (S := t)) ≤
    liveC g*(exp (g.κ*y)*exp g.κ^r)*(((r:ℝ)+4)^2*db S) := by
  apply (record_upper g hn t u).trans
  have hh : (S:ℝ) ≤ t+r := by exact_mod_cast (show S ≤ t+r by omega)
  have hu : (n:ℝ)-t*slope ≤ y+r := by
    linarith only [hy, mul_le_mul_of_nonneg_right hh slope_bias.1.le,
      mul_le_mul_of_nonneg_left slope_bias.2.le (Nat.cast_nonneg (α := ℝ) r)]
  have hc := liveC_pos g
  have hd := decay_pos t
  apply mul_le_mul _ ((shift_poly t r).trans
    (mul_le_mul_of_nonneg_left (decay_antitone (by omega : S ≤ t+r)) (by positivity)))
    hd.le (by positivity)
  rw [← exp_nat_mul,← exp_add,mul_comm (r:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu g.hκ.le)) hc.le

theorem short_cost (g : Gauge (1/4)) (hn : 0 < n) (hr : r ≤ S+extra L)
    (hy : (n:ℝ)-S*slope ≤ y) (K : ℝ) :
    prob slope (represented n L r K (margin L r) (S := S)) ≤
      tailC g K y L*db S*(((r:ℝ)+4)^3 * (decay * exp g.κ)^r) := by
  have hd := decay_bounds.1
  have hc := codeC_pos K L
  have hp := record_shift g hn (Nat.sub_add_cancel hr) hy (margin L r)
  apply (represented_cost hr n K).trans
  apply le_trans (mul_le_mul
    (show codeC K L*(r+1)*decay^r ≤ codeC K L*(r+4)*decay^r by gcongr; norm_num)
    hp (prob_nonneg slope_bias _) (by positivity))
  exact le_of_eq (by unfold tailC; rw [mul_pow]; ring)

end Band

end
end Collatz.B2
