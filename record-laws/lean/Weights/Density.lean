module

public import Weights.Rulers

/-! Small local densities simultaneously below the entropy exponent and for the large gauge. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 MeasureTheory
open scoped NNReal ENNReal

def bigB : ℝ := 16*(P+2)
lemma bigB_pos : 0 < bigB := by have := P_pos; unfold bigB; positivity

variable {ν : Measure Ω} {c C M B : ℝ} {A : Set Two}

theorem PathLaw.thin (H : PathLaw ν c C) (hm : 0 < M) (hb : bigB ≤ B) :
    ∀ᵐ z ∂ν, ∀ᶠ n in atTop,
      ENNReal.ofReal (M*ν.real (segment n z)) ≤ fine B (sizeAt n) := by
  filter_upwards [H.floor,H.envelope] with z hz ht
  obtain ⟨R,hR⟩ := hz
  have hC := H.constant
  have h₃ := log3pos
  have hP := P_pos
  filter_upwards [eventually_gt_atTop 0,block_top.eventually ht,
    block_top.eventually (eventually_ge_atTop 8),
    block_top.eventually (cap_large (5+log 3*R)),
    block_top.eventually (cap_large (M*C*(1+log 3)))] with n hn h h₈ he hc
  let k := blockOf n
  let b := capAt k
  obtain ⟨hl,hu⟩ := inside hn
  have hp : posAt z n ≤ b := (h _ hu).le
  have hb₀ : M*C*(1+log 3) ≤ b := le_trans (by linarith) hc
  have hbp : 0 < b := lt_of_lt_of_le (by positivity) hb₀
  have hc' : logCost (valueAt z n) ≤ (1+log 3)*b := by
    apply (cost_bound z (Nat.cast_nonneg R) hbp.le (fun j _ => hR j) hp hu).trans
    unfold b k
    linarith only [he,span_log (blockOf n)]
  have hf : M*(C*logCost (valueAt z n)) ≤ exp (2*b) := by
    rw [two_mul,exp_add]
    have hh : b ≤ exp b := by linarith [add_one_le_exp b]
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hc' hC.le) hm.le)
    exact le_trans (by exact le_of_eq (by ring) : M*(C*((1+log 3)*b)) ≤ M*C*(1+log 3)*b)
      (mul_le_mul (hb₀.trans hh) hh hbp.le (exp_pos _).le)
  have hf' : (P+2)*b ≤ B*fluct (bitLog n) := by
    have hf'' := mul_le_mul_of_nonneg_left (cap_fluct h₈ hl) (by positivity : 0 ≤ P+2)
    have ht' := mul_le_mul_of_nonneg_right hb (by unfold fluct; positivity : 0 ≤ fluct (bitLog n))
    unfold bigB at ht'
    unfold b k
    linarith only [hf'',ht']
  rw [fine_at]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left (H.bound _) hm.le).trans
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hf (wt_pos slope_bias _).le).trans
  rw [tilt_bit,price_pow,← exp_add,← exp_add]
  apply exp_le_exp.mpr
  change _ + (_ + P*posAt z n) ≤ _
  unfold bitLog at *
  linarith only [hf',mul_le_mul_of_nonneg_left hp hP.le]

theorem PathLaw.large (H : PathLaw ν c C) (hA : ∀ᵐ z ∂ν, address z ∈ A)
    (hb : bigB ≤ B) : Measure.mkMetric (X := Two) (fine B) A = ∞ := by
  let hp := H.probability
  exact mass_lower hA (fine_zero (bigB_pos.trans_le hb)) fun _ hm => H.thin hm hb

theorem PathLaw.above (H : PathLaw ν c C) (hA : ∀ᵐ z ∂ν, address z ∈ A)
    {s : ℝ} (hs : 0 < s) (ht : s < theta) : Measure.hausdorffMeasure s A = ∞ := by
  let hp := H.probability
  have he : ∀ n : ℕ, sizeAt n ^ s = ENNReal.ofReal (exp (-s*bitLog n)) := fun n => by
    rw [sizeAt,ENNReal.ofReal_rpow_of_nonneg (rad_pos _).le hs.le,cost_at]
  apply mass_lower (g := fun r => r ^ s) hA ((power_zero hs).congr' (Eventually.of_forall
    fun n => (he n).symm))
  intro M hm
  filter_upwards [H.thin hm (le_refl bigB)] with z hz
  filter_upwards [hz,fine_small bigB_pos (sub_pos.mpr ht)] with n hn hc
  rw [he]
  apply hn.trans
  rw [fine_at]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.mpr (by linarith))

theorem PathLaw.dim_lower (H : PathLaw ν c C) (hA : ∀ᵐ z ∂ν, address z ∈ A) :
    ENNReal.ofReal theta ≤ dimH A := by
  by_contra! h
  obtain ⟨r,hr,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp h
  have hr' : 0 < r := ENNReal.coe_pos.mp (lt_of_le_of_lt bot_le hr)
  rw [ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top, ENNReal.coe_toReal] at ht
  exact hr.not_ge (le_dimH_of_hausdorffMeasure_eq_top (d := r)
    (H.above hA (by exact_mod_cast hr') ht))

end
end Collatz.Weights
