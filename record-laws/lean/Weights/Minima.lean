module

public import Weights.Timed
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries

/-! A global random lower bound on the bit walk, obtained by charging new minima. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 MeasureTheory
open scoped ENNReal

variable {c C : ℝ} {ν : Measure Ω}

lemma avoid [IsFiniteMeasure ν] (A : ℕ → Set Ω) {f : ℕ → ℝ} (hf : Summable f)
    (he : ∀ᶠ i in atTop, ν.real (A i) ≤ f i) :
    ∀ᵐ z ∂ν, ∀ᶠ i in atTop, z ∉ A i := by
  have hs : Summable (fun i => ν.real (A i)) := by
    obtain ⟨m,hm⟩ := eventually_atTop.1 he
    rw [← summable_nat_add_iff m] at hf ⊢
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (fun i => hm _ (by omega)) hf
  apply ae_eventually_notMem
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] using
    hs.tsum_ofReal_ne_top

lemma log_payment : Summable (fun n : ℕ => (1+log (1+n)) * Bridge.decay n) := by
  have hs : Summable (fun n : ℕ => 5*((n:ℝ)+1)^(-(5/4:ℝ))) := by
    have h := (Real.summable_nat_rpow.mpr (by norm_num : -(5/4:ℝ) < -1)).mul_left 5
    simpa only [Nat.cast_add,Nat.cast_one] using ((summable_nat_add_iff 1).mpr h)
  apply Summable.of_nonneg_of_le _ _ hs
  · exact fun n => mul_nonneg (logCost_pos (Nat.cast_nonneg n)).le (Bridge.decay_pos _).le
  intro n
  let x := (n:ℝ)+1
  have hx : 1 ≤ x := by unfold x; simp
  have hp : 0 < x := by linarith
  have hl := Real.log_le_rpow_div hp.le (by norm_num : (0:ℝ)<1/4)
  rw [add_comm (1:ℝ) (n:ℝ)]
  have hr : rt n = x^(1/2:ℝ) := sqrt_eq_rpow _
  apply le_trans (mul_le_mul_of_nonneg_right (show 1+log x ≤ 5*x^(1/4:ℝ) by
    linarith only [hl,one_le_rpow hx (by norm_num : (0:ℝ)≤1/4)]) (Bridge.decay_pos _).le)
  rw [Bridge.decay,hr,← rpow_mul_natCast hp.le,mul_assoc,← div_eq_mul_one_div,
    ← rpow_sub hp]
  norm_num [x]

def newLow (n : ℕ) := watch (low 0 0 (n := n)) ∩ {z | valueAt z n ≤ n}

lemma PathLaw.few_lows (H : PathLaw ν c C) : ∀ᵐ z ∂ν, ∀ᶠ n in atTop, z ∉ newLow n := by
  let hp := H.probability
  obtain ⟨D,a,hD,_,h⟩ := low_bound
  apply avoid _ (log_payment.mul_left (C*D))
  refine Eventually.of_forall fun n => ?_
  have hc := H.constant
  have hk : 0 ≤ 1+log (1+n) := (logCost_pos (Nat.cast_nonneg _)).le
  apply le_trans (H.temporal hk _ (watch (low 0 0 (n := n))) n ?_)
  · rw [central,watch_mass]
    have he := h n 0 0 le_rfl le_rfl
    simp only [add_zero,mul_one,mul_zero,exp_zero] at he
    exact (mul_le_mul_of_nonneg_left he (mul_nonneg hc.le hk)).trans_eq (by ring)
  intro z hz
  refine ⟨n,le_rfl,?_,?_⟩
  · intro y hy
    change low 0 0 (takeBits n y)
    rw [show takeBits n y = _ from hy]
    exact hz.1
  exact add_le_add_right (log_le_log (add_pos_of_pos_of_nonneg zero_lt_one
    (flow_nn le_rfl _ _)) (add_le_add_right hz.2 _)) _

lemma PathLaw.floor (H : PathLaw ν c C) :
    ∀ᵐ z ∂ν, ∃ R : ℕ, ∀ n, -(R:ℝ) ≤ posAt z n := by
  filter_upwards [H.survives,H.few_lows] with z hz hl
  obtain ⟨m,hm⟩ := eventually_atTop.1 hl
  refine ⟨m,?_⟩
  by_contra! h
  let i := Nat.find h
  have hi : posAt z i < -(m:ℝ) := Nat.find_spec h
  have hi' : m < i := by
    have hh : -(i:ℝ) ≤ posAt z i := (abs_le.mp (pos_abs z i)).1
    exact_mod_cast (show (m:ℝ) < i by linarith)
  have hn : 0 < i := by omega
  have hr : z ∈ run i c := by
    have := Set.mem_iInter.mp hz (i-1)
    rwa [Nat.sub_add_cancel hn] at this
  apply hm i hi'.le
  refine ⟨⟨run_live hn hr,?_⟩,?_⟩
  · change posAt z i < -(0:ℝ)
    linarith
  have he : valueAt z i ≤ (i:ℝ) * exp (log 3 * 0) := by
    apply Tails.flow_max le_rfl
    intro j hj
    have hh : -(m:ℝ) ≤ posAt z j := le_of_not_gt (Nat.find_min h hj)
    rw [pos_on _ le_rfl,pos_on _ hj.le]
    linarith
  simpa using he

end
end Collatz.Weights
