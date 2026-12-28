module

public import Weights.CenterLower
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.ConditionalProbability

/-! Concatenation and conditioning for shortcut cylinders. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 MeasureTheory
open scoped ENNReal ProbabilityTheory

variable {q c : ℝ} {i j n : ℕ}

lemma cyl_clopen (w : Bits n) : IsClopen (cyl w) := by
  have ht : Continuous (takeBits n) := continuous_pi fun i => continuous_apply _
  exact (isClopen_discrete {w}).preimage ht

lemma run_clopen (hn : 0 < n) (hc : 0 ≤ c) : IsClopen (run n c) := by
  rw [run_labels hn hc]
  exact isClopen_biUnion_finset fun _ _ => cyl_clopen _

lemma watch_split (q : ℝ) (hq : Bias q) (A : Bits i → Prop) (B : Bits j → Prop) :
    (coins hq).real (watch A ∩ shift i ⁻¹' watch B) = prob q A * prob q B := by
  let F (w : Bits (i+j)) := A (fun k => w (Fin.castAdd j k)) ∧ B (fun k => w (Fin.natAdd i k))
  have he : watch A ∩ shift i ⁻¹' watch B = watch F := by
    ext z
    change A (takeBits i z) ∧ B (takeBits j (shift i z)) ↔ F (takeBits (i+j) z)
    rw [take_add]
    simp [F]
  rw [he,watch_mass,prob,E_append,mul_comm,prob,prob,← E_mul]
  apply E_congr
  intro u
  by_cases hu : A u
  · simp [F,hu]
  simp [F,hu,E_const]

lemma cyl_split (hq : Bias q) (w : Bits i) (B : Bits j → Prop) :
    (coins hq).real (cyl w ∩ shift i ⁻¹' watch B) = wt q w * prob q B := by
  rw [← cyl_mass hq]
  change (coins hq).real (watch (fun u => u = w) ∩ _) = _
  rw [watch_split,← watch_mass hq]; rfl

def central := coins slope_bias

instance central_prob : IsProbabilityMeasure central := coins_prob _

def logCost (h : ℝ) := 1 + log (1+h)

lemma logCost_pos {h : ℝ} (hh : 0 ≤ h) : 0 < logCost h :=
  add_pos_of_pos_of_nonneg zero_lt_one (log_nonneg (by linarith))

lemma run_extend (hn : 0 < n) (hi : i ≤ n) (w : Bits i) (c : ℝ) :
    central.real (run n c ∩ cyl w) ≤ wt Rates.slope w *
      prob Rates.slope (live (1/4) (flow 0 w i) (n := n-i)) := by
  rw [← cyl_split slope_bias]
  refine measureReal_mono ?_
  rintro z ⟨hz,hw⟩
  refine ⟨hw,?_⟩
  rw [← show takeBits i z = w from hw]
  exact beyond_live hn hz hi

def condition (c : ℝ) (n : ℕ) : ProbabilityMeasure Ω :=
  if h : central (run n c) ≠ 0 then
    ⟨ProbabilityTheory.cond central (run n c),ProbabilityTheory.cond_isProbabilityMeasure h⟩
  else ⟨central,central_prob⟩

lemma condition_apply (hn : 0 < central.real (run n c)) (s : Set Ω) :
    (condition c n : Measure Ω).real s =
      central.real (run n c ∩ s)/central.real (run n c) := by
  erw [condition,dite_eq_left ((measureReal_ne_zero_iff).mp hn.ne')]
  change (ProbabilityTheory.cond central (run n c)).real s = _
  rw [measureReal_def,ProbabilityTheory.cond_apply (run.meas _ _),ENNReal.toReal_mul,
    ENNReal.toReal_inv,div_eq_inv_mul]
  rfl

end
end Collatz.Weights
