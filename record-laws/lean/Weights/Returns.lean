module

public import Weights.Scales

/-! Lower envelope by the first low visit in each geometric block. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 MeasureTheory
variable {ν : Measure Ω} {c C : ℝ}

def returnBlock (R : ℝ) (k : ℕ) := {z : Ω | ∃ i, spanAt k ≤ i ∧ i ≤ spanAt (k+1) ∧
  floorAt R z i ∧ posAt z i ≤ lowerAt k}

lemma hold_on {R : ℝ} (z : Ω) {n : ℕ} (hn : floorAt R z n) :
    z ∈ watch (Above Rates.slope 1 R (n := n)) := by
  intro i hi
  change 0 ≤ R + level (takeBits n z) i
  rw [pos_on _ hi]
  linarith [hn i hi]

lemma PathLaw.returns (H : PathLaw ν c C) {R : ℝ} (hr : 0 ≤ R) :
    ∀ᵐ z ∂ν, ∀ᶠ k in atTop, z ∉ returnBlock R k := by
  let hp := H.probability
  let A := ballotConst*(R+1)
  have hA : 0 < A := mul_pos ballotConst_pos (by linarith)
  have hc := H.constant
  have h₃ := log3pos
  apply avoid _ (tol_sum.mul_left (C*(1+log 3)*A))
  filter_upwards [small_offset (5+log 3*R)] with k h
  let K := (1+log 3)*lowerAt k
  have hk := lowerAt_pos k
  have hK : 0 < K := by unfold K; positivity
  apply le_trans (H.temporal hK.le _ (watch (Above Rates.slope 1 R (n := spanAt k)))
    (spanAt (k+1)) ?_)
  · rw [central,watch_mass]
    have he : stay Rates.slope 1 R (spanAt k) ≤ A*(unitAt k)⁻¹ :=
      (stay_critical hr _).trans (mul_le_mul_of_nonneg_left
        (by simpa only [one_div] using one_div_le_one_div_of_le (unit_pos k) (rt_span k)) hA.le)
    apply (mul_le_mul_of_nonneg_left he (mul_pos hc hK).le).trans_eq
    have hu := unit_pos k
    unfold K lowerAt
    field_simp
  rintro z ⟨i,hi,ht,hf,hu⟩
  refine ⟨i,ht,?_,(cost_bound z hr hk.le (fun j hj => hf j hj.le) hu ht).trans ?_⟩
  · intro y hy
    apply hold_on
    intro j hj
    rw [pos_pin hy (hj.trans hi)]
    exact hf j (hj.trans hi)
  unfold K
  linarith only [span_log k,h]

theorem PathLaw.late_high (H : PathLaw ν c C) :
    ∀ᵐ z ∂ν, ∀ᶠ k in atTop, ∀ i, spanAt k ≤ i → i ≤ spanAt (k+1) → lowerAt k < posAt z i := by
  have he := ae_all_iff.mpr (fun R : ℕ => H.returns (Nat.cast_nonneg R))
  filter_upwards [H.floor,he] with z hz ht
  obtain ⟨R,hR⟩ := hz
  filter_upwards [ht R] with k hk
  intro i hi hi'
  exact lt_of_not_ge fun hl => hk ⟨i,hi,hi',fun j _ => hR j,hl⟩

end
end Collatz.Weights
