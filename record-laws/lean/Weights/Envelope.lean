module

public import Weights.PeakScale
public import Weights.Returns

/-! The upper envelope under the conditional limit law. -/

@[expose] public section

namespace Collatz.Weights

open Finset Filter Function Real Classical
open scoped Topology

noncomputable section

open Rates B2 MeasureTheory

variable {ν : Measure Ω} {c C : ℝ}

def peakBlock (R : ℝ) (k : ℕ) := {z : Ω | ∃ i ≤ spanAt (k+1), floorAt R z i ∧
  capAt k ≤ posAt z i}

lemma first_cross {R : ℝ} {z : Ω} {k : ℕ} (hp : 0 < capAt k) (hz : z ∈ peakBlock R k) :
    ∃ i ≤ spanAt (k+1), floorAt R z i ∧ capAt k ≤ posAt z i ∧ posAt z i ≤ capAt k + 1 := by
  obtain ⟨n,hn,hf,hb⟩ := hz
  have h : ∃ j, capAt k ≤ posAt z j := ⟨n,hb⟩
  let i := Nat.find h
  have hi : i ≤ n := Nat.find_min' h hb
  have he : capAt k ≤ posAt z i := Nat.find_spec h
  refine ⟨i,hi.trans hn,fun j hj => hf j (hj.trans hi),he,?_⟩
  cases ha : i with
  | zero => simp [posAt,level,hp.le.trans (le_add_of_nonneg_right zero_le_one)]
  | succ j =>
    have ht : posAt z j < capAt k := lt_of_not_ge (Nat.find_min h (by change j < i; omega))
    exact (pos_step z j).trans (by linarith)

lemma cap_pay (k : ℕ) : capAt k * probe k * (1/((k:ℝ)+1)^4) ≤ 8*tol k := by
  rw [mul_comm (capAt k),probe_cap,tol]
  have ht := log_le_sub_one_of_pos (by positivity : 0 < (k:ℝ)+1)
  field_simp
  nlinarith

lemma PathLaw.peaks (H : PathLaw ν c C) {R : ℝ} (hr : 0 ≤ R) :
    ∀ᵐ z ∂ν, ∀ᶠ k in atTop, z ∉ peakBlock R k := by
  let hp := H.probability
  let A := C*(1+log 3)*(8*(R+1))
  have hc := H.constant
  have h₃ := log3pos
  have ha : 0 < A := by unfold A; positivity
  apply avoid _ (tol_sum.mul_left (A*8))
  filter_upwards [reach_probe hr,cap_large (5+log 3*(R+1)),cap_large 1] with k he h hu
  have hb : 0 < capAt k := by linarith
  have hk : 0 ≤ (1+log 3)*capAt k := by positivity
  apply le_trans (H.temporal hk _ (watch (Crossing.reach R (capAt k) (n := spanAt (k+1))))
    (spanAt (k+1)) ?_)
  · rw [central,watch_mass]
    apply (mul_le_mul_of_nonneg_left he (mul_nonneg hc.le hk)).trans
    unfold A at *
    linarith only [mul_le_mul_of_nonneg_left (cap_pay k) ha.le]
  intro z hz
  obtain ⟨i,hi,hf,hy,ht⟩ := first_cross hb hz
  refine ⟨i,hi,?_,(cost_bound z hr (by positivity : 0 ≤ capAt k+1)
    (fun j hj => hf j hj.le) ht hi).trans ?_⟩
  · intro y hy'
    refine ⟨i,hi,?_,?_⟩
    · rw [pos_on y hi,pos_pin hy' le_rfl]; linarith
    intro j hj
    rw [pos_on y (hj.trans hi),pos_pin hy' hj]
    linarith [hf j hj]
  linarith only [h,span_log k]

theorem PathLaw.envelope (H : PathLaw ν c C) :
    ∀ᵐ z ∂ν, ∀ᶠ k in atTop, ∀ i ≤ spanAt (k+1), posAt z i < capAt k := by
  have he := ae_all_iff.mpr (fun R : ℕ => H.peaks (Nat.cast_nonneg R))
  filter_upwards [H.floor,he] with z hz ht
  obtain ⟨R,hR⟩ := hz
  filter_upwards [ht R] with k hk
  intro i hi
  exact lt_of_not_ge fun hl => hk ⟨i,hi,fun j _ => hR j,hl⟩

end
end Collatz.Weights
