module

public import Weights.OrbitRates
public import Histories.Names

/-! Distinguishing the two possible obstructions on ordinary starts.
Existence in every component comes from the previous paper. -/

@[expose] public section

namespace Collatz.Weights

open B2 Rates Histories Finset Function Real Filter MeasureTheory
open scoped ENNReal Topology Classical

noncomputable section

variable {z : Ω} {x n m k j r : ℕ} {c b : ℝ}

lemma periodic_meets_one (hp : x ∈ periodicPts U) (hm : Meets x 1) : x = 1 := by
  obtain ⟨r,hr,h⟩ := mem_periodicPts.mp hp
  obtain ⟨j,k,he⟩ := hm
  rw [Histories.fixed] at he
  have hh : U^[r*j] x = x := h.mul_const j
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.le_mul_of_pos_left j hr)
  rw [hd,it_add,he,Histories.fixed] at hh
  exact hh.symm

theorem escape_test :
    (∃ x : ℕ, x%2 = 1 ∧ Escapes x) ↔ ∃ x : ℕ, (x:Two) ∈ finiteGainSum := by
  constructor
  · rintro ⟨x,hx,he⟩
    obtain ⟨y,hm,hy⟩ := has_permanent hx
    exact ⟨y,(finiteGain_integer y).mpr ⟨hy,he.transfer hm⟩⟩
  rintro ⟨x,hx⟩
  obtain ⟨hp,he⟩ := (finiteGain_integer x).mp hx
  exact ⟨x,hp.odd,he⟩

theorem other_cycle_test :
    (∃ x : ℕ, x%2 = 1 ∧ x ≠ 1 ∧ x ∈ periodicPts U) ↔
      ∃ x : ℕ, 1 < x ∧ (x:Two) ∈ tree \ upperGain := by
  constructor
  · rintro ⟨x,hx,hn,hp⟩
    obtain ⟨y,hm,hy⟩ := has_permanent hx
    have hu : y ≠ 1 := by
      intro h
      subst y
      exact hn (periodic_meets_one hp hm)
    have hc : Cyclic x := ⟨0,hp⟩
    exact ⟨y,by have := hy.odd; omega,(complement_integer y).mpr ⟨hy,hc.transfer hm⟩⟩
  rintro ⟨x,hn,hx⟩
  obtain ⟨hw,k,hk⟩ := (complement_integer x).mp hx
  exact ⟨_,odd_iter hw.odd k,fun h => hn.ne' (permanent_hits_one hw h),hk⟩

/-- Escape for ordinary inputs is equivalent to leaving every bounded interval. -/
theorem escapes_tend (x : ℕ) :
    Escapes x ↔ Tendsto (fun j : ℕ => U^[j] x) atTop atTop := by
  refine ⟨fun h => h.leaves,fun ht => ?_⟩
  by_contra he
  obtain ⟨m,hr⟩ := (not_escape_iff.mp he).returns
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop (U^[m] x)))
  have hl : N ≤ m + period x * N :=
    (Nat.le_mul_of_pos_left N hr.1).trans (Nat.le_add_left _ _)
  have hh : U^[period x*N] (U^[m] x) = U^[m] x := hr.2.mul_const N
  exact (hN _ hl).ne ((it_add m _ x).trans hh).symm

theorem sum_gain_tends (h : Summable (fun n => exp (-X z n))) :
    Tendsto (X z) atTop atTop := by
  apply tendsto_atTop.mpr
  intro a
  filter_upwards [h.tendsto_atTop_zero.eventually (ge_mem_nhds (exp_pos (-a)))] with n hn
  exact neg_le_neg_iff.mp (exp_le_exp.mp hn)

theorem tends_iff_escape (hz : z ∈ remains 0) (ha : address z = x) :
    Tendsto (X z) atTop atTop ↔ Escapes x := by
  refine ⟨fun ht => ?_,fun he => sum_gain_tends (integer_sum hz ha he).summable⟩
  suffices hx : (x:Two) ∈ upperGain from ((upperGain_integer x).mp hx).2
  refine ⟨z,⟨hz,fun b hb => ?_⟩,ha⟩
  exact (ht.eventually (eventually_ge_atTop 0)).frequently.mono fun n hn =>
    le_trans (neg_nonpos.mpr (by positivity)) hn

theorem series_iff_tends (hz : z ∈ remains 0) (ha : address z = x) :
    Summable (fun n => exp (-X z n)) ↔ Tendsto (fun n : ℕ => U^[n] x) atTop atTop := by
  rw [← escapes_tend]
  exact ⟨fun h => (tends_iff_escape hz ha).mp (sum_gain_tends h),
    fun h => (integer_sum hz ha h).summable⟩

end
end Collatz.Weights
