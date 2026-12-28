module
public import Crossings.Finite.Balance
public import Mathlib.Dynamics.PeriodicPts.Defs

/-! A primitive cycle read from a minimum has sublinear starting height.
The sole number-theoretic input here is the two-term monomial gap. -/
@[expose] public section
noncomputable section
namespace Crossings
namespace Finite
open Finset Function Filter
open scoped Classical Topology

open Geometry

structure MinCycle (x N : ℕ) : Prop where
  positive : 0 < x
  length : 0 < N
  period : minimalPeriod step x = N
  least : ∀ i < N, x ≤ step^[i] x

namespace MinCycle
variable {x N : ℕ} {c : ℝ} (p : MinCycle x N)
include p

theorem closes : step^[N] x = x := by
  rw [← p.period]
  exact isPeriodicPt_minimalPeriod step x

theorem distinct : Set.InjOn (fun i => step^[i] x) ↑(range N) := by
  rw [← p.period]
  exact iterate_injOn_Iio_minimalPeriod.mono fun _ h => mem_range.mp h

theorem log_ratio :
    |Real.log ((2:ℝ)^N / 3^(odds x N).card)| ≤ N / ((x:ℝ)+1) := by
  have eq : Real.log ((2:ℝ)^N / 3^(odds x N).card) = ∑ i ∈ range N, correction x i := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    have b := balance x N
    rw [show ht x N = ht x 0 by rw [ht,p.closes,ht,iterate_zero,id_eq]] at b
    linarith
  rw [eq,abs_of_nonneg (sum_nonneg (fun _ _ => (correction_range _ _).1))]
  have small (i : ℕ) (hi : i ∈ range N) : correction x i ≤ 1/((x:ℝ)+1) :=
    (correction_range _ _).2.trans ((rounding_mono (p.least _ (mem_range.mp hi))).trans
      (rounding_le x))
  simpa [div_eq_mul_inv] using sum_le_sum small

theorem ratio (cp : 0 < c) (slow : Real.log (2*(N:ℝ)) ≤ c*N)
    (big : 2*c*N ≤ Real.log ((x:ℝ)+1)) :
    |(2:ℝ)^N / 3^(odds x N).card - 1| ≤ Real.exp (-c * N) := by
  have np : (0:ℝ) < N := by exact_mod_cast p.length
  have d : 2*(N / ((x:ℝ)+1)) ≤ Real.exp (-c * N) := by
    rw [← mul_div_assoc,← Real.log_le_iff_le_exp (by positivity),
      Real.log_div (by positivity) (by positivity)]
    linarith
  have short : |Real.log ((2:ℝ)^N / 3^(odds x N).card)| ≤ 1 := by
    have u : Real.exp (-c*N) ≤ 1 := Real.exp_le_one_iff.mpr (by
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp.le) np.le)
    linarith [p.log_ratio]
  have s := Real.abs_exp_sub_one_le short
  rw [Real.exp_log (by positivity)] at s
  exact s.trans ((mul_le_mul_of_nonneg_left p.log_ratio (by norm_num)).trans d)

end MinCycle

theorem log_twice {c : ℝ} (cp : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.log (2*(n:ℝ)) ≤ c*n := by
  have g : Tendsto (fun n : ℕ => 2*(n:ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_mul_of_one_le_left (Nat.cast_nonneg n) (by norm_num))
      tendsto_natCast_atTop_atTop
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp g
  filter_upwards [h.eventually (gt_mem_nhds (half_pos cp)),g.eventually
    (eventually_gt_atTop 0)] with n u p
  change 0 < 2*(n:ℝ) at p
  have q := (div_lt_iff₀ p).mp u
  linarith

theorem ProductGap.small (gap : ProductGap) {ε : ℝ} (ep : 0 < ε) :
    ∃ M : ℕ, ∀ {x N : ℕ}, MinCycle x N → M ≤ N → bits x ≤ ε*N := by
  by_contra bad
  push Not at bad
  choose x N cycle long big using bad
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have u : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have g : Tendsto N U atTop := (tendsto_atTop_mono long tendsto_id).mono_left u
  let c := ε * Real.log 2 / 2
  have cp : 0 < c := half_pos (mul_pos ep log_two_pos)
  apply gap u g (Q:=fun n => (odds (x n) (N n)).card)
    (Eventually.of_forall fun n => odds_le _ _) c cp
  filter_upwards [g.eventually (log_twice cp)] with n h
  apply (cycle n).ratio cp h
  have l := (lt_div_iff₀ log_two_pos).mp (big n)
  unfold c
  linarith

theorem ProductGap.cycles (gap : ProductGap) {x N : ℕ → ℕ}
    (long : Tendsto N atTop atTop) (p : ∀ᶠ n in atTop, MinCycle (x n) (N n)) :
    DistinctWindows x N := by
  refine ⟨long,p.mono (fun _ h => h.positive),p.mono (fun _ h => h.distinct),
    tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro b hb
    exact Eventually.of_forall fun _ => hb.trans_le (div_nonneg (bits_nonneg _) (Nat.cast_nonneg _))
  intro b hb
  obtain ⟨M,d⟩ := gap.small (half_pos hb)
  filter_upwards [p,long.eventually (eventually_ge_atTop M)] with n q mn
  have h : (0:ℝ) < N n := by exact_mod_cast q.length
  exact ((div_le_iff₀ h).mpr (d q mn)).trans_lt (half_lt_self hb)
end Finite
end Crossings
