module

public import Histories.PhaseSum
public import Histories.HeightTail

/-! Infinite forward energies as series of tolls, with the two alternatives for the limit of the phase minima. -/

@[expose] public section

namespace Collatz.Histories

open B2 Function Finset Filter Real Classical Squares.Distances

noncomputable section

variable {n k j m a b x y z u r s t : ℕ}

open scoped Topology

theorem forward_sum (hx : x%2 = 1) (he : Escapes x) :
    HasSum (fun j : ℕ => toll (U^[j] x)) (infinityCost x) := by
  have hs : Summable fun j : ℕ => toll (U^[j] x) :=
    summable_of_sum_range_le (fun j => toll_nn _) (fun n => path_bound hx (he.simple n))
  rw [← tendsto_nhds_unique hs.hasSum.tendsto_sum_nat (infinity_limit hx he)]
  exact hs.hasSum

theorem phase_limit_finite (hx : x%2 = 1) (he : Escapes x) :
    Tendsto (floorAt x) atTop (𝓝 (infinityCost x)) := by
  apply tendsto_order.mpr
  constructor
  · intro c hc
    obtain ⟨N,hN⟩ := above_phase hx ((below_iff hx he c).mpr hc)
    filter_upwards [eventually_gt_atTop (N:ℤ)] with i hi
    exact hN hi _ (floor_least hx i).1
  intro c hc
  exact Eventually.of_forall fun i => (floor_below_roof hx he i).trans hc

theorem phase_limit_infinite (hx : x%2 = 1) (hc : Cyclic x) :
    Tendsto (floorAt x) atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  obtain ⟨N,hN⟩ := above_phase hx (hc.above hx c)
  filter_upwards [eventually_gt_atTop (N:ℤ)] with i hi
  exact (hN hi _ (floor_least hx i).1).le

/-- This statement uses a sum on each orbit and a supremum over starts.
It does not replace the supremum by a sum over starts. -/
theorem series_lub (hx : x%2=1) (he : Escapes x) :
    IsLUB {e | ∃ z, z%2=1 ∧ (∃ a b : ℕ, U^[a] x = U^[b] z) ∧
            HasSum (fun j : ℕ => toll (U^[j] z)) e} (component x) := by
  have h : ∀ z, z%2=1 → Meets x z →
      ∀ e, HasSum (fun j : ℕ => toll (U^[j] z)) e ↔ infinityCost z = e :=
    fun z hz hm e => ⟨fun hs => (forward_sum hz (he.transfer hm)).unique hs,
      fun hh => hh ▸ forward_sum hz (he.transfer hm)⟩
  convert escaping_lub hx he using 1
  ext e
  exact exists_congr fun z => and_congr_right fun hz => and_congr_right fun hm => h z hz hm e

theorem cycle_shares (hx : x%2=1) (hc : Cyclic x) (i : ℤ) :
    share x (i+period x) = share x i := by
  obtain ⟨m,hr⟩ := hc.returns
  exact hr.share_period hx i

end
end Collatz.Histories
